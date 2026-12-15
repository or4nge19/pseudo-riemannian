"""Regression tests for `check-types.py`: the source and environment halves of the joint-import,
umbrella-import and open-target guard, the axiom scan, and the parsing of the open-target check."""
import importlib.util
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

SPEC = importlib.util.spec_from_file_location('import_guard',
                                            Path(__file__).resolve().parents[1] / 'check-types.py')
guard = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(guard)
METRIC = 'Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric'
LEVI = 'Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita'
UMBRELLA = 'Mathlib'


class HeaderTests(unittest.TestCase):
    def test_comments_and_modifiers(self):
        self.assertEqual(guard.header_imports('''/- import Mathlib /- nested -/ -/
module
prelude
public /- comment -/ meta import Safe.One
meta import all Safe.Two -- import Mathlib
import /- another /- nested -/ comment -/ Safe.Three
/-! import Mathlib -/
def text := "import Mathlib"
'''), ['Safe.One', 'Safe.Two', 'Safe.Three'])

    def test_header_ends_at_documentation_or_command(self):
        for token in ('/-! module doc -/', '/-- declaration doc -/', 'namespace Example'):
            with self.subTest(token=token):
                self.assertEqual(guard.header_imports(f'import Safe\n{token}\nimport Mathlib'),
                                 ['Safe'])

    def test_quoted_identifiers(self):
        self.assertEqual(guard.header_imports('module\npublic import «Mathlib».«Geometry».X'),
                         ['Mathlib.Geometry.X'])
        self.assertEqual(guard.header_imports('import «Mathlib.Geometry».X'),
                         ['«Mathlib.Geometry».X'])
        self.assertTrue(guard.forbidden(guard.header_imports('import «Mathlib»')[0]))

    def test_compiled_environment(self):
        lines = [f'IMPORTED {m}' for m in (METRIC, LEVI, UMBRELLA, 'Mathlib.Data.Real.Basic')]
        self.assertEqual(guard.env_violations('Test', lines),
                         [f'the environment of Test contains {UMBRELLA}'])
        self.assertFalse(guard.forbidden(LEVI))
        self.assertFalse(guard.forbidden('Mathlib.Geometry.Manifold.Riemannian.Basic'))


class TempRepo(unittest.TestCase):
    """A throwaway repo as `guard.HERE`."""

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.original = guard.HERE
        guard.HERE = Path(self.tmp.name)

    def tearDown(self):
        guard.HERE = self.original
        self.tmp.cleanup()

    def put(self, path, content):
        p = guard.HERE / path
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(content, encoding='utf-8')


class SourceTests(TempRepo):
    def test_unbuilt_file_and_dependency_chain(self):
        self.put('Root.lean', 'import Init\n')
        self.put('Unbuilt.lean', 'module\npublic import Bridge\n')
        self.put('.lake/packages/dep/Bridge.lean', f'import {UMBRELLA}\n')
        self.put('.lake/packages/dep/Mathlib.lean', f'import {LEVI}\n')
        self.put(f'.lake/packages/dep/{LEVI.replace(".", "/")}.lean', 'import Init\n')
        self.put('.ignored/Bad.lean', 'import Mathlib\n')
        count, failures, missing = guard.source_violations()
        self.assertEqual(count, 2)
        self.assertEqual(failures, [f'Unbuilt imports Bridge -> {UMBRELLA}'])
        self.assertEqual(missing, [])

    def test_joint_import(self):
        self.put('.lake/packages/dep/Mathlib.lean', 'import Init\n')
        self.put('PseudoRiemannian.lean', 'module\n')
        self.put('tests/JointImport.lean', 'import Mathlib\nimport PseudoRiemannian\n')
        index, repo = guard.source_index()
        self.assertEqual(guard.source_violations((index, repo))[1], [])
        self.assertEqual(guard.joint_import_failures(index), [])
        self.put('tests/JointImport.lean', 'import PseudoRiemannian\n')
        index, _ = guard.source_index()
        self.assertEqual(len(guard.joint_import_failures(index)), 1)
        self.put('tests/Other.lean', 'import Mathlib\n')
        self.assertEqual(guard.source_violations()[1], [f'tests.Other imports {UMBRELLA}'])

    def test_missing_joint_import(self):
        self.put('PseudoRiemannian.lean', 'module\n')
        self.assertEqual(len(guard.joint_import_failures(guard.source_index()[0])), 1)

    def test_missing_source_fails_closed(self):
        self.put('Root.lean', 'import Missing\nimport Lean\n')
        _, failures, missing = guard.source_violations()
        self.assertEqual(failures, [])
        self.assertEqual(missing, ['Missing (imported by Root)'])
        self.assertEqual(len(guard.unchecked_failures(missing)), 1)

    def test_quoted_forbidden_import(self):
        self.put('.lake/packages/dep/Mathlib.lean', 'import Init\n')
        self.put('Bad.lean', 'module\npublic import «Mathlib»\n')
        _, failures, missing = guard.source_violations()
        self.assertEqual(failures, [f'Bad imports {UMBRELLA}'])
        self.assertEqual(missing, [])


class OpenTargetImportTests(TempRepo):
    BAN = 'OpenTargets is imported by nothing'
    # Every header form Lean accepts for an import of `OpenTargets.A`.
    FORMS = ['import OpenTargets.A',
             'meta import OpenTargets.A',
             'public meta import OpenTargets.A',
             'import all OpenTargets.A',
             'public import all OpenTargets.A',
             'public meta import all OpenTargets.A',
             'import «OpenTargets».A',
             'import «OpenTargets».«A»',
             'import\n  OpenTargets.A',
             'import /- c -/ OpenTargets.A',
             'import /- a /- nested -/ c -/\n  -- c\n  OpenTargets.A',
             'import Lib import OpenTargets.A',
             'import Lib\nimport OpenTargets.A -- c']

    def library(self):
        self.put('OpenTargets.lean', 'module\npublic import OpenTargets.A\n')
        self.put('OpenTargets/A.lean', 'module\npublic import Lib\n')
        self.put('Lib.lean', 'module\n')

    def test_every_header_form(self):
        for form in self.FORMS:
            with self.subTest(form=form):
                self.library()
                self.put('tests/Bad.lean', f'module\n{form}\n')
                _, failures, missing = guard.source_violations()
                self.assertEqual(failures, [f'tests.Bad imports OpenTargets.A: {self.BAN}'])
                self.assertEqual(missing, [])

    def test_root_and_transitive_chains(self):
        self.library()
        self.put('Bridge.lean', 'module\npublic import OpenTargets\n')
        self.put('Lib.lean', 'module\nimport Bridge\n')
        self.put('Solution.lean', 'module\npublic import Lib\n')
        self.put('OpenTargets/A.lean', 'module\n')
        _, failures, _ = guard.source_violations()
        self.assertEqual(failures, [
            f'Bridge imports OpenTargets: {self.BAN}',
            f'Lib imports Bridge -> OpenTargets: {self.BAN}',
            f'Solution imports Lib -> Bridge -> OpenTargets: {self.BAN}'])

    def test_open_targets_import_each_other_and_the_library(self):
        self.library()
        self.put('OpenTargets/B.lean', 'module\npublic import OpenTargets.A\npublic import Lib\n')
        self.assertEqual(guard.source_violations()[1], [])

    def test_comments_and_documentation_are_not_imports(self):
        for text in ('-- import OpenTargets.A', '/- import OpenTargets.A -/',
                     'import Lib\n/-! doc -/\nimport OpenTargets.A',
                     'import Lib\ndef s := "import OpenTargets.A"'):
            with self.subTest(text=text):
                self.library()
                self.put('tests/Fine.lean', text + '\n')
                self.assertEqual(guard.source_violations()[1], [])

    def test_names(self):
        for name in ('OpenTargets', 'OpenTargets.A', '«OpenTargets».A', '«OpenTargets.A»',
                     'OpenTargetsExtra'):
            self.assertTrue(guard.open_target(name), name)
        for name in ('Lib.OpenTargets', 'Open.Targets', 'tests.OpenTargets', 'PseudoRiemannian'):
            self.assertFalse(guard.open_target(name), name)

    def test_compiled_environment(self):
        lines = ['IMPORTED OpenTargets', 'IMPORTED «OpenTargets.A»', 'IMPORTED Lib',
                 f'IMPORTED {UMBRELLA}']
        self.assertEqual(guard.env_violations('Solution', lines), [
            f'the environment of Solution contains {UMBRELLA}',
            'the environment of Solution contains the open target OpenTargets',
            'the environment of Solution contains the open target «OpenTargets.A»'])


class AxiomTests(TempRepo):
    def test_transitive_axioms_of_imported_opaque_data(self):
        # The production allowlist accepts choice. Remove it only for this test so
        # the fixture needs neither an axiom declaration nor an incomplete proof.
        self.put('OpaqueProbe.lean', 'noncomputable opaque byChoice : Nat := Classical.choice ⟨7⟩\n')
        subprocess.run(['lean', '-R', guard.HERE, '-o', guard.HERE / 'OpaqueProbe.olean',
                        guard.HERE / 'OpaqueProbe.lean'], check=True, cwd=self.original)
        scan = guard.TRANSITIVE_AXIOMS.replace('`PseudoRiemannian', '`OpaqueProbe')
        scan = scan.replace('``Classical.choice, ', '')
        result = subprocess.run(
            ['lean', '--stdin'], input='import Lean\nimport OpaqueProbe\nopen Lean\n' + scan,
            env={**os.environ, 'LEAN_PATH': str(guard.HERE)}, cwd=self.original,
            capture_output=True, text=True)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn('byChoice depends on Classical.choice', result.stdout, result.stderr)

    def test_declarations_in_every_form(self):
        for text in ('axiom a : False', 'public axiom a : False', 'private axiom a : False',
                     'protected noncomputable axiom a : Nat', 'unsafe axiom a : Nat',
                     '@[simp] axiom a : True', '/-- doc -/ axiom a : True',
                     '@[simp] /- c -/ public axiom a : True',
                     'macro "mk" : command => `(axiom a : False)'):
            with self.subTest(text=text):
                self.assertEqual(guard.axiom_lines(f'module\n{text}\n'), [2])

    def test_comments_strings_and_identifiers(self):
        for text in ('-- axiom a : False', '/- axiom /- nested -/ axiom -/',
                     '/-- an axiom guard -/ theorem t : True := trivial', '#print axioms t',
                     'def s := "axiom \\" axiom"', 'def r := r#"axiom "# ++ "x"',
                     "def c := '\"' -- axiom", 'theorem axiom_free : True := trivial',
                     'def «axiom» := 1', 'open Lean.Parser.Command.axiom'):
            with self.subTest(text=text):
                self.assertEqual(guard.axiom_lines(text), [])
        self.assertEqual(guard.axiom_lines("def c := '\"'\naxiom a : False"), [2])
        self.assertEqual(guard.axiom_lines("theorem h' : True := trivial\naxiom a : False"), [2])

    def test_repo_scan(self):
        self.put('Lib.lean', 'module\n/-- doc -/\npublic axiom a : False\n')
        self.put('tests/T.lean', 'theorem t : True := trivial -- axiom\n')
        self.put('.lake/packages/dep/Dep.lean', 'axiom d : False\n')
        self.assertEqual(guard.axiom_sources(), (2, ['Lib.lean:3: `axiom`']))

    def test_compiled_environment(self):
        lines = ['AXIOM Lib ax5._@.Lib._hyg.3', 'AXIOM Dep d', 'IMPORTED Lib']
        self.assertEqual(guard.axiom_env_violations('Lib', lines, {'Lib'}),
                         ['Lib declares the axiom ax5._@.Lib._hyg.3 (in the environment of Lib)'])


class OpenTargetCheckTests(unittest.TestCase):
    def test_only_sorry_warnings(self):
        log = '\n'.join([
            '⚠ [3/5] Built OpenTargets.A (291ms)',
            'warning: OpenTargets/A.lean:6:8: declaration uses `sorry`',
            'warning: OpenTargets.lean:2:8: declaration uses `sorry`',
            'warning: PseudoRiemannian/Extra.lean:5:8: declaration uses `sorry`',
            "warning: OpenTargets/A.lean:9:34: `f'` has been deprecated: Use `f` instead",
            'warning: OpenTargets/A.lean:12:6: unused variable `x`',
            'warning: manifest out of date',
            'info: OpenTargets/A.lean:14:0: 2',
            'Build completed successfully (5 jobs).'])
        self.assertEqual(guard.build_warnings(log), [
            'warning: PseudoRiemannian/Extra.lean:5:8: declaration uses `sorry`',
            "warning: OpenTargets/A.lean:9:34: `f'` has been deprecated: Use `f` instead",
            'warning: OpenTargets/A.lean:12:6: unused variable `x`',
            'warning: manifest out of date'])

    def test_output(self):
        lines = ['IMPORTED Init', 'IMPORTED OpenTargets.A', f'IMPORTED {UMBRELLA}',
                 'TARGET ["t", "**Open.** t"]', 'BAD P (OpenTargets.A): a definition',
                 'TARGET ["u", "Open: u"]', 'CHECKED 2']
        self.assertEqual(guard.open_target_failures(lines, 'number of open targets: 2.'), (2, [
            f'the environment of OpenTargets contains {UMBRELLA}',
            'P (OpenTargets.A): a definition']))
        self.assertEqual(guard.open_target_failures(['CHECKED 0'], 'number of open targets: 0'),
                         (0, []))

    def test_unfinished_run_and_manifest(self):
        self.assertEqual(guard.open_target_failures(['IMPORTED Init'], None)[1],
                         ['the check of OpenTargets did not run to its end'])
        for manifest in ('number of open targets: 3', 'open targets: 2', ''):
            with self.subTest(manifest=manifest):
                self.assertEqual(guard.open_target_failures(['CHECKED 2'], manifest)[1],
                                 ['formalization.yaml must state "number of open targets: 2"'])


if __name__ == '__main__':
    unittest.main()
