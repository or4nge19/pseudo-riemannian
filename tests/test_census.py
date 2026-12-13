"""Regression tests for the ratchet of `check-types.py --census`, on fixture JSON: no Lean."""
import importlib.util
import json
from pathlib import Path
import tempfile
import unittest

SPEC = importlib.util.spec_from_file_location('census',
                                            Path(__file__).resolve().parents[1] / 'check-types.py')
census = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(census)

# The output of a census run: two library theorems with one statement, one theorem that Mathlib
# states, one wrapper, one private theorem, the API counts of one definition, and the imports of
# three modules, one of which (an analysis file importing geometry) breaks the layering.
GEOMETRY = 'PseudoRiemannian.ToMathlib.Geometry.Manifold.Basic'
LINES = [
    'IMPORTED Mathlib',
    'COUNT {"module":"PseudoRiemannian.A.B.M","kind":"theorem","count":3}',
    'COUNT {"module":"PseudoRiemannian.A.B.M","kind":"def","count":1}',
    'COUNT {"module":"PseudoRiemannian.C","kind":"instance","count":1}',
    'COUNT {"module":"PseudoRiemannian.C","kind":"prop instance","count":2}',
    'DUPLICATE {"first":{"name":"t₂","module":"PseudoRiemannian.A.B","line":9},'
    '"second":{"name":"t₁","module":"PseudoRiemannian.A.B","line":4}}',
    'HOST {"theorem":{"name":"t₃","module":"PseudoRiemannian.A.B","line":12},'
    '"host":{"name":"mul_comm","module":"Mathlib.Algebra.Group.Defs","line":700}}',
    'WRAPPER {"name":"inlT","module":"PseudoRiemannian.A.B","line":2,"kind":"def",'
    '"wrapped":"ContinuousLinearMap.inl","target":"ContinuousLinearMap.inl"}',
    'PRIVATE {"name":"_private.PseudoRiemannian.A.B.0.aux","module":"PseudoRiemannian.A.B",'
    '"line":20,"kind":"theorem"}',
    'DEF {"name":"inlT","module":"PseudoRiemannian.A.B","line":2,"kind":"def","mentions":5,'
    '"simp":1}',
    'HEADER {"module":"PseudoRiemannian.ToMathlib.Analysis.X",'
    f'"imports":["{GEOMETRY}","PseudoRiemannian.ToMathlib.Topology.Y"]}}',
    f'HEADER {{"module":"PseudoRiemannian.ToMathlib.Geometry.Z","imports":["{GEOMETRY}"]}}',
    f'HEADER {{"module":"PseudoRiemannian.FLRW.W","imports":["{GEOMETRY}"]}}',
    'DONE {"statements":3,"definitions":1,"host_constants":100}']

PRIVATE = '_private.PseudoRiemannian.A.B.0.aux'
BASELINE = {
    'names': {'deprecated': [], 'private': [PRIVATE]},
    'counts': {'duplicates': 1, 'host_duplicates': 1, 'wrappers': 1, 'layering': 1,
               'deprecated': 0, 'private': 1},
    'duplicates': [['t₁', 't₂']],
    'host_duplicates': [['t₃', 'mul_comm']],
    'wrappers': [['inlT', 'ContinuousLinearMap.inl']],
    'layering': [['PseudoRiemannian/ToMathlib/Analysis/X.lean', GEOMETRY]]}


def current(**sets):
    """The baseline with some sets and counts replaced."""
    out = json.loads(json.dumps(BASELINE))
    for kind, value in sets.items():
        if kind in census.CENSUS_NAMES:
            out['names'][kind] = value
        else:
            out[kind] = value
        out['counts'][kind] = len(value)
    return out


class ParseTests(unittest.TestCase):
    def test_report_and_sets(self):
        report = census.parse_census(LINES)
        sets = census.census_sets(report)
        self.assertEqual(sets, BASELINE)
        self.assertEqual(report['directories'], {
            'PseudoRiemannian': {'definitions': 1, 'theorems': 0, 'instance': 1,
                                 'prop instance': 2},
            'PseudoRiemannian/A/B': {'definitions': 1, 'theorems': 3, 'theorem': 3, 'def': 1}})
        self.assertEqual(list(report['top_directories']), ['PseudoRiemannian',
                                                           'PseudoRiemannian/A'])
        self.assertEqual(report['statements'], 3)
        self.assertEqual(report['definitions'], 1)
        self.assertEqual(report['api'][0]['mentions'], 5)

    def test_layering(self):
        """Only the layers below geometry are checked, and only their geometry imports."""
        for layer in census.LOWER_LAYERS:
            module = f'PseudoRiemannian.ToMathlib.{layer}.F'
            with self.subTest(layer=layer):
                self.assertEqual(census.layering([{'module': module, 'imports': [
                    GEOMETRY, 'PseudoRiemannian.ToMathlib.GeometryX', 'PseudoRiemannian.FLRW']}]),
                    [{'file': f'PseudoRiemannian/ToMathlib/{layer}/F.lean', 'imports': GEOMETRY}])
        self.assertEqual(census.layering([{'module': 'PseudoRiemannian.ToMathlib.Geometry.F',
                                           'imports': [GEOMETRY]}]), [])

    def test_unfinished_run(self):
        with self.assertRaises(ValueError):
            census.parse_census(LINES[:-1])


class RatchetTests(unittest.TestCase):
    def test_unchanged(self):
        self.assertEqual(census.ratchet(BASELINE, current()), ([], []))

    def test_growth_fails(self):
        failures, _ = census.ratchet(BASELINE, current(wrappers=[
            ['inlT', 'ContinuousLinearMap.inl'], ['inrT', 'ContinuousLinearMap.inr']]))
        self.assertEqual(failures, ['new wrapper: inrT → ContinuousLinearMap.inr'])
        failures, _ = census.ratchet(BASELINE, current(layering=[
            ['PseudoRiemannian/ToMathlib/Analysis/X.lean', GEOMETRY],
            ['PseudoRiemannian/ToMathlib/Data/V.lean', GEOMETRY]]))
        self.assertEqual(failures, ['new layering violation: '
                                    f'PseudoRiemannian/ToMathlib/Data/V.lean imports {GEOMETRY}'])
        failures, _ = census.ratchet(BASELINE, current(private=[PRIVATE, 'aux']))
        self.assertEqual(failures, ['new private declaration: aux'])


    def test_swap_fails(self):
        """A new duplicate fails even when an old one is removed: the set, not the count."""
        failures, notices = census.ratchet(BASELINE, current(duplicates=[['t₁', 't₄']]))
        self.assertEqual(failures, ['new duplicate statement: t₁ = t₄'])
        self.assertEqual(notices, ['resolved duplicate statement: t₁ = t₂'])

    def test_shrink_passes_with_notice(self):
        failures, notices = census.ratchet(BASELINE, current(host_duplicates=[], private=[]))
        self.assertEqual(failures, [])
        self.assertEqual(notices, ['resolved statement Mathlib has: t₃ = mul_comm',
                                   f'resolved private declaration: {PRIVATE}'])

    def test_wrapper_target_swap_fails(self):
        now = current(wrappers=[['inlT', 'Prod.inl']])
        self.assertEqual(census.ratchet(BASELINE, now), (
            ['new wrapper: inlT → Prod.inl'], ['resolved wrapper: inlT → ContinuousLinearMap.inl']))

    def test_forbidden_name_swap_fails(self):
        for kind in ('private', 'deprecated'):
            with self.subTest(kind=kind):
                old = current(**{kind: ['original']})
                now = current(**{kind: ['replacement']})
                self.assertEqual(census.ratchet(old, now), (
                    [f'new {kind} declaration: replacement'],
                    [f'resolved {kind} declaration: original']))

    def test_legacy_count_cannot_authorize_new_names(self):
        legacy = current()
        del legacy['names']
        self.assertEqual(census.ratchet(legacy, current())[0],
                         [f'new private declaration: {PRIVATE}'])


# Reviewed exceptions, as `scripts/census-exceptions.json` holds them.
EXCEPTIONS = json.loads('''[
 {"set": "wrappers", "entry": ["inrT", "ContinuousLinearMap.inr"],
  "reason": "the vertical inclusion fixes the fibre types every consumer repeats"},
 {"set": "duplicates", "entry": ["t₄", "t₁"], "reason": "two normal forms, one per API"},
 {"set": "private", "entry": ["_private.M.0.aux₂"], "reason": "a proof-local auxiliary"},
 {"set": "layering", "entry": ["PseudoRiemannian/ToMathlib/Data/V.lean", "Gone"],
  "reason": "kept for a file that no longer exists"}
]''')


class ExceptionTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.path = Path(self.tmp.name) / 'census-exceptions.json'

    def tearDown(self):
        self.tmp.cleanup()

    def test_listed_entries_pass_and_are_printed(self):
        now = current(
            wrappers=[['inlT', 'ContinuousLinearMap.inl'], ['inrT', 'ContinuousLinearMap.inr']],
            duplicates=[['t₁', 't₂'], ['t₁', 't₄']], private=[PRIVATE, '_private.M.0.aux₂'])
        debt, used, stale = census.apply_exceptions(now, EXCEPTIONS)
        self.assertEqual(census.ratchet(BASELINE, debt), ([], []))
        self.assertEqual(used, [
            'duplicates: t₁ t₄: two normal forms, one per API',
            'wrappers: inrT ContinuousLinearMap.inr: the vertical inclusion fixes the fibre types '
            'every consumer repeats',
            'private: _private.M.0.aux₂: a proof-local auxiliary'])
        self.assertEqual(stale, ['layering: PseudoRiemannian/ToMathlib/Data/V.lean Gone'])

    def test_unlisted_entry_fails(self):
        now = current(wrappers=[*BASELINE['wrappers'], ['secondFDeriv', 'fderiv']])
        debt, used, _ = census.apply_exceptions(now, EXCEPTIONS)
        self.assertEqual(used, [])
        self.assertEqual(census.ratchet(BASELINE, debt)[0], ['new wrapper: secondFDeriv → fderiv'])

    def test_listed_baseline_entry_leaves_the_debt(self):
        """An exception for an entry of the baseline moves it from debt to reviewed design."""
        listed = [{'set': 'wrappers', 'entry': BASELINE['wrappers'][0], 'reason': 'reviewed'}]
        debt, used, _ = census.apply_exceptions(BASELINE, listed)
        self.assertEqual(used, ['wrappers: inlT ContinuousLinearMap.inl: reviewed'])
        self.assertEqual(census.ratchet(BASELINE, debt),
                         ([], ['resolved wrapper: inlT → ContinuousLinearMap.inl']))

    def test_wrapper_exception_requires_exact_ordered_pair(self):
        a, b = EXCEPTIONS[0]['entry']
        debt, used, stale = census.apply_exceptions(
            current(wrappers=[[a, b], [a, 'other'], [b, a]]), [EXCEPTIONS[0]])
        self.assertEqual(debt['wrappers'], [[a, 'other'], [b, a]])
        self.assertEqual(len(used), 1)
        self.assertEqual(stale, [])

    def test_exception_arities(self):
        for kind in census.CENSUS_SETS | census.CENSUS_NAMES:
            with self.subTest(kind=kind):
                entries = [{'set': kind, 'entry': ['x'] * n, 'reason': 'reviewed'}
                           for n in range(4)]
                self.path.write_text(json.dumps(entries), encoding='utf-8')
                good, bad = census.read_exceptions(self.path)
                self.assertEqual(good, [entries[1 if kind in ('private', 'deprecated') else 2]])
                self.assertEqual(len(bad), 3)

    def test_duplicate_keys(self):
        for item in EXCEPTIONS:
            with self.subTest(kind=item['set']):
                other = item | {'reason': 'a different reason'}
                items = [item, other]
                if len(item['entry']) == 2:
                    items.append(other | {'entry': item['entry'][::-1]})
                self.path.write_text(json.dumps(items), encoding='utf-8')
                good, bad = census.read_exceptions(self.path)
                self.assertEqual(len(good), 2 if item['set'] in ('wrappers', 'layering') else 1)
                self.assertEqual(len(bad), len(items) - len(good))
                self.assertTrue(all('duplicate exception key' in msg for msg in bad))

    def test_malformed(self):
        self.path.write_text(json.dumps([
            {'set': 'wrappers', 'entry': ['inrT'], 'reason': ' '},
            {'set': 'wrappers', 'entry': ['inrT']},
            {'set': 'statements', 'entry': ['x'], 'reason': 'unknown set'},
            {'set': 'wrappers', 'entry': [], 'reason': 'empty entry'},
            {'set': [], 'entry': ['foo'], 'reason': 'invalid set type'},
            {'set': 'wrappers', 'entry': ['inrT', ' '], 'reason': 'blank target'},
            ['wrappers', 'inrT'],
            EXCEPTIONS[0]]), encoding='utf-8')
        good, bad = census.read_exceptions(self.path)
        self.assertEqual(good, [EXCEPTIONS[0]])
        self.assertEqual(len(bad), 7)
        self.assertTrue(all('non-empty reason' in b for b in bad))
        self.assertEqual(census.read_exceptions(self.path.with_name('absent.json')), ([], []))
        for text in ('[{"set": ', '{"set": "wrappers"}'):
            self.path.write_text(text, encoding='utf-8')
            self.assertEqual(len(census.read_exceptions(self.path)[1]), 1)


class UpdateTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.path = Path(self.tmp.name) / 'census-baseline.json'

    def tearDown(self):
        self.tmp.cleanup()

    def test_bootstrap_shrink_and_refusal(self):
        self.assertEqual(census.update_baseline(self.path, BASELINE), [])
        self.assertEqual(census.read_baseline(self.path), BASELINE)
        shrunk = current(wrappers=[])
        self.assertEqual(census.update_baseline(self.path, shrunk), [])
        self.assertEqual(census.read_baseline(self.path), shrunk)
        refused = census.update_baseline(self.path, BASELINE)
        self.assertEqual(refused[0], 'new wrapper: inlT → ContinuousLinearMap.inl')
        self.assertEqual(census.read_baseline(self.path), shrunk)

    def test_update_rejects_private_replacement(self):
        self.assertEqual(census.update_baseline(self.path, BASELINE), [])
        refused = census.update_baseline(self.path, current(private=['aux']))
        self.assertEqual(refused[0], 'new private declaration: aux')
        self.assertEqual(census.read_baseline(self.path), BASELINE)

    def test_excepted_entry_is_admitted_but_not_recorded(self):
        """`--update-baseline` refuses an unlisted new entry; a listed one passes and the
        baseline, which records debt only, does not hold it."""
        self.assertEqual(census.update_baseline(self.path, BASELINE), [])
        now = current(wrappers=[*BASELINE['wrappers'], ['inrT', 'ContinuousLinearMap.inr']])
        self.assertEqual(census.update_baseline(self.path, census.apply_exceptions(now, [])[0])[0],
                         'new wrapper: inrT → ContinuousLinearMap.inr')
        debt = census.apply_exceptions(now, EXCEPTIONS)[0]
        self.assertEqual(census.update_baseline(self.path, debt), [])
        self.assertEqual(census.read_baseline(self.path), BASELINE)


if __name__ == '__main__':
    unittest.main()
