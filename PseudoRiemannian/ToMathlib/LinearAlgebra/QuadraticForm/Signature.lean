/-
Copyright (c) 2026 David Loeffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Loeffler
-/
module

public import Mathlib.LinearAlgebra.QuadraticForm.Signature

/-!
# The negative index is at most the dimension

`sigNeg_le_finrank`, the companion of `sigPos_le_finrank`: the fork's one-line addition to
`Mathlib/LinearAlgebra/QuadraticForm/Signature.lean`, used by `PseudoInnerProductSpace.index`.

## Port

Staged from the owner's Mathlib fork `cipollina/pseudo-riemannian-levi-civita@4267689a16` (base
`9b198489ca`), `Mathlib/LinearAlgebra/QuadraticForm/Signature.lean`, under the fork's names (mode K
in `CLAUDE.md`). Delete this staging when the stack is merged into mathlib4. Adaptations to Mathlib
`d13f23b7` (Lean v4.34.1): the fork additions are extracted beside the upstream module, with
explicit context. The proof uses `sigPos_neg` to cross the module boundary hiding the definition of
`sigNeg`.
-/

public noncomputable section

variable {R M : Type*} [AddCommGroup M] [CommRing R] [LinearOrder R] [Module R M]
  (Q : QuadraticForm R M)

lemma sigNeg_le_finrank : sigNeg Q ≤ Module.finrank R M := by
  rw [← sigPos_neg]; exact sigPos_le_finrank _
