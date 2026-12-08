/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Compactness.LocallyCompact
public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.Topology.Bases

/-!
# Countability, metrizability and local compactness of matrix spaces

`Matrix m n R` carries the product topology of `m → n → R` (`Matrix.topologicalSpace`), but
`Matrix` is a `def`, so instances of the function space are not found for it. This file transfers
the three that make closed matrix groups such as `Matrix.indefiniteOrthogonalGroup` locally
compact, second countable and metrizable, which is what Haar measure theory on them consumes.
-/

@[expose] public section

namespace Matrix

variable {m n R : Type*} [TopologicalSpace R]

instance [Finite m] [Finite n] [LocallyCompactSpace R] : LocallyCompactSpace (Matrix m n R) :=
  inferInstanceAs <| LocallyCompactSpace (m → n → R)

instance [Countable m] [Countable n] [SecondCountableTopology R] :
    SecondCountableTopology (Matrix m n R) :=
  inferInstanceAs <| SecondCountableTopology (m → n → R)

instance [Finite m] [Finite n] [TopologicalSpace.PseudoMetrizableSpace R] :
    TopologicalSpace.PseudoMetrizableSpace (Matrix m n R) :=
  inferInstanceAs <| TopologicalSpace.PseudoMetrizableSpace (m → n → R)

end Matrix
