module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Basic.Real.Basic

/-!
# Statement of Erdős Problem 1132: nested interpolation nodes

The definition here repeats the definition in `Challenge.lean` for the proof development.
It follows `formal-conjectures` (`FormalConjectures/ErdosProblems/1132.lean`, commit `1c24583ea0`,
Copyright 2026 The Formal Conjectures Authors, under the Apache License 2.0), using Mathlib's
`Lagrange.basis`. Comparator checks that the definitions agree.
-/

@[expose] public section

namespace Erdos1132

/-- The sum of the absolute values of the cardinal Lagrange polynomials at `t`. -/
noncomputable def lebesgue {n : ℕ} (nodes : Fin n → ℝ) (t : ℝ) : ℝ :=
  ∑ i : Fin n, |(Lagrange.basis Finset.univ nodes i).eval t|

end Erdos1132
