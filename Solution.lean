module

public import Erdos1132.FinalAssembly

/-!
# Proof of Erdős Problem 1132: nested interpolation nodes

Comparator checks this theorem against the Mathlib-only statement in
`Challenge.lean`.
-/

@[expose] public section

open Filter

namespace Erdos1132

/-- On a comeager subset of the open interval, the excess over `(2/π) log n`
is unbounded along every tail of the nested rows. -/
theorem nested_unbounded_excess (nodes : ℕ → ℝ) (hdistinct : Function.Injective nodes)
    (hbounds : ∀ i, nodes i ∈ Set.Icc (-1 : ℝ) 1) :
    ∀ᶠ x in residual (Set.Ioo (-1 : ℝ) 1), ∀ M : ℝ, ∀ N : ℕ, ∃ n ≥ N,
      M < lebesgue (fun i : Fin n => nodes i.val) x.val - 2 / Real.pi * Real.log n :=
  nested_unbounded_excess_proved nodes hdistinct hbounds

end Erdos1132
