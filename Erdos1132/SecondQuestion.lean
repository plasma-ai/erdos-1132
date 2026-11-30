module

public import Erdos1132.Statement
public import Anonymous1132.AlmostEverywhere.Main

/-!
# The almost-everywhere lower bound for sequence prefixes

Qiyuan Gu publicly claimed the sharp lower bound for triangular arrays.
[Public proof claim](https://www.erdosproblems.com/forum/thread/1132/proof-claims#proof-claim-259)

The version 9 archive, credited to Anonymous, includes a formalization for
sequence prefixes in `checks/FormalConjecturesBridge.lean`. This module states
that specialization using this project's `lebesgue` definition.
[Version 9 archive](https://doi.org/10.5281/zenodo.22646508)
-/

@[expose] public section

open Anonymous1132 Filter MeasureTheory

namespace Erdos1132

/-- The sharp lower bound for the normalized Lebesgue functions of sequence
prefixes, almost everywhere on the open interval.

Rows `0` and `1` use Lean's totalized real division by zero, since
`Real.log 0 = Real.log 1 = 0`. On the tail `n ≥ 2` the logarithm is
positive and the quotient is ordinary real division. The limsup depends only
on that tail. -/
theorem nested_sharp_limsup (nodes : ℕ → ℝ) (hdistinct : Function.Injective nodes)
    (hbounds : ∀ i, nodes i ∈ Set.Icc (-1 : ℝ) 1) :
    ∀ᵐ x ∂volume.restrict (Set.Ioo (-1 : ℝ) 1),
      ((2 / Real.pi : ℝ) : EReal) ≤
        limsup (fun n : ℕ =>
          ((lebesgue (fun i : Fin n => nodes i.val) x / Real.log (n : ℝ) : ℝ) : EReal)) atTop := by
  let rows (n : ℕ) : Nodes n :=
    ⟨fun i => nodes i.val, hdistinct.comp Fin.val_injective, fun i => hbounds i.val⟩
  simpa only [Nodes.lebesgue, Nodes.cardinal, lebesgue, rows] using ae_lebesgue_limsup rows

end Erdos1132
