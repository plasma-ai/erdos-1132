module

import Erdos1132.SecondQuestion
import Solution

/-!
# Benchmark alignment for sequence prefixes

Run it on a built library with `lake env lean` on this file.
-/

open Erdos1132 Filter MeasureTheory Set

/-- The nested proof applies to the original sequence with just the two
hypotheses in the challenge. -/
example (nodes : ℕ → ℝ) (hdistinct : Function.Injective nodes)
    (hbounds : ∀ i, nodes i ∈ Icc (-1 : ℝ) 1) :
    ∀ᶠ x in residual (Ioo (-1 : ℝ) 1), ∀ M : ℝ, ∀ N : ℕ, ∃ n ≥ N,
      M < lebesgue (fun i : Fin n => nodes i.val) x.val - 2 / Real.pi * Real.log n :=
  nested_unbounded_excess nodes hdistinct hbounds

/-! The product definitions and benchmark propositions below follow
[Formal Conjectures, Erdős Problem 1132](https://github.com/google-deepmind/formal-conjectures/blob/1c24583ea073e86bd5031907bcbbd7ea1ca70d70/FormalConjectures/ErdosProblems/1132.lean).
Copyright 2026 The Formal Conjectures Authors, under the Apache License 2.0.
-/

namespace Benchmark

private noncomputable def lagrangeBasis (n : ℕ) (x : ℕ → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  (∏ i ∈ (Finset.range n).erase k, (t - x i)) / ∏ i ∈ (Finset.range n).erase k, (x k - x i)

private noncomputable def lebesgueFunction (n : ℕ) (x : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, |lagrangeBasis n x k t|

/-- Evaluating the polynomial gives the benchmark product for each index in the row. -/
private theorem eval_basis_eq (n : ℕ) (x : ℕ → ℝ) (k : Fin n) (t : ℝ) :
    (Lagrange.basis Finset.univ (fun i : Fin n => x i.val) k).eval t = lagrangeBasis n x k t := by
  have herase : (Finset.range n).erase k.val = (Finset.univ.erase k).map Fin.valEmbedding := by
    simp [Nat.Iio_eq_range]
  simp only [lagrangeBasis, herase, Finset.prod_map, Fin.valEmbedding_apply, Lagrange.basis,
    Polynomial.eval_prod, Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_sub, Polynomial.eval_X, div_eq_inv_mul, Finset.prod_mul_distrib,
    Finset.prod_inv_distrib]

private theorem lebesgue_eq (n : ℕ) (x : ℕ → ℝ) (t : ℝ) :
    lebesgue (fun i : Fin n => x i.val) t = lebesgueFunction n x t := by
  simp only [lebesgue, eval_basis_eq, lebesgueFunction]
  exact Fin.sum_univ_eq_sum_range (fun k => |lagrangeBasis n x k t|) n

/-- Part (i) follows by choosing the absolute constant zero for sequence prefixes. -/
example :
    ∀ x : ℕ → ℝ, (∀ k, x k ∈ Icc (-1 : ℝ) 1) → Function.Injective x →
      ∃ t ∈ Ioo (-1 : ℝ) 1, ∃ C : ℝ, ∃ᶠ n : ℕ in atTop,
        2 / Real.pi * Real.log n - C < lebesgueFunction n x t := by
  intro x hbounds hdistinct
  obtain ⟨t, ht, h⟩ :=
    exists_frequently_above_log_of_residual x (nested_unbounded_excess x hdistinct hbounds)
  exact ⟨t, ht, 0, by simpa only [sub_zero, lebesgue_eq] using h⟩

/-- The formulation of Erdős Problems AI, a wiki maintained by Plasma AI, chooses one absolute
constant for all sequences. -/
example :
    ∃ C : ℝ, ∀ x : ℕ → ℝ, (∀ k, x k ∈ Icc (-1 : ℝ) 1) → Function.Injective x →
      ∃ t ∈ Ioo (-1 : ℝ) 1, ∃ᶠ n : ℕ in atTop,
        2 / Real.pi * Real.log n - C < lebesgueFunction n x t := by
  refine ⟨0, ?_⟩
  intro x hbounds hdistinct
  obtain ⟨t, ht, h⟩ :=
    exists_frequently_above_log_of_residual x (nested_unbounded_excess x hdistinct hbounds)
  exact ⟨t, ht, by simpa only [sub_zero, lebesgue_eq] using h⟩

/-- The quotient and frequent-inequality formulations agree at each point.
On the tail of rows of size at least two, the logarithm is positive. -/
private theorem limsup_iff_frequently_lower_bound (x : ℕ → ℝ) (t : ℝ) :
    ((2 / Real.pi : ℝ) : EReal) ≤
      limsup (fun n : ℕ => ((lebesgueFunction n x t / Real.log n : ℝ) : EReal)) atTop ↔
    ∀ ε > (0 : ℝ), ∃ᶠ n : ℕ in atTop,
      (2 / Real.pi - ε) * Real.log n ≤ lebesgueFunction n x t := by
  have hlog : ∀ᶠ n : ℕ in atTop, 0 < Real.log (n : ℝ) := by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    exact Real.log_pos (by exact_mod_cast (show 1 < n from hn))
  constructor
  · intro h ε hε
    have hlt : ((2 / Real.pi - ε : ℝ) : EReal) < ((2 / Real.pi : ℝ) : EReal) :=
      EReal.coe_lt_coe_iff.mpr (sub_lt_self _ hε)
    exact ((frequently_lt_of_lt_limsup (h := hlt.trans_le h)).and_eventually hlog).mono
      fun _ ⟨hn, hnlog⟩ => ((lt_div_iff₀ hnlog).mp (EReal.coe_lt_coe_iff.mp hn)).le
  · intro h
    apply (le_limsup_iff').mpr
    intro y hy
    obtain ⟨r, hyr, hr⟩ := EReal.exists_rat_btwn_of_lt hy
    have hr' := EReal.coe_lt_coe_iff.mp hr
    exact ((h (2 / Real.pi - (r : ℝ)) (sub_pos.mpr hr')).and_eventually hlog).mono
      fun n ⟨hn, hnlog⟩ => by
        rw [sub_sub_cancel] at hn
        exact hyr.le.trans (EReal.coe_le_coe_iff.mpr ((le_div_iff₀ hnlog).mpr hn))

/-- The prefix theorem gives the second benchmark proposition. -/
example :
    ∀ x : ℕ → ℝ, (∀ k, x k ∈ Icc (-1 : ℝ) 1) → Function.Injective x →
      ∀ᵐ t ∂(volume.restrict (Ioo (-1 : ℝ) 1)),
        ∀ ε > (0 : ℝ), ∃ᶠ n : ℕ in atTop,
          (2 / Real.pi - ε) * Real.log n ≤ lebesgueFunction n x t := by
  intro x hbounds hdistinct
  filter_upwards [nested_sharp_limsup x hdistinct hbounds] with t ht
  exact (limsup_iff_frequently_lower_bound x t).mp (by simpa only [lebesgue_eq] using ht)

end Benchmark
