module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Tactic.Linarith

/-!
# Upper tails of normalized gap masses

A collection of at most `n` gaps has total mass at most its cardinality plus
`o(n)`. If only `o(n)` gaps fall below any fixed mass less than one, the
total mass of the gaps above `11/10` is also `o(n)`.
-/

@[expose] public section

open Asymptotics Filter Finset Topology

namespace Erdos1132

/-- The mass in the upper tail is controlled by the total excess and the
number of gaps falling below `1 - δ`. A gap in the upper tail has mass at
most eleven times its own excess over one. -/
private theorem long_gap_mass_bound (gaps : Finset ℕ) (mass : ℕ → ℝ) {δ : ℝ}
    (hδ : 0 ≤ δ) (hnonneg : ∀ i ∈ gaps, 0 ≤ mass i) :
    ∑ i ∈ gaps.filter (fun i => 11 / 10 < mass i), mass i ≤
      11 * ((∑ i ∈ gaps, mass i) - gaps.card + δ * gaps.card +
        ((gaps.filter (fun i => mass i < 1 - δ)).card : ℝ)) := by
  classical
  have hpoint (i) (hi : i ∈ gaps) :
      (if 11 / 10 < mass i then mass i else 0) ≤
        11 * (mass i - 1 + δ + if mass i < 1 - δ then 1 else 0) := by
    split_ifs <;> linarith [hnonneg i hi]
  have h := sum_le_sum hpoint
  rw [← sum_filter, ← Finset.mul_sum, sum_add_distrib, sum_add_distrib, sum_sub_distrib] at h
  simpa [← sum_filter, mul_comm δ] using h

/-- If short gaps have sublinear counts at every fixed threshold below one,
an upper bound on total mass controls both the number and the physical
length of the long gaps. -/
theorem gap_deficit_statistics (gaps : ℕ → Finset ℕ) (mass length : ℕ → ℕ → ℝ)
    {c : ℝ} (hc : 0 < c) (hcard : ∀ᶠ n in atTop, (gaps n).card ≤ n)
    (hnonneg : ∀ᶠ (n : ℕ) in atTop, ∀ i ∈ gaps n,
      0 ≤ mass n i ∧ 0 ≤ length n i ∧ c * n * length n i ≤ mass n i)
    (htotal : ∀ δ > (0 : ℝ), ∀ᶠ (n : ℕ) in atTop,
      ∑ i ∈ gaps n, mass n i ≤ (gaps n).card + δ * n)
    (hshort : ∀ δ > (0 : ℝ), δ < 1 →
      (fun n => (((gaps n).filter (fun i => mass n i < 1 - δ)).card : ℝ))
        =o[atTop] (fun n : ℕ => (n : ℝ))) :
    let long n := (gaps n).filter fun i => 11 / 10 < mass n i
    (fun n => ((long n).card : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ)) ∧
      (fun n => ∑ i ∈ long n, mass n i) =o[atTop] (fun n : ℕ => (n : ℝ)) ∧
      Tendsto (fun n => ∑ i ∈ long n, length n i) atTop (𝓝 0) := by
  classical
  intro long
  have hmass : (fun n => ∑ i ∈ long n, mass n i) =o[atTop] (fun n : ℕ => (n : ℝ)) := by
    apply isLittleO_iff.mpr
    intro ε hε
    let δ := min (ε / 33) (1 / 2)
    have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
    have hδ₁ : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
    filter_upwards [hnonneg, hcard, htotal δ hδ, (hshort δ hδ hδ₁).bound hδ] with n hn hc' ht hs
    have hsum := long_gap_mass_bound (gaps n) (mass n) hδ.le (fun i hi => (hn i hi).1)
    have hsum₀ : 0 ≤ ∑ i ∈ long n, mass n i :=
      sum_nonneg fun i hi => (hn i (filter_subset _ _ hi)).1
    simp only [Real.norm_eq_abs, Nat.abs_cast, abs_of_nonneg hsum₀] at hs ⊢
    have hcount : ((gaps n).card : ℝ) ≤ n := by exact_mod_cast hc'
    have heps := mul_le_mul_of_nonneg_right (min_le_left (ε / 33) (1 / 2))
      (Nat.cast_nonneg (α := ℝ) n)
    dsimp only [long]
    linarith [mul_le_mul_of_nonneg_left hcount hδ.le,
      show δ * n ≤ ε / 33 * n from heps]
  refine ⟨?_, hmass, ?_⟩
  · apply isLittleO_iff.mpr
    intro ε hε
    filter_upwards [hmass.bound hε, hnonneg] with n h hn
    have hsum₀ : 0 ≤ ∑ i ∈ long n, mass n i :=
      sum_nonneg fun i hi => (hn i (filter_subset _ _ hi)).1
    simp only [Real.norm_eq_abs, Nat.abs_cast, abs_of_nonneg hsum₀] at h ⊢
    apply le_trans _ h
    have hcard' := (long n).card_nsmul_le_sum (mass n) (1 : ℝ) fun i hi =>
      (show (1 : ℝ) ≤ 11 / 10 by norm_num).trans (mem_filter.mp hi).2.le
    simpa using hcard'
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hmass.bound (mul_pos (half_pos hε) hc), hnonneg,
      eventually_gt_atTop (0 : ℕ)] with n h hn hnpos
    have hsum₀ : 0 ≤ ∑ i ∈ long n, mass n i :=
      sum_nonneg fun i hi => (hn i (filter_subset _ _ hi)).1
    have hlen₀ : 0 ≤ ∑ i ∈ long n, length n i :=
      sum_nonneg fun i hi => (hn i (filter_subset _ _ hi)).2.1
    simp only [Real.norm_eq_abs, Nat.abs_cast, abs_of_nonneg hsum₀] at h
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hlen₀]
    have hlen : c * n * (∑ i ∈ long n, length n i) ≤ ∑ i ∈ long n, mass n i := by
      rw [Finset.mul_sum]
      exact sum_le_sum fun i hi => (hn i (filter_subset _ _ hi)).2.2
    have hcn : 0 < c * n := mul_pos hc (by exact_mod_cast hnpos)
    apply lt_of_le_of_lt _ (half_lt_self hε)
    apply (mul_le_mul_iff_right₀ hcn).mp
    calc
      _ ≤ _ := hlen.trans h
      _ = _ := by ring

end Erdos1132
