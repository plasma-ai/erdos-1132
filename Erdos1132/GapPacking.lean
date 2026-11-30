module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Asymptotics.Arith
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Counting insertions in nested interpolation rows

In Section 5 of the blueprint, each old component contains a disjoint
collection of new gaps. A new gap is acceptable when its mass reaches a fixed
threshold. Short old gaps have total new mass strictly below twice that
threshold. All other old gaps and the boundary intervals are exceptional.
-/

@[expose] public section

open Asymptotics Filter Finset Topology

namespace Erdos1132

/-- A lower bound on every selected gap gives a lower bound on the total mass
of a collection of gaps with nonnegative mass. -/
private theorem card_mul_le_gap_sum {κ : Type*} {s t : Finset κ} (hst : s ⊆ t)
    (f : κ → ℝ) (hf : ∀ g, 0 ≤ f g) {a : ℝ} (ha : ∀ g ∈ s, a ≤ f g) :
    (s.card : ℝ) * a ≤ ∑ g ∈ t, f g := by
  calc
    (s.card : ℝ) * a ≤ ∑ g ∈ s, f g := by simpa using s.card_nsmul_le_sum f a ha
    _ ≤ ∑ g ∈ t, f g := sum_le_sum_of_subset_of_nonneg hst fun g _ _ => hf g

/-- Count insertions using each unacceptable new gap once. In a short old gap,
`k` insertions give at least `k + 1` new gaps. In an exceptional component,
they give at least `k - 1` new gaps. Each acceptable new gap there consumes at
least `minLength` of physical length. -/
theorem gap_packing_bound {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (components exceptional : Finset ι) (hsub : exceptional ⊆ components)
    (gaps : ι → Finset κ) (hdisjoint : (components : Set ι).PairwiseDisjoint gaps)
    (inserted : ι → ℕ) (mass length : κ → ℝ) {threshold minLength : ℝ}
    (hthreshold : 0 < threshold) (hminLength : 0 < minLength)
    (hmass : ∀ g, 0 ≤ mass g) (hlength : ∀ g, 0 ≤ length g)
    (hacceptable : ∀ g, threshold ≤ mass g → minLength ≤ length g)
    (hshort : ∀ i ∈ components, i ∉ exceptional →
      inserted i + 1 ≤ (gaps i).card ∧ ∑ g ∈ gaps i, mass g < 2 * threshold)
    (hexceptional : ∀ i ∈ exceptional, inserted i ≤ (gaps i).card + 1) :
    ((∑ i ∈ components, inserted i : ℕ) : ℝ) ≤
      (((components.biUnion gaps).filter (fun g => mass g < threshold)).card : ℝ) +
        exceptional.card + (∑ g ∈ exceptional.biUnion gaps, length g) / minLength := by
  classical
  let bad (i : ι) := (gaps i).filter fun g => mass g < threshold
  let good (i : ι) := (gaps i).filter fun g => threshold ≤ mass g
  have hcard (i : ι) : (bad i).card + (good i).card = (gaps i).card := by
    simpa [bad, good, not_lt] using
      (gaps i).card_filter_add_card_filter_not (fun g => mass g < threshold)
  have hlocal (i : ι) (hi : i ∈ components) :
      (inserted i : ℝ) ≤ (bad i).card +
        (if i ∈ exceptional then 1 + (∑ g ∈ gaps i, length g) / minLength else 0) := by
    by_cases he : i ∈ exceptional
    · rw [ite_eq_left he]
      have hlen := card_mul_le_gap_sum (filter_subset _ (gaps i)) length hlength
        (s := good i) fun g hg => hacceptable _ (mem_filter.mp hg).2
      have hcount : inserted i ≤ (bad i).card + (good i).card + 1 := by
        simpa [hcard] using hexceptional i he
      have hcount' : (inserted i : ℝ) ≤ (bad i).card + ((good i).card : ℝ) + 1 := by
        exact_mod_cast hcount
      linarith [(le_div_iff₀ hminLength).mpr hlen]
    · rw [ite_eq_right he, add_zero]
      obtain ⟨hcount, hcap⟩ := hshort i hi he
      have hsum := card_mul_le_gap_sum (filter_subset _ (gaps i)) mass hmass
        (s := good i) fun g hg => (mem_filter.mp hg).2
      have hone : (good i).card < 2 := by
        by_contra! htwo
        have htwo' : (2 : ℝ) ≤ (good i).card := by exact_mod_cast htwo
        linarith [mul_le_mul_of_nonneg_right htwo' hthreshold.le]
      have hpartition := hcard i
      exact_mod_cast (show inserted i ≤ (bad i).card by omega)
  have hbad : (components : Set ι).PairwiseDisjoint bad := fun i hi j hj hij =>
    (hdisjoint hi hj hij).mono (filter_subset _ _) (filter_subset _ _)
  have hfilter : components.filter (· ∈ exceptional) = exceptional := by
    ext i
    exact mem_filter.trans (and_iff_right_of_imp (fun hi => hsub hi))
  have hexdisjoint : (exceptional : Set ι).PairwiseDisjoint gaps :=
    fun _ hi _ hj hij => hdisjoint (hsub hi) (hsub hj) hij
  have h := sum_le_sum hlocal
  rw [sum_add_distrib, ← sum_filter, hfilter, sum_add_distrib] at h
  rw [filter_biUnion, card_biUnion hbad, Nat.cast_sum, Nat.cast_sum, sum_biUnion hexdisjoint]
  simpa [Finset.sum_div, add_assoc] using h

/-- If the minimum acceptable length is at least a constant times `1/n`, the
packing bound gives sublinear insertions when the counts of unacceptable gaps
and exceptional components are sublinear and the exceptional length tends to zero. -/
theorem isLittleO_insertions_of_gap_packing (inserted bad exceptional : ℕ → ℕ)
    (exceptionalLength minLength : ℕ → ℝ) {c : ℝ} (hc : 0 < c)
    (hpack : ∀ᶠ n in atTop, (inserted n : ℝ) ≤ (bad n : ℝ) + exceptional n +
      exceptionalLength n / minLength n)
    (hmin : ∀ᶠ (n : ℕ) in atTop, c ≤ (n : ℝ) * minLength n)
    (hbad : (fun n => (bad n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ)))
    (hexceptional : (fun n => (exceptional n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ)))
    (hlength : Tendsto exceptionalLength atTop (𝓝 0)) :
    (fun n => (inserted n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ)) := by
  apply isLittleO_iff.mpr
  intro ε hε
  filter_upwards [hpack, hmin, (hbad.add hexceptional).bound (half_pos hε),
    hlength.eventually (gt_mem_nhds (mul_pos (half_pos hε) hc))] with n hpack hmin hcount hlen
  have hpos : 0 < minLength n := by
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) n) h]
  have hquot : exceptionalLength n / minLength n ≤ ε / 2 * n := by
    apply (div_le_iff₀ hpos).mpr
    simpa [mul_assoc] using hlen.le.trans (mul_le_mul_of_nonneg_left hmin (half_pos hε).le)
  simp only [Real.norm_eq_abs, Nat.abs_cast, abs_of_nonneg
    (add_nonneg (Nat.cast_nonneg (α := ℝ) (bad n)) (Nat.cast_nonneg (exceptional n)))] at hcount ⊢
  linarith

end Erdos1132
