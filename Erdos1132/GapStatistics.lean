module

public import Erdos1132.GapDeficit
public import Erdos1132.GapMassSum
public import Erdos1132.RescaledGaps
public import Erdos1132.RowGapRanks

/-!
# Concentration of normalized gap masses

A gap below a fixed mass threshold has a deficient left endpoint. Counting
these endpoints controls the lower tail. The sum of all masses telescopes
between the retained endpoints, so its upper bound also controls the upper
tail and the physical length of the long gaps.
-/

@[expose] public section

open Anonymous1132 Asymptotics Filter Finset Real Set
open scoped Topology

namespace Erdos1132

private theorem small_gap_count_of_good_mass (X : ∀ n, Nodes n) {a b u v C δ : ℝ}
    (hI : Icc a b ⊆ Icc (-1) 1) (hau : a < u) (huv : u < v) (hvb : v < b)
    (hcap : ∀ᶠ n : ℕ in atTop, ∀ x ∈ Icc a b,
      (X n).lebesgue x ≤ logarithmicLevel (2 / π) C n)
    (hmass : ∀ᶠ n : ℕ in atTop, ∀ i j : Fin n,
      (X n).point i ∈ Icc u v → (X n).point j ∈ Icc u v →
      (X n).point i < (X n).point j → (∀ k, (X n).point k ∉ Ioo ((X n).point i) ((X n).point j)) →
      i ∉ deficientJumpNodes (X n) a b u v C →
      1 - δ ≤ Nodes.densityMass (X n) a b u ((X n).point j) -
        Nodes.densityMass (X n) a b u ((X n).point i)) :
    (fun n => (((range ((Nodes.pointsIn (X n) u v).card - 1)).filter fun i =>
      rowGap (Nodes.pointsIn (X n) u v) (Nodes.densityMass (X n) a b u) i < 1 - δ).card : ℝ))
      =o[atTop] (fun n : ℕ => (n : ℝ)) := by
  classical
  let s n := Nodes.pointsIn (X n) u v
  let bad n := deficientJumpNodes (X n) a b u v C
  let small n := (range ((s n).card - 1)).filter fun i =>
    rowGap (s n) (Nodes.densityMass (X n) a b u) i < 1 - δ
  have hcard : ∀ᶠ n : ℕ in atTop, (small n).card ≤ (bad n).card := by
    filter_upwards [hmass] with n hn
    apply le_trans _ (card_badGapRanks_le (X n) u v (bad n))
    apply Finset.card_le_card
    intro i hi
    obtain ⟨hi, hsmall⟩ := mem_filter.mp hi
    have hi' := mem_range.mp hi
    obtain ⟨k, j, hk, hj, hkj, hadj⟩ := exists_indices_rowGap (X n) (u := u) (v := v) hi'
    have hleft : i < (s n).card := by change i < (s n).card - 1 at hi'; omega
    have hright : i+1 < (s n).card := by change i < (s n).card - 1 at hi'; omega
    refine mem_badGapRanks.mpr ⟨hi', k, ?_, hk⟩
    by_contra hgood
    have hx := ((Nodes.mem_pointsIn (X n)).mp (rowVertex_mem hleft)).1
    have hy := ((Nodes.mem_pointsIn (X n)).mp (rowVertex_mem hright)).1
    rw [← hk] at hx
    rw [← hj] at hy
    have hlower := hn k j hx hy hkj hadj hgood
    rw [hk, hj] at hlower
    exact (not_lt_of_ge hlower) hsmall
  have hr := tendsto_deficientJumpNodes_card_div X hI hau huv hvb hcap
  apply isLittleO_iff.mpr
  intro ε hε
  filter_upwards [hcard, hr.eventually_lt_const hε, Nat.eventually_pos] with n hn hratio hpos
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hpos
  have h := (div_lt_iff₀ hn').mp hratio
  change ‖((small n).card : ℝ)‖ ≤ ε * ‖(n : ℝ)‖
  simpa only [Real.norm_eq_abs, Nat.abs_cast] using (Nat.cast_le.mpr hn).trans h.le

/-- Under an eventual critical bound, gaps of normalized mass below `9/10`
or above `11/10` have sublinear counts, and the latter have vanishing total length. -/
theorem critical_gap_statistics (X : ∀ n, Nodes n) {a b u v C : ℝ}
    (hI : Icc a b ⊆ Icc (-1) 1) (hau : a < u) (huv : u < v) (hvb : v < b)
    (hcap : ∀ᶠ n : ℕ in atTop, ∀ x ∈ Icc a b,
      (X n).lebesgue x ≤ logarithmicLevel (2 / π) C n)
    (hends : ∀ᶠ n in atTop, u ∈ Nodes.pointsIn (X n) u v ∧ v ∈ Nodes.pointsIn (X n) u v) :
    let s n := Nodes.pointsIn (X n) u v
    let F n := Nodes.densityMass (X n) a b u
    (fun n => ((shortMassGaps (s n) (F n)).card : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ)) ∧
      (fun n => ((longMassGaps (s n) (F n)).card : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ)) ∧
      Tendsto (fun n => ∑ i ∈ longMassGaps (s n) (F n), rowGap (s n) id i) atTop (𝓝 0) := by
  classical
  intro s F
  let gaps n := range ((s n).card - 1)
  have hcard : ∀ᶠ n in atTop, (gaps n).card ≤ n := Eventually.of_forall fun n => by
    have h : (s n).card ≤ n := by
      change (Nodes.pointsIn (X n) u v).card ≤ n
      rw [Nodes.card_pointsIn]
      exact (Finset.card_filter_le _ _).trans_eq (by simp)
    simpa [gaps] using (Nat.sub_le (s n).card 1).trans h
  have hlinear : ∀ᶠ n : ℕ in atTop, ∀ x ∈ Icc a b, (X n).lebesgue x ≤ n := by
    filter_upwards [hcap, eventually_logarithmicLevel_bounds (by positivity : 0 < 2 / π) C]
      with n hn hlev x hx
    exact (hn x hx).trans hlev.2.2
  let d := min (u-a) (b-v)
  have hd : 0 < d := lt_min (sub_pos.mpr hau) (sub_pos.mpr hvb)
  have hJ : Icc u v ⊆ Icc (a+d) (b-d) := by
    intro t ht
    obtain ⟨hut, htv⟩ := ht
    dsimp [d]
    constructor <;> linarith [min_le_left (u-a) (b-v), min_le_right (u-a) (b-v)]
  obtain ⟨c, hc, B, _, hreg⟩ := eventually_densityMass_bounds X
    (hau.trans (huv.trans hvb)) hI hd huv.le hJ hlinear
  have hnonneg : ∀ᶠ (n : ℕ) in atTop, ∀ i ∈ gaps n, 0 ≤ rowGap (s n) (F n) i ∧
      0 ≤ rowGap (s n) id i ∧ c * n * rowGap (s n) id i ≤ rowGap (s n) (F n) i := by
    filter_upwards [hreg] with n hn i hi
    change i ∈ range ((s n).card - 1) at hi
    have hlt := mem_range.mp hi
    have hleft : i < (s n).card := by omega
    have hright : i+1 < (s n).card := by omega
    have hx := ((Nodes.mem_pointsIn (X n)).mp (rowVertex_mem hleft)).1
    have hy := ((Nodes.mem_pointsIn (X n)).mp (rowVertex_mem hright)).1
    have hxy := (rowVertex_strictMonoOn (s n) hleft hright (Nat.lt_succ_self i)).le
    have hlower := (hn.2.2.2 _ _ hx.1 hxy hy.2).1
    exact ⟨(mul_nonneg (mul_nonneg hc.le n.cast_nonneg) (sub_nonneg.mpr hxy)).trans hlower,
      sub_nonneg.mpr hxy, hlower⟩
  have hinside : ∀ᶠ n in atTop, ∀ x ∈ s n, x ∈ Icc u v :=
    Eventually.of_forall fun n _ hx => ((Nodes.mem_pointsIn (X n)).mp hx).1
  have htotal := gap_mass_sum_le s F hends hinside (densityMass_le_pointsIn X hI hau huv hvb hcap)
  have hshort (δ : ℝ) (hδ : 0 < δ) (hδ' : δ < 1) :=
    small_gap_count_of_good_mass X hI hau huv hvb hcap
      (eventually_good_gap_mass X hI hau huv hvb hcap hδ hδ')
  obtain ⟨hlong, _, hlen⟩ := gap_deficit_statistics gaps (fun n => rowGap (s n) (F n))
    (fun n => rowGap (s n) id) hc hcard hnonneg htotal hshort
  refine ⟨?_, hlong, hlen⟩
  simpa only [show 1 - (1 / 10 : ℝ) = 9 / 10 by norm_num, shortMassGaps] using
    hshort (1/10) (by norm_num) (by norm_num)

end Erdos1132
