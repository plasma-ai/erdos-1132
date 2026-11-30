module

public import Erdos1132.GeometricGrowth
public import Erdos1132.NestedGapCounting

/-!
# Obstruction to unit gap masses in nested rows

Section 5 of the blueprint bounds insertions on an interval with two
boundary pieces. Here the sorted rows are compared on an interval whose
endpoints are retained nodes. The finite refinement bound forces sublinear
growth of the number of nodes in the interval, contradicting positive density.
-/

@[expose] public section

open Asymptotics Filter Finset Topology

namespace Erdos1132

/-- Positive local node density is incompatible with simultaneous upper and
lower gap concentration and a uniform comparison of successive densities. -/
theorem not_nested_gap_statistics (s : ℕ → Finset ℝ) (F : ℕ → ℝ → ℝ)
    {u v ε c d : ℝ} (hε : 0 < ε) (hc : 0 < c) (hd : 0 < d)
    (hnested : ∀ᶠ (n : ℕ) in atTop, s n ⊆ s ⌊(1 + ε) * n⌋₊)
    (hends : ∀ᶠ n in atTop, u ∈ s n ∧ v ∈ s n)
    (hinside : ∀ᶠ n in atTop, ∀ x ∈ s n, x ∈ Set.Icc u v)
    (hdensity : ∀ᶠ (n : ℕ) in atTop, d * n ≤ (s n).card)
    (hmono : ∀ᶠ n in atTop, MonotoneOn (F n) (Set.Icc u v))
    (hcompare : ∀ᶠ (n : ℕ) in atTop, ∀ x ∈ Set.Icc u v, ∀ y ∈ Set.Icc u v, x ≤ y →
      F ⌊(1 + ε) * n⌋₊ y - F ⌊(1 + ε) * n⌋₊ x ≤ 5 / 4 * (F n y - F n x))
    (hacceptable : ∀ᶠ (n : ℕ) in atTop, ∀ j < (s n).card - 1,
      9 / 10 ≤ rowGap (s n) (F n) j → c / n ≤ rowGap (s n) id j)
    (hbad : (fun n => ((shortMassGaps (s n) (F n)).card : ℝ))
      =o[atTop] (fun n : ℕ => (n : ℝ)))
    (hlong : (fun n => ((longMassGaps (s n) (F n)).card : ℝ))
      =o[atTop] (fun n : ℕ => (n : ℝ)))
    (hlength : Tendsto (fun n => ∑ i ∈ longMassGaps (s n) (F n), rowGap (s n) id i)
      atTop (𝓝 0)) : False := by
  let next (n : ℕ) := ⌊(1 + ε) * n⌋₊
  have hscale : 0 < 1 + ε := by linarith
  have hle (n : ℕ) : n ≤ next n := Nat.le_floor (by
    nlinarith [mul_nonneg hε.le (Nat.cast_nonneg (α := ℝ) n)])
  have hfloor (n : ℕ) : (next n : ℝ) ≤ (1 + ε) * n :=
    Nat.floor_le (mul_nonneg hscale.le (Nat.cast_nonneg _))
  have hnext : Tendsto next atTop atTop := tendsto_atTop_mono hle tendsto_id
  have hlinear : (fun n => (next n : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ)) :=
    IsBigO.of_bound (1 + ε) (Eventually.of_forall fun n => by simpa using hfloor n)
  let inserted (n : ℕ) := (s (next n)).card - (s n).card
  let bad (n : ℕ) := (shortMassGaps (s (next n)) (F (next n))).card
  let long (n : ℕ) := (longMassGaps (s n) (F n)).card
  let length (n : ℕ) := ∑ i ∈ longMassGaps (s n) (F n), rowGap (s n) id i
  let q := c / (1 + ε)
  have hq : 0 < q := div_pos hc hscale
  have hpack : ∀ᶠ (n : ℕ) in atTop, (inserted n : ℝ) ≤
      (bad n : ℝ) + long n + length n / (q / n) := by
    filter_upwards [hnested, hends, hnext.eventually hinside, hnext.eventually hmono,
      hcompare, hnext.eventually hacceptable, Nat.eventually_pos] with n hst huv ht hG hcmp hlen hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have hm' : 0 < (next n : ℝ) := by exact_mod_cast hn.trans_le (hle n)
    apply nested_gap_count_bound _ _ _ _ hst huv.1 huv.2 ht hG hcmp (div_pos hq hn')
    intro j hj hmass
    refine le_trans ?_ (hlen j hj hmass)
    rw [show q / n = c / ((1 + ε) * n) by rw [← div_div]]
    exact div_le_div_of_nonneg_left hc.le hm' (hfloor n)
  have hmin : ∀ᶠ (n : ℕ) in atTop, q ≤ (n : ℝ) * (q / n) := by
    filter_upwards [Nat.eventually_pos] with n hn
    simp [field]
  have hsmall := isLittleO_insertions_of_gap_packing inserted bad long length
    (fun n => q / n) hq hpack hmin ((hbad.comp_tendsto hnext).trans_isBigO hlinear) hlong hlength
  apply not_isLittleO_floor_increment (fun n => ((s n).card : ℝ)) hd hε hdensity
  apply hsmall.congr' _ EventuallyEq.rfl
  filter_upwards [hnested] with n hst
  exact Nat.cast_sub (card_le_card hst)

end Erdos1132
