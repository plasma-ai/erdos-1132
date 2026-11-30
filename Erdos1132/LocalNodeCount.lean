module

public import Erdos1132.PrefixNodes
public import Anonymous1132.Additive.LargeJumps
public import Anonymous1132.Additive.IntervalWeight

/-!
# A lower bound for the number of nodes in an interior interval
-/

@[expose] public section

open Anonymous1132 Filter Finset Real Set

namespace Erdos1132

/-- Under the critical logarithmic cap, every fixed nondegenerate interior
interval eventually contains a positive proportion of the nodes. -/
theorem eventually_positive_node_count (X : ∀ n, Nodes n) {a b l r c : ℝ}
    (hI : Icc a b ⊆ Icc (-1) 1) (hal : a < l) (hlr : l < r) (hrb : r < b)
    (hcap : ∀ᶠ n : ℕ in atTop, ∀ x ∈ Icc a b,
      (X n).lebesgue x ≤ logarithmicLevel (2 / π) c n) :
    ∃ κ > (0 : ℝ), ∀ᶠ n : ℕ in atTop, κ * n ≤ (Nodes.pointsIn (X n) l r).card := by
  classical
  let d := min (l - a) (b - r) / 2
  have hd : 0 < d := half_pos (lt_min (sub_pos.mpr hal) (sub_pos.mpr hrb))
  have hsub : Icc l r ⊆ Icc (a + 2 * d) (b - 2 * d) := by
    rintro x ⟨hl, hr⟩
    dsimp [d]
    constructor <;> linarith [min_le_left (l - a) (b - r), min_le_right (l - a) (b - r)]
  have hlip (x y : ℝ) : |intervalWeight l r x - intervalWeight l r y| ≤ 1 * |x - y| := by
    simpa using intervalWeight_lipschitz l r x y
  obtain ⟨D, _, κ, hκ, hmany⟩ := eventually_many_large_jumps X
    (hal.trans (hlr.trans hrb)) hI hd hlr.le hsub (sub_nonneg.mpr hlr.le)
    (by norm_num : (0 : ℝ) ≤ 1) (integrable_intervalWeight l r)
    (continuous_intervalWeight l r).measurable (intervalWeight_nonneg l r)
    (intervalWeight_bound hlr.le) hlip (fun _ hx => intervalWeight_zero_off hx)
    (integral_intervalWeight_sq_pos hlr) hcap
  refine ⟨κ, hκ, ?_⟩
  filter_upwards [hmany] with n hn
  rw [Nodes.card_pointsIn]
  apply hn.trans
  gcongr with i hi
  exact And.left

end Erdos1132
