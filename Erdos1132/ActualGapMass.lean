module

public import Erdos1132.DensityMass
public import Anonymous1132.Additive.BernsteinError

/-!
# From a small integrated mass to a short rescaled gap

The pointwise frequency and the density integral differ by a term tending to
zero uniformly on every gap whose normalized mass is at most one.
-/

@[expose] public section

open Anonymous1132 Filter Real Set
open scoped Topology

namespace Erdos1132

/-- On a fixed interior interval, mass below `1-δ` gives a rescaled length at
most `π*(1-δ/2)`, uniformly in the two endpoints. -/
theorem eventually_rescaled_gap_of_small_mass (X : ∀ n, Nodes n) {a b l r c δ : ℝ}
    (hI : Icc a b ⊆ Icc (-1) 1) (hal : a < l) (hlr : l < r) (hrb : r < b)
    (hcap : ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc a b,
      (X n).lebesgue t ≤ logarithmicLevel (2 / π) c n) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ x y : ℝ, l ≤ x → x < y → y ≤ r →
      Nodes.densityMass (X n) a b l y - Nodes.densityMass (X n) a b l x < 1 - δ →
      0 < localFrequency (X n) a b x * (y - x) ∧
        localFrequency (X n) a b x * (y - x) ≤ π * (1 - δ/2) := by
  let d := min (l-a) (b-r)
  have hd : 0 < d := lt_min (sub_pos.mpr hal) (sub_pos.mpr hrb)
  have hJ : Icc l r ⊆ Icc (a+d) (b-d) := by
    rintro t ⟨hlt, htr⟩
    dsimp [d]
    constructor <;> linarith [min_le_left (l-a) (b-r), min_le_right (l-a) (b-r)]
  have hlevels := eventually_logarithmicLevel_bounds (show 0 < 2/π by positivity) c
  have hlinear : ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc a b, (X n).lebesgue t ≤ n := by
    filter_upwards [hcap, hlevels] with n hn hl t ht
    exact (hn t ht).trans hl.2.2
  obtain ⟨c₀, hc₀, C, hC, hreg⟩ := eventually_densityMass_bounds X
    (hal.trans (hlr.trans hrb)) hI hd hlr.le hJ hlinear
  let K := 1 / c₀
  have hK : 0 < K := one_div_pos.mpr hc₀
  have herr : Tendsto (fun n : ℕ => (C * K^2)/(n : ℝ) + K * (1/eighthRoot n)) atTop (𝓝 0) := by
    simpa only [zero_add, mul_zero] using
      ((tendsto_natCast_atTop_atTop.const_div_atTop (C*K^2)).add (tendsto_inv_eighthRoot_nat.const_mul K))
  filter_upwards [hreg, hlevels, herr.eventually_lt_const (half_pos hδ)] with n hr hn he
  intro x y hlx hxy hyr hm
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn.1
  have hw := sub_pos.mpr hxy
  have hρ := hc₀.trans_le (hr.2.1 x ⟨hlx, hxy.le.trans hyr⟩).1
  have heighth := eighthRoot_pos hnR
  have hfreq : 0 < localFrequency (X n) a b x := by
    change 0 < π * n * (Nodes.rowDensity (X n) a b x + 1/eighthRoot n)
    positivity
  refine ⟨mul_pos hfreq hw, ?_⟩
  -- The lower density bound makes the gap width at most K/n.
  have hmass := (hr.2.2.2 x y hlx hxy.le hyr).1
  have hwidth : (n : ℝ)*(y-x) ≤ K := by
    apply (le_div_iff₀ hc₀).mpr
    nlinarith only [hmass, hm, hδ]
  -- Bound the error from freezing the density and from the frequency correction.
  have hquad := (abs_le.mp
    (Nodes.abs_densityMass_sub_linear_le (X n) hC.le hr.1 hr.2.2.1 hlx hxy.le hyr)).1
  have hquad' : (n : ℝ)*C*(y-x)^2 ≤ (C*K^2)/n := by
    apply (le_div_iff₀ hnR).mpr
    calc
      (n : ℝ)*C*(y-x)^2*n = C*((n : ℝ)*(y-x))^2 := by ring
      _ ≤ C*K^2 := by gcongr
  have hextra := mul_le_mul_of_nonneg_right hwidth (one_div_pos.mpr heighth).le
  unfold localFrequency
  change π * n * (Nodes.rowDensity (X n) a b x + 1/eighthRoot n) * (y-x) ≤ _
  rw [show π * n * (Nodes.rowDensity (X n) a b x + 1/eighthRoot n) * (y-x) =
    π * (n * Nodes.rowDensity (X n) a b x * (y-x) + (n * (y-x)) * (1/eighthRoot n)) by ring]
  apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
  linarith

end Erdos1132
