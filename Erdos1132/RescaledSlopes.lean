module

public import Erdos1132.NearMaximalJumps

/-!
# Derivative of the normalized interpolant

For a sequence of nodes with near-maximal jumps, the right derivative reaches
the sharp upper bound in relative terms. The rectangle loss and the correction
to the local frequency both tend to zero under the vendored scaling.
-/

@[expose] public noncomputable section

open Anonymous1132 Filter Real Set
open scoped Topology

namespace Erdos1132

private theorem tendsto_div_of_sqrt_deficit {U V : ℕ → ℝ} (hU : Tendsto U atTop atTop)
    (hV : ∀ᶠ n in atTop, V n ∈ Icc (U n - 2 * Real.sqrt (U n)) (U n)) :
    Tendsto (fun n => V n / U n) atTop (𝓝 1) := by
  have hi : Tendsto (fun n => (Real.sqrt (U n))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hU)
  have hl : Tendsto (fun n => 1 - 2 * (Real.sqrt (U n))⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hi.const_mul 2)
  have hp := hU.eventually (eventually_gt_atTop (0 : ℝ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
  · filter_upwards [hp, hV] with n hn hv
    have hh := div_le_div_of_nonneg_right hv.1 hn.le
    rwa [sub_div, div_self hn.ne', mul_div_assoc, Real.sqrt_div_self] at hh
  · filter_upwards [hp, hV] with n hn hv
    exact (div_le_one hn).mpr hv.2

private theorem tendsto_div_add_of_uniform_lower {ρ δ : ℕ → ℝ} {p : ℝ} (hp : 0 < p)
    (hρ : ∀ᶠ n in atTop, p ≤ ρ n) (hδ : ∀ᶠ n in atTop, 0 ≤ δ n)
    (hlim : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n => ρ n / (ρ n + δ n)) atTop (𝓝 1) := by
  have herr : Tendsto (fun n => δ n / (ρ n + δ n)) atTop (𝓝 0) := by
    apply squeeze_zero'
    · filter_upwards [hρ, hδ] with n hn hd
      exact div_nonneg hd (add_nonneg (hp.le.trans hn) hd)
    · filter_upwards [hρ, hδ] with n hn hd
      exact div_le_div_of_nonneg_left hd hp (hn.trans (le_add_of_nonneg_right hd))
    · simpa using hlim.div_const p
  have h := tendsto_const_nhds.sub herr (a := (1 : ℝ))
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [hρ, hδ] with n hn hd
  have hpos : 0 < ρ n + δ n := add_pos_of_pos_of_nonneg (hp.trans_le hn) hd
  field_simp
  ring

/-- Along a sequence of good nodes, the right derivative divided by the
frequency and amplitude of the rescaled polynomial tends to one. -/
theorem tendsto_normalized_right_slope (X : ∀ n, Nodes n) {a b l r c : ℝ}
    (hI : Icc a b ⊆ Icc (-1) 1) (hal : a < l) (hlr : l < r) (hrb : r < b)
    (hcap : ∀ᶠ n : ℕ in atTop, ∀ x ∈ Icc a b,
      (X n).lebesgue x ≤ logarithmicLevel (2 / π) c n)
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) (i : ∀ k, Fin (m k))
    (hinterior : ∀ᶠ k in atTop, (X (m k)).point (i k) ∈ Icc l r)
    (hgood : ∀ᶠ k in atTop, i k ∉ deficientJumpNodes (X (m k)) a b l r c) :
    Tendsto (fun k =>
      let row := X (m k)
      let x := row.point (i k)
      derivWithin row.lebesgue (Ioi x) x /
        (localFrequency row a b x *
          (logarithmicLevel (2 / π) c (m k) * exp (localRectangleLoss a b (m k)))))
      atTop (𝓝 1) := by
  let x (k : ℕ) := (X (m k)).point (i k)
  let ρ (k : ℕ) := (X (m k)).exteriorDensity a b (X (m k)).potentialNormalization (x k) 0
  let δ (k : ℕ) := 1 / eighthRoot (m k)
  let A (k : ℕ) := logarithmicLevel (2 / π) c (m k)
  let U (k : ℕ) := A k + 1
  let S (k : ℕ) := derivWithin (X (m k)).lebesgue (Ioi (x k)) (x k)
  let V (k : ℕ) := S k / (π * m k * ρ k)
  have hc : 0 < 2 / π := by positivity
  have hA : Tendsto A atTop atTop :=
    (tendsto_atTop_add_const_right atTop c
      ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hc)).comp hm
  have hU : Tendsto U atTop atTop := tendsto_atTop_add_const_right atTop 1 hA
  have hV : ∀ᶠ k in atTop, V k ∈ Icc (U k - 2 * √(U k)) (U k) := by
    filter_upwards [hm.eventually (eventually_node_slopes_near_maximal X hI hal hlr hrb hcap),
      hinterior, hgood] with k hk hin hg
    exact (hk (i k) hin hg).1
  have hscale := tendsto_div_of_sqrt_deficit hU hV
  have hlevels : Tendsto (fun k => U k / A k) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1:ℝ))).add (hA.const_div_atTop 1)
    simp only [add_zero] at h
    apply h.congr'
    filter_upwards [hA.eventually_gt_atTop 0] with k hk
    dsimp [U]
    field_simp
  have hd : 0 < min (l-a) (b-r) := lt_min (sub_pos.mpr hal) (sub_pos.mpr hrb)
  have hsub : Icc l r ⊆ Icc (a + min (l-a) (b-r)) (b - min (l-a) (b-r)) := by
    rintro t ⟨ht, ht'⟩
    constructor <;> linarith [min_le_left (l-a) (b-r), min_le_right (l-a) (b-r)]
  have hΛ : ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc a b, (X n).lebesgue t ≤ n := by
    filter_upwards [hcap, eventually_logarithmicLevel_bounds hc c] with n hn hlevel t ht
    exact (hn t ht).trans hlevel.2.2
  obtain ⟨p, hp, hpos⟩ := eventually_exterior_density_positive X (hal.trans (hlr.trans hrb)) hI hd hΛ
  have hρ : ∀ᶠ k in atTop, p ≤ ρ k := by
    filter_upwards [hm.eventually hpos, hinterior] with k hk hkI
    exact hk (x k) (hsub hkI)
  have hδ : ∀ᶠ k in atTop, 0 ≤ δ k := by
    filter_upwards [hm.eventually_gt_atTop 0] with k hk
    exact (one_div_pos.mpr (eighthRoot_pos (by exact_mod_cast hk))).le
  have hfreq := tendsto_div_add_of_uniform_lower hp hρ hδ (tendsto_inv_eighthRoot_nat.comp hm)
  have hloss : Tendsto (fun k => exp (localRectangleLoss a b (m k))) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.exp_zero] using
      (Real.continuous_exp.tendsto 0).comp ((tendsto_localRectangleLoss a b).comp hm)
  have hlim := ((hscale.mul hlevels).mul hfreq).div hloss one_ne_zero
  simp only [one_mul, div_one] at hlim
  apply hlim.congr'
  filter_upwards [hA.eventually_gt_atTop 0, hU.eventually_gt_atTop 0, hρ, hm.eventually_gt_atTop 0]
    with k hAk hUk hρk hmk
  have hρk' : ρ k ≠ 0 := (hp.trans_le hρk).ne'
  have hmk' : (m k : ℝ) ≠ 0 := by exact_mod_cast hmk.ne'
  change V k / U k * (U k / A k) * (ρ k / (ρ k + δ k)) / _ =
    S k / ((π * m k * (ρ k + δ k)) * (A k * _))
  dsimp only [V]
  field_simp [hAk.ne', hUk.ne', hρk', hmk', Real.pi_ne_zero]

/-- The complex derivative at zero tends to one for the rescaled polynomial
pieces on the right of good nodes. -/
theorem tendsto_rescaled_interpolant_deriv (X : ∀ n, Nodes n) {a b l r c : ℝ}
    (hI : Icc a b ⊆ Icc (-1) 1) (hal : a < l) (hlr : l < r) (hrb : r < b)
    (hcap : ∀ᶠ n : ℕ in atTop, ∀ x ∈ Icc a b,
      (X n).lebesgue x ≤ logarithmicLevel (2 / π) c n)
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) (i : ∀ k, Fin (m k))
    (hinterior : ∀ᶠ k in atTop, (X (m k)).point (i k) ∈ Icc l r)
    (hgood : ∀ᶠ k in atTop, i k ∉ deficientJumpNodes (X (m k)) a b l r c)
    (v : ∀ k, Fin (m k) → ℝ)
    (hpiece : ∀ᶠ k in atTop,
      let row := X (m k)
      let x := row.point (i k)
      (row.interpolant (v k)).derivative.eval x = derivWithin row.lebesgue (Ioi x) x) :
    Tendsto (fun k =>
      let row := X (m k)
      let x := row.point (i k)
      deriv (rescaledPolynomial (row.interpolant (v k)) x (localFrequency row a b x)
        (logarithmicLevel (2 / π) c (m k) * exp (localRectangleLoss a b (m k)))) 0)
      atTop (𝓝 1) := by
  have h := tendsto_normalized_right_slope X hI hal hlr hrb hcap hm i hinterior hgood
  have hc := Filter.tendsto_ofReal_iff.mpr h
  rw [Complex.ofReal_one] at hc
  apply hc.congr'
  filter_upwards [hpiece] with k hk
  simp only [rescaledPolynomial_deriv, hk]

end Erdos1132
