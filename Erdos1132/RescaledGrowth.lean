module

public import Anonymous1132.Additive.InterpolantDerivative

/-!
# Growth of the rescaled interpolants on fixed complex disks
-/

@[expose] public section

open Anonymous1132 Filter Metric Real Set

namespace Erdos1132

/-- The vendored rescaled rectangle contains every fixed disk for all sufficiently large rows. -/
theorem eventually_rescaled_interpolant_growth (X : ∀ n, Nodes n) {a b d s c : ℝ}
    (hab : a < b) (hI : Icc a b ⊆ Icc (-1) 1) (hd : 0 < d) (hs : 0 < s)
    (hcap : ∀ᶠ n : ℕ in atTop, ∀ x ∈ Icc a b, (X n).lebesgue x ≤ logarithmicLevel s c n)
    (R : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ x ∈ Icc (a + 2*d) (b - 2*d),
      ∀ v : Fin n → ℝ, (∀ i, |v i| ≤ 1) → ∀ z ∈ closedBall (0 : ℂ) R,
        ‖rescaledPolynomial ((X n).interpolant v) x (localFrequency (X n) a b x)
          (logarithmicLevel s c n * exp (localRectangleLoss a b n)) z‖ ≤ exp |z.im| := by
  have hlevels := eventually_logarithmicLevel_bounds hs c
  have hlinear : ∀ᶠ n : ℕ in atTop, ∀ x ∈ Icc a b, (X n).lebesgue x ≤ n := by
    filter_upwards [hcap, hlevels] with n hn hl x hx
    exact (hn x hx).trans hl.2.2
  obtain ⟨δ, hδ, hpos⟩ := eventually_exterior_density_positive X hab hI
    (by linarith : 0 < 2*d) hlinear
  have hindex : Tendsto localRieszIndex atTop atTop := by
    refine tendsto_atTop.mpr fun k => ?_
    exact (((tendsto_pow_atTop (n := 2) (by decide)).comp tendsto_eighthRoot).eventually_ge_atTop
      (k : ℝ)).mono fun n hn => Nat.le_floor hn
  have hradius : Tendsto (fun n => (localRieszIndex n : ℝ) * π) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp hindex).atTop_mul_const pi_pos
  filter_upwards [hcap, hlinear, hlevels, hpos, eventually_interpolant_local_growth hab hI hd,
      eventually_riesz_radius (l := a) (r := b) hδ, hradius.eventually_ge_atTop R]
    with n hn hlin hlevel hρ hgrowth hrad hR x hx v hv z hz
  obtain ⟨_, hω, hwidth, hheight, _⟩ := hrad (X n) x (hρ x hx)
  have hzR : ‖z‖ ≤ R := by simpa using hz
  exact rescaledPolynomial_growth hω
    (mul_pos (zero_lt_one.trans_le hlevel.2.1) (exp_pos _))
    (hR.trans hwidth) (hR.trans hheight)
    (hgrowth (X n) hlin _ hlevel.2.1 hn x hx (hδ.le.trans (hρ x hx)) v hv)
    ((Complex.abs_re_le_norm z).trans hzR) ((Complex.abs_im_le_norm z).trans hzR)

end Erdos1132
