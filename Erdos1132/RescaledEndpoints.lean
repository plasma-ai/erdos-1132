module

public import Anonymous1132.Additive.RescaledRiesz
public import Anonymous1132.Additive.BernsteinError

/-!
# Values of rescaled interpolants at the ends of a gap

Rescaling preserves equality of the interior gap endpoints. At an interpolation
node the original value is one, so the normalized value tends to zero as the
amplitude grows.
-/

@[expose] public section

open Anonymous1132 Filter Polynomial Real Set
open scoped Topology

namespace Erdos1132

/-- The origin in the normalized coordinates is the left endpoint. -/
theorem rescaledPolynomial_at_zero (p : ℝ[X]) (x ω M : ℝ) :
    rescaledPolynomial p x ω M 0 = ((p.eval x / M : ℝ) : ℂ) := by
  simp only [rescaledPolynomial, zero_div, add_zero, real_polynomial_eval₂_real, Complex.ofReal_div]

/-- The right endpoint in the normalized coordinates is its distance from the left times the frequency. -/
theorem rescaledPolynomial_at_right (p : ℝ[X]) (x y M : ℝ) {ω : ℝ} (hω : ω ≠ 0) :
    rescaledPolynomial p x ω M ((ω * (y-x) : ℝ) : ℂ) = ((p.eval y / M : ℝ) : ℂ) := by
  have htt : (x : ℂ) + ((ω * (y-x) : ℝ) : ℂ) / (ω : ℂ) = y := by
    rw [← Complex.ofReal_div, ← Complex.ofReal_add, mul_div_cancel_left₀ _ hω, add_sub_cancel]
  simp only [rescaledPolynomial, htt, real_polynomial_eval₂_real, Complex.ofReal_div]

/-- A normalized polynomial piece has the same real value at both interpolation nodes. -/
theorem rescaledPolynomial_endpoint_re_eq (p : ℝ[X]) (x y M : ℝ) {ω : ℝ} (hω : 0 < ω)
    (hx : p.eval x = 1) (hy : p.eval y = 1) :
    (rescaledPolynomial p x ω M 0).re = (rescaledPolynomial p x ω M ((ω * (y-x) : ℝ) : ℂ)).re := by
  rw [rescaledPolynomial_at_zero, rescaledPolynomial_at_right p x y M hω.ne', hx, hy]

/-- The inverse amplitude tends to zero at every positive logarithmic scale. -/
theorem tendsto_inv_rescaled_amplitude (a b s c : ℝ) (hs : 0 < s) :
    Tendsto (fun n => ((1 / (logarithmicLevel s c n * exp (localRectangleLoss a b n)) : ℝ) : ℂ))
      atTop (𝓝 0) := by
  have hlevel : Tendsto (logarithmicLevel s c) atTop atTop :=
    tendsto_atTop_add_const_right atTop c
      ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hs)
  have hloss : Tendsto (fun n => exp (localRectangleLoss a b n)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.exp_zero] using
      (Real.continuous_exp.tendsto 0).comp (tendsto_localRectangleLoss a b)
  have h := (hlevel.const_div_atTop 1).div hloss one_ne_zero
  simpa only [Pi.div_apply, zero_div, div_div, Complex.ofReal_zero] using
    (Filter.tendsto_ofReal_iff.mpr h)

/-- The normalized value at the left interpolation node tends to zero along any diverging row indices. -/
theorem tendsto_rescaledPolynomial_zero {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (p : ℕ → ℝ[X]) (x ω : ℕ → ℝ) (a b c : ℝ) (hx : ∀ᶠ k in atTop, (p k).eval (x k) = 1) :
    Tendsto (fun k => rescaledPolynomial (p k) (x k) (ω k)
      (logarithmicLevel (2 / π) c (m k) * exp (localRectangleLoss a b (m k))) 0) atTop (𝓝 0) := by
  apply ((tendsto_inv_rescaled_amplitude a b (2 / π) c (by positivity)).comp hm).congr'
  filter_upwards [hx] with k hk
  simp only [Function.comp_apply, rescaledPolynomial_at_zero, hk]

end Erdos1132
