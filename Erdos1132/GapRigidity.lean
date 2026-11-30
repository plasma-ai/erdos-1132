module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith

/-!
# Excluding short normalized gaps

In Section 4 of the blueprint, the normalized interpolant has the
same value at the two endpoints of each gap. Convergence to sine excludes
this equality on closed intervals below `π` and away from zero. Convergence
of the derivatives to cosine also excludes it close to zero.
-/

@[expose] public section

open Filter Real Set

namespace Erdos1132

/-- If normalized rows converge uniformly to sine on `[0,T]` with `T < π`,
and their derivatives converge uniformly to cosine on some `[0,r]` with
`r > 0`, then eventually every value on `(0,T]` exceeds the value at zero. -/
theorem eventually_lt_of_sine_limit (F : ℕ → ℝ → ℝ) {T r : ℝ}
    (hT : 0 < T) (hTπ : T < π) (hr : 0 < r)
    (hsin : TendstoUniformlyOn F sin atTop (Icc 0 T))
    (hcos : TendstoUniformlyOn (fun n => deriv (F n)) cos atTop (Icc 0 r)) :
    ∀ᶠ n in atTop, ∀ t ∈ Ioc 0 T, F n 0 < F n t := by
  let d := min (min r T) (π / 3)
  have hd : 0 < d := lt_min (lt_min hr hT) (by positivity)
  have hdr : d ≤ r := (min_le_left _ _).trans (min_le_left _ _)
  have hdT : d ≤ T := (min_le_left _ _).trans (min_le_right _ _)
  obtain ⟨u, hu, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hdT)
    continuous_sin.continuousOn
  have hpos := sin_pos_of_pos_of_lt_pi (hd.trans_le hu.1) (hu.2.trans_lt hTπ)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hcos (1 / 2) (by norm_num),
    Metric.tendstoUniformlyOn_iff.mp hsin (sin u / 2) (half_pos hpos)] with n hncos hnsin t ht
  by_cases htd : t ≤ d
  · -- On `[0,d]`, the positive derivative gives differentiability and strict increase.
    have hderiv : ∀ x ∈ Icc 0 d, 0 < deriv (F n) x := by
      rintro x ⟨hx0, hxd⟩
      have hclose := hncos x ⟨hx0, hxd.trans hdr⟩
      have hbound := cos_le_cos_of_nonneg_of_le_pi hx0 (show π / 3 ≤ π by linarith [pi_pos])
        (hxd.trans (min_le_right _ _))
      rw [cos_pi_div_three] at hbound
      rw [Real.dist_eq, abs_lt] at hclose
      linarith [hclose.2]
    have hmono := strictMonoOn_of_deriv_pos (convex_Icc 0 d)
      (fun x hx => (differentiableAt_of_deriv_ne_zero (hderiv x hx).ne').continuousAt.continuousWithinAt)
      (fun x hx => hderiv x (interior_subset hx))
    exact hmono (left_mem_Icc.mpr hd.le) ⟨ht.1.le, htd⟩ ht.1
  · -- On `[d,T]`, the minimum of sine separates both endpoint values.
    have hzero := hnsin 0 (left_mem_Icc.mpr hT.le)
    have hpoint := hnsin t ⟨ht.1.le, ht.2⟩
    have hbound : sin u ≤ sin t := hmin (show t ∈ Icc d T from ⟨le_of_not_ge htd, ht.2⟩)
    rw [Real.dist_eq, sin_zero, abs_lt] at hzero
    rw [Real.dist_eq, abs_lt] at hpoint
    linarith [hzero.1, hpoint.2]

end Erdos1132
