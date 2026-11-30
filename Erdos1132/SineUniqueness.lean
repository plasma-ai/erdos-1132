module

public import Anonymous1132.Additive.FiniteRiesz
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Uniqueness from the zeros of cosine

An entire function of the prescribed growth which agrees with sine at every
zero of cosine differs from sine by a constant multiple of cosine. Its value
at the origin determines that constant.
-/

@[expose] public section

open Complex Filter Metric Set
open scoped Topology

namespace Erdos1132

/-- Dividing by an entire function with simple zeros gives an entire quotient
when the numerator vanishes at each of those zeros. -/
private theorem exists_entire_quotient {f g : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hzeros : ∀ z, g z = 0 → f z = 0 ∧ deriv g z ≠ 0) :
    ∃ q : ℂ → ℂ, Differentiable ℂ q ∧ ∀ z, f z = q z * g z := by
  classical
  let q (z : ℂ) := if g z = 0 then deriv f z / deriv g z else f z / g z
  refine ⟨q, ?_, ?_⟩
  · intro a
    by_cases hga : g a = 0
    · -- The two divided differences cancel the common linear factor at a zero.
      obtain ⟨hfa, hsimple⟩ := hzeros a hga
      have hd {h : ℂ → ℂ} (hh : Differentiable ℂ h) : Differentiable ℂ (dslope h a) :=
        differentiableOn_univ.mp ((Complex.differentiableOn_dslope univ_mem).mpr hh.differentiableOn)
      have hden : dslope g a a ≠ 0 := by simpa using hsimple
      apply ((hd hf a).div (hd hg a) hden).congr_of_eventuallyEq
      filter_upwards [(hd hg a).continuousAt.eventually_ne hden] with z hz
      by_cases hza : z = a
      · subst z
        simp [q, hga]
      · have hgz : g z ≠ 0 := by
          rw [dslope_of_ne _ hza, slope_def_field, hga, sub_zero] at hz
          exact fun h => hz (by rw [h, zero_div])
        simp only [q, ite_eq_right hgz, dslope_of_ne _ hza, slope_def_field, hfa, hga, sub_zero,
          Pi.div_apply, div_div_div_cancel_right₀ (sub_ne_zero.mpr hza)]
    · apply ((hf a).div (hg a) hga).congr_of_eventuallyEq
      filter_upwards [(hg a).continuousAt.eventually_ne hga] with z hz
      simp [q, hz]
  · intro z
    by_cases hz : g z = 0
    · simp [hz, (hzeros z hz).1]
    · simp [q, hz]

/-- The growth bound and agreement with sine at the zeros of cosine
determine the entire function once its value at zero is fixed. -/
theorem eq_sin_of_eq_on_cos_zeros {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hgrowth : ∀ z, ‖F z‖ ≤ Real.exp |z.im|)
    (hnodes : ∀ z, cos z = 0 → F z = sin z) (hzero : F 0 = 0) : F = sin := by
  obtain ⟨q, hq, hfactor⟩ := exists_entire_quotient (hF.sub differentiable_sin)
    differentiable_cos (fun z hz => by
      refine ⟨sub_eq_zero.mpr (hnodes z hz), ?_⟩
      rw [Complex.deriv_cos, neg_ne_zero]
      intro h
      simpa [h, hz] using sin_sq_add_cos_sq z)
  have hbound (z : ℂ) : ‖q z‖ ≤ 16 := by
    obtain ⟨m, hm⟩ := exists_nat_gt (‖z‖ / Real.pi)
    have hmpos : 0 < (m : ℝ) := lt_of_le_of_lt (by positivity) hm
    have hm1 : 1 ≤ m := Nat.succ_le_of_lt (by exact_mod_cast hmpos)
    have hz : z ∈ ball (0 : ℂ) (m * Real.pi) := by
      simpa [mem_ball] using (div_lt_iff₀ Real.pi_pos).mp hm
    apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hq.diffContOnCl _
      (subset_closure hz)
    intro w hw
    have hcircle := Anonymous1132.exp_im_le_eight_norm_cos hm1
      (by simpa [mem_sphere] using frontier_ball_subset_sphere hw : ‖w‖ = m * Real.pi)
    have hpos : 0 < ‖cos w‖ := by linarith [Real.exp_pos |w.im|]
    apply le_of_mul_le_mul_right _ hpos
    calc
      ‖q w‖ * ‖cos w‖ = ‖F w - sin w‖ := by
        rw [← norm_mul]
        exact congrArg norm (hfactor w).symm
      _ ≤ ‖F w‖ + ‖sin w‖ := norm_sub_le _ _
      _ ≤ 16 * ‖cos w‖ := by linarith [hgrowth w, Anonymous1132.norm_sin_le_exp_im w]
  have hb : Bornology.IsBounded (range q) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨16, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact hbound z
  have hq0 : q 0 = 0 := by simpa [hzero] using (hfactor 0).symm
  funext z
  have hqz := (hq.apply_eq_apply_of_bounded hb z 0).trans hq0
  apply sub_eq_zero.mp
  simpa [hqz] using hfactor z

end Erdos1132
