module

public import Anonymous1132.Additive.IntervalWeight
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Lipschitz approximation to the indicator of an interval
-/

@[expose] public noncomputable section

open Anonymous1132 MeasureTheory Set

namespace Erdos1132

/-- The tent on `[u, v]`, scaled to reach one at distance `h` from each end. -/
def intervalCutoff (u v h x : ℝ) : ℝ := min 1 (intervalWeight u v x / h)

theorem continuous_intervalCutoff (u v h : ℝ) : Continuous (intervalCutoff u v h) :=
  continuous_const.min ((continuous_intervalWeight u v).div_const h)

theorem intervalCutoff_mem_Icc {u v h : ℝ} (hh : 0 < h) (x : ℝ) :
    intervalCutoff u v h x ∈ Icc 0 1 :=
  ⟨le_min zero_le_one (div_nonneg (intervalWeight_nonneg u v x) hh.le), min_le_left _ _⟩

theorem intervalCutoff_zero_off {u v h x : ℝ} (hx : x ∉ Icc u v) :
    intervalCutoff u v h x = 0 := by
  simp [intervalCutoff, intervalWeight_zero_off hx]

theorem intervalCutoff_eq_one {u v h x : ℝ} (hh : 0 < h) (hx : x ∈ Icc (u + h) (v - h)) :
    intervalCutoff u v h x = 1 := by
  apply min_eq_left
  apply (one_le_div hh).mpr
  exact (le_min (by linarith [hx.1]) (by linarith [hx.2])).trans (le_max_right _ _)

theorem intervalCutoff_lipschitz {u v h : ℝ} (hh : 0 < h) (x y : ℝ) :
    |intervalCutoff u v h x - intervalCutoff u v h y| ≤ (1 / h) * |x - y| := by
  have hmin := abs_min_sub_min_le_max (1 : ℝ) (intervalWeight u v x / h) 1
    (intervalWeight u v y / h)
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _), ← sub_div, abs_div, abs_of_pos hh] at hmin
  rw [one_div_mul_eq_div]
  exact hmin.trans (div_le_div_of_nonneg_right (intervalWeight_lipschitz u v x y) hh.le)

/-- Clipping a density bounded by `D` only loses mass in two strips of length `h`. -/
theorem integral_le_intervalCutoff_add {ρ : ℝ → ℝ} {u v h D : ℝ} (hh : 0 < h)
    (hmid : u + h ≤ v - h) (hρ : IntervalIntegrable ρ volume u v)
    (hb : ∀ x ∈ Icc u v, |ρ x| ≤ D) :
    (∫ x in u..v, ρ x) ≤ (∫ x, ρ x * intervalCutoff u v h x) + 2 * h * D := by
  let g x := ρ x - ρ x * intervalCutoff u v h x
  have hp := hρ.mul_continuousOn (continuous_intervalCutoff u v h).continuousOn
  have huv : u ≤ v := by linarith
  have hi {s t : ℝ} (hs : u ≤ s) (hst : s ≤ t) (ht : t ≤ v) :
      IntervalIntegrable g volume s t := by
    apply (hρ.sub hp).mono_set
    simpa only [uIcc_of_le hst, uIcc_of_le huv] using Icc_subset_Icc hs ht
  have hstrip {s t : ℝ} (hs : u ≤ s) (hst : s ≤ t) (ht : t ≤ v) :
      (∫ x in s..t, g x) ≤ (t - s) * D := by
    have hb' := intervalIntegral.integral_mono_on hst (hi hs hst ht)
      (intervalIntegrable_const (c := D)) (fun x hx => by
        have hcut := intervalCutoff_mem_Icc (u := u) (v := v) hh x
        have hval := hb x ⟨hs.trans hx.1, hx.2.trans ht⟩
        calc
          g x = ρ x * (1 - intervalCutoff u v h x) := by dsimp [g]; ring
          _ ≤ |ρ x| * 1 := mul_le_mul (le_abs_self _) (by linarith [hcut.1])
            (sub_nonneg.mpr hcut.2) (abs_nonneg _)
          _ ≤ D := by simpa using hval)
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using hb'
  have hzero : (∫ x in u + h..v - h, g x) = 0 := by
    rw [← intervalIntegral.integral_zero (a := u + h) (b := v - h)]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hmid] at hx
    simp [g, intervalCutoff_eq_one hh hx]
  have hcut : (∫ x in u..v, ρ x * intervalCutoff u v h x) =
      ∫ x, ρ x * intervalCutoff u v h x := by
    rw [intervalIntegral.integral_of_le huv, ← integral_Icc_eq_integral_Ioc]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    simp [intervalCutoff_zero_off hx]
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hi (s := u) (t := u + h) le_rfl (by linarith) (by linarith))
    (hi (s := u + h) (t := v - h) (by linarith) hmid (by linarith))
  have hadd' := intervalIntegral.integral_add_adjacent_intervals
    (hi (s := u) (t := v - h) le_rfl (by linarith) (by linarith))
    (hi (s := v - h) (t := v) (by linarith) (by linarith) le_rfl)
  have htotal : (∫ x in u..v, g x) ≤ 2 * h * D := by
    linarith [hstrip (s := u) (t := u + h) le_rfl (by linarith) (by linarith),
      hstrip (s := v - h) (t := v) (by linarith) (by linarith) le_rfl]
  unfold g at htotal
  rw [intervalIntegral.integral_sub hρ hp, hcut] at htotal
  linarith

end Erdos1132
