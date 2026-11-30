module

public import Erdos1132.NestedDensity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Normalized mass of intervals between interpolation nodes

On a compact interior interval the local density is bounded, positive, and
Lipschitz. Its primitive gives an additive measure of consecutive gaps.
-/

@[expose] public section

open Anonymous1132 Filter MeasureTheory Set

namespace Erdos1132

namespace Nodes

variable {n m : ℕ}

/-- The vendored local density on the real axis, with the row's potential normalization. -/
noncomputable abbrev rowDensity (X : Nodes n) (a b x : ℝ) : ℝ :=
  X.exteriorDensity a b X.potentialNormalization x 0

/-- Normalized mass accumulated from the left endpoint `u` to `x`. -/
noncomputable def densityMass (X : Nodes n) (a b u x : ℝ) : ℝ :=
  n * ∫ t in u..x, rowDensity X a b t

/-- Subtracting two values of the primitive gives the mass between them. -/
theorem densityMass_sub (X : Nodes n) {a b u v x y : ℝ}
    (hρ : IntervalIntegrable (rowDensity X a b) volume u v)
    (hux : u ≤ x) (hxy : x ≤ y) (hyv : y ≤ v) :
    densityMass X a b u y - densityMass X a b u x = n * ∫ t in x..y, rowDensity X a b t := by
  have huv := hux.trans (hxy.trans hyv)
  have hsub {z : ℝ} (huz : u ≤ z) (hzv : z ≤ v) :
      IntervalIntegrable (rowDensity X a b) volume u z :=
    hρ.mono_set (by simpa only [uIcc_of_le huz, uIcc_of_le huv] using
      (Icc_subset_Icc le_rfl hzv : Icc u z ⊆ Icc u v))
  rw [densityMass, densityMass, ← mul_sub,
    intervalIntegral.integral_interval_sub_left (hsub (hux.trans hxy) hyv) (hsub hux (hxy.trans hyv))]

/-- Pointwise bounds for the density give linear bounds for the mass of every gap. -/
theorem densityMass_sub_bounds (X : Nodes n) {a b u v x y c C : ℝ}
    (hρ : IntervalIntegrable (rowDensity X a b) volume u v)
    (hb : ∀ t ∈ Icc u v, c ≤ rowDensity X a b t ∧ rowDensity X a b t ≤ C)
    (hux : u ≤ x) (hxy : x ≤ y) (hyv : y ≤ v) :
    c * n * (y - x) ≤ densityMass X a b u y - densityMass X a b u x ∧
      densityMass X a b u y - densityMass X a b u x ≤ C * n * (y - x) := by
  rw [densityMass_sub X hρ hux hxy hyv]
  have hsub := Icc_subset_Icc hux hyv
  have hi : IntervalIntegrable (rowDensity X a b) volume x y :=
    hρ.mono_set (by simpa only [uIcc_of_le hxy, uIcc_of_le (hux.trans (hxy.trans hyv))] using hsub)
  have hlow := intervalIntegral.integral_mono_on hxy (intervalIntegrable_const (c := c)) hi
    (fun t ht => (hb t (hsub ht)).1)
  have hhigh := intervalIntegral.integral_mono_on hxy hi (intervalIntegrable_const (c := C))
    (fun t ht => (hb t (hsub ht)).2)
  simp only [intervalIntegral.integral_const, smul_eq_mul] at hlow hhigh
  constructor
  · calc
      c * n * (y-x) = n * ((y-x) * c) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlow n.cast_nonneg
  · calc
      _ ≤ n * ((y-x) * C) := mul_le_mul_of_nonneg_left hhigh n.cast_nonneg
      _ = C * n * (y-x) := by ring

/-- A comparison of two rows' normalized densities passes to all their gap masses. -/
theorem densityMass_sub_le_of_le (X : Nodes n) (Y : Nodes m) {a b u v x y K : ℝ}
    (hX : IntervalIntegrable (rowDensity X a b) volume u v)
    (hY : IntervalIntegrable (rowDensity Y a b) volume u v)
    (hb : ∀ t ∈ Icc u v, m * rowDensity Y a b t ≤ K * (n * rowDensity X a b t))
    (hux : u ≤ x) (hxy : x ≤ y) (hyv : y ≤ v) :
    densityMass Y a b u y - densityMass Y a b u x ≤
      K * (densityMass X a b u y - densityMass X a b u x) := by
  rw [densityMass_sub X hX hux hxy hyv, densityMass_sub Y hY hux hxy hyv]
  have hsub := Icc_subset_Icc hux hyv
  have hsub' : uIcc x y ⊆ uIcc u v := by
    simpa only [uIcc_of_le hxy, uIcc_of_le (hux.trans (hxy.trans hyv))] using hsub
  simpa only [intervalIntegral.integral_const_mul] using intervalIntegral.integral_mono_on hxy
    ((hY.mono_set hsub').const_mul (m : ℝ)) (((hX.mono_set hsub').const_mul (n : ℝ)).const_mul K)
    (fun t ht => hb t (hsub ht))

/-- On a Lipschitz interval, freezing the density at a gap's left endpoint makes an
error at most the Lipschitz constant times its squared length and the row size. -/
theorem abs_densityMass_sub_linear_le (X : Nodes n) {a b u v x y L : ℝ} (hL : 0 ≤ L)
    (hρ : IntervalIntegrable (rowDensity X a b) volume u v)
    (hlip : ∀ s ∈ Icc u v, ∀ t ∈ Icc u v, |rowDensity X a b s - rowDensity X a b t| ≤ L * |s-t|)
    (hux : u ≤ x) (hxy : x ≤ y) (hyv : y ≤ v) :
    |densityMass X a b u y - densityMass X a b u x - n * rowDensity X a b x * (y-x)| ≤
      n * L * (y-x)^2 := by
  have hsub := Icc_subset_Icc hux hyv
  have hi : IntervalIntegrable (rowDensity X a b) volume x y :=
    hρ.mono_set (by simpa only [uIcc_of_le hxy, uIcc_of_le (hux.trans (hxy.trans hyv))] using hsub)
  have hx : x ∈ Icc u v := ⟨hux, hxy.trans hyv⟩
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := x) (b := y)
    (f := fun t => rowDensity X a b t - rowDensity X a b x) (C := L * (y-x)) (by
      intro t ht
      rw [uIoc_of_le hxy] at ht
      rw [Real.norm_eq_abs]
      have h := hlip t (hsub ⟨ht.1.le, ht.2⟩) x hx
      rw [abs_of_nonneg (sub_nonneg.mpr ht.1.le)] at h
      exact h.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 x) hL))
  rw [intervalIntegral.integral_sub hi intervalIntegrable_const, intervalIntegral.integral_const,
    smul_eq_mul, mul_comm (y-x), Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hxy)] at h
  rw [mul_assoc, ← sq] at h
  rw [densityMass_sub X hρ hux hxy hyv, mul_assoc, ← mul_sub, abs_mul, abs_of_nonneg n.cast_nonneg, mul_assoc]
  exact mul_le_mul_of_nonneg_left h n.cast_nonneg

end Nodes

/-- A local Lebesgue bound gives common positive density bounds, a common Lipschitz
constant, and linear control of every interior mass increment for all late rows. -/
theorem eventually_densityMass_bounds (X : ∀ n, Nodes n) {a b d u v : ℝ}
    (hab : a < b) (hI : Icc a b ⊆ Icc (-1) 1) (hd : 0 < d) (huv : u ≤ v)
    (hJ : Icc u v ⊆ Icc (a+d) (b-d))
    (hΛ : ∀ᶠ n : ℕ in atTop, ∀ x ∈ Icc a b, (X n).lebesgue x ≤ n) :
    ∃ c > 0, ∃ C > 0, ∀ᶠ n : ℕ in atTop,
      IntervalIntegrable (Nodes.rowDensity (X n) a b) volume u v ∧
      (∀ t ∈ Icc u v, c ≤ Nodes.rowDensity (X n) a b t ∧ Nodes.rowDensity (X n) a b t ≤ C) ∧
      (∀ s ∈ Icc u v, ∀ t ∈ Icc u v,
        |Nodes.rowDensity (X n) a b s - Nodes.rowDensity (X n) a b t| ≤ C * |s-t|) ∧
      (∀ x y, u ≤ x → x ≤ y → y ≤ v →
        c * n * (y-x) ≤ Nodes.densityMass (X n) a b u y - Nodes.densityMass (X n) a b u x ∧
          Nodes.densityMass (X n) a b u y - Nodes.densityMass (X n) a b u x ≤ C * n * (y-x)) := by
  obtain ⟨c, hc, hpos⟩ := eventually_exterior_density_positive X hab hI hd hΛ
  obtain ⟨C, hC, hreg⟩ := uniform_exterior_density_bounds hab hI hd
  refine ⟨c, hc, C, hC, ?_⟩
  filter_upwards [hΛ, hpos, eventually_gt_atTop (0 : ℕ)] with n hnΛ hnp hn
  obtain ⟨hb, hL⟩ := hreg n (X n) hn hnΛ
  have hb' (t) (ht : t ∈ Icc u v) :
      c ≤ Nodes.rowDensity (X n) a b t ∧ Nodes.rowDensity (X n) a b t ≤ C :=
    ⟨hnp _ (hJ ht), (le_abs_self _).trans (hb _ (hJ ht))⟩
  have hlip : LipschitzOnWith ⟨C, hC.le⟩ (Nodes.rowDensity (X n) a b) (Icc u v) := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro s hs t ht
    change |Nodes.rowDensity (X n) a b s - Nodes.rowDensity (X n) a b t| ≤ C * |s-t|
    exact hL s (hJ hs) t (hJ ht)
  have hi := ContinuousOn.intervalIntegrable_of_Icc (μ := volume) huv hlip.continuousOn
  exact ⟨hi, hb', fun s hs t ht => hL s (hJ hs) t (hJ ht),
    fun x y hux hxy hyv => Nodes.densityMass_sub_bounds (X n) hi hb' hux hxy hyv⟩

/-- On a fixed interior interval, one proportional increase in prefix size
multiplies the normalized mass of every subinterval by at most `5/4`. -/
theorem nested_densityMass_comparison (X : ∀ n, Nodes n) (nodes : ℕ → ℝ)
    (hprefix : ∀ n i, (X n).point i = nodes i.val) {a b d u v : ℝ}
    (hab : a < b) (hI : Icc a b ⊆ Icc (-1) 1) (hd : 0 < d) (huv : u ≤ v)
    (hJ : Icc u v ⊆ Icc (a+d) (b-d))
    (hΛ : ∀ᶠ n : ℕ in atTop, ∀ x ∈ Icc a b, (X n).lebesgue x ≤ n) :
    ∃ ε > (0 : ℝ), ε < 1 ∧ ∀ᶠ n : ℕ in atTop,
      let m := ⌊(1+ε) * n⌋₊
      ∀ x y, u ≤ x → x ≤ y → y ≤ v →
        Nodes.densityMass (X m) a b u y - Nodes.densityMass (X m) a b u x ≤
          5/4 * (Nodes.densityMass (X n) a b u y - Nodes.densityMass (X n) a b u x) := by
  obtain ⟨ε, hε, hε₁, hcomp⟩ := nested_density_comparison X nodes hprefix hab hI hd hΛ
  obtain ⟨_, _, _, _, hreg⟩ := eventually_densityMass_bounds X hab hI hd huv hJ hΛ
  let m (n : ℕ) := ⌊(1+ε) * n⌋₊
  have ht : Tendsto m atTop atTop := tendsto_atTop_mono (f := id)
    (fun n => Nat.le_floor (by dsimp only [id]; nlinarith [mul_nonneg hε.le (Nat.cast_nonneg (α := ℝ) n)])) tendsto_id
  refine ⟨ε, hε, hε₁, ?_⟩
  filter_upwards [hcomp, hreg, ht.eventually hreg] with n hn hi hj
  dsimp only at hn ⊢
  intro x y hux hxy hyv
  exact Nodes.densityMass_sub_le_of_le (X n) (X (m n)) hi.1 hj.1
    (fun t ht => by simpa only [← mul_assoc] using hn t (hJ ht)) hux hxy hyv

end Erdos1132
