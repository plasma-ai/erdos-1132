module

public import Anonymous1132.Additive.LargeJumps
public import Anonymous1132.Additive.IntervalWeight

/-!
# Near-maximal derivative jumps

Under a critical logarithmic upper bound on an interval, the vendored energy
estimate bounds the weighted sum of the jump deficits. Inside a smaller interval
the test weight is bounded below, so only a vanishing fraction of nodes can have
a deficit larger than the square root of the upper bound.

The weighted estimate `eventually_weighted_jump_deficit` is in
`Anonymous1132.Additive.LargeJumps`.
-/

@[expose] public noncomputable section

open Anonymous1132 Filter Finset MeasureTheory Real Set
open scoped Topology

namespace Erdos1132

namespace Nodes

/-- Each one-sided derivative is bounded by the norm of the derivative
functional on interpolants with nodal data in the unit ball. -/
theorem lebesgue_one_sided_deriv_bounds {n : ℕ} (X : Nodes n) (j : Fin n) {D : ℝ}
    (hD : ∀ v : Fin n → ℝ, (∀ i, |v i| ≤ 1) →
      |(X.interpolant v).derivative.eval (X.point j)| ≤ D) :
    |derivWithin X.lebesgue (Ioi (X.point j)) (X.point j)| ≤ D ∧
      |derivWithin X.lebesgue (Iio (X.point j)) (X.point j)| ≤ D := by
  let d (i : Fin n) := (X.cardinal i).derivative.eval (X.point j)
  have h := hD (fun i => unitSign (d i)) (fun i => (abs_unitSign _).le)
  rw [X.interpolant_derivative_eval] at h
  change |∑ i, unitSign (d i) * d i| ≤ D at h
  simp only [unitSign_mul, abs_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg (d i))] at h
  rw [(X.lebesgue_hasDerivWithinAt_right j).derivWithin (uniqueDiffWithinAt_Ioi _),
    (X.lebesgue_hasDerivWithinAt_left j).derivWithin (uniqueDiffWithinAt_Iio _)]
  constructor <;> refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ h) <;>
    apply Finset.sum_le_sum <;> intro i _ <;> by_cases hi : i = j <;> simp [d, hi]

end Nodes

/-- Interior nodes whose normalized jumps fall below the square-root tolerance. -/
def deficientJumpNodes {n : ℕ} (X : Nodes n) (a b l r c : ℝ) : Finset (Fin n) := by
  classical
  let U := logarithmicLevel (2 / π) c n + 1
  exact univ.filter fun i => X.point i ∈ Icc l r ∧ X.normalizedJump a b i < U - √U

private theorem deficient_card_bound {n : ℕ} (bad : Finset (Fin n))
    {w t : Fin n → ℝ} {β U C : ℝ} (hβ : 0 < β) (hU : 0 < U)
    (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, 0 < w i → t i ≤ U)
    (hlow : ∀ i ∈ bad, β / n ≤ w i ∧ t i < U - √U)
    (hdef : ∑ i, w i * (U - t i) ≤ C) :
    (bad.card : ℝ) / n ≤ (C / β) / √U := by
  have hsum : ∑ _i ∈ bad, (β / n) * √U ≤ ∑ i, w i * (U - t i) := by
    calc
      _ ≤ ∑ i ∈ bad, w i * (U - t i) := by
        apply sum_le_sum
        intro i hi
        obtain ⟨hiw, hit⟩ := hlow i hi
        exact mul_le_mul hiw (by linarith) (sqrt_nonneg _) (hw i)
      _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
        intro i _ _
        by_cases hi : 0 < w i
        · exact mul_nonneg (hw i) (sub_nonneg.mpr (hu i hi))
        · simp [le_antisymm (le_of_not_gt hi) (hw i)]
  have hbound := hsum.trans hdef
  simp only [sum_const, nsmul_eq_mul] at hbound
  apply (le_div_iff₀ (sqrt_pos.mpr hU)).mpr
  apply (le_div_iff₀ hβ).mpr
  convert hbound using 1
  ring

/-- Under the critical cap, the proportion of deficient nodes tends to zero on
every interior closed interval. -/
theorem tendsto_deficientJumpNodes_card_div (X : ∀ n, Nodes n) {a b l r c : ℝ}
    (hI : Icc a b ⊆ Icc (-1) 1) (hal : a < l) (hlr : l < r) (hrb : r < b)
    (hcap : ∀ᶠ n : ℕ in atTop, ∀ x ∈ Icc a b,
      (X n).lebesgue x ≤ logarithmicLevel (2 / π) c n) :
    Tendsto (fun n => ((deficientJumpNodes (X n) a b l r c).card : ℝ) / n) atTop (𝓝 0) := by
  classical
  let d := min (l - a) (b - r) / 4
  have hd : 0 < d := div_pos (lt_min (sub_pos.mpr hal) (sub_pos.mpr hrb)) (by norm_num)
  have hdl : 4 * d ≤ l - a := by dsimp [d]; linarith [min_le_left (l-a) (b-r)]
  have hdr : 4 * d ≤ b - r := by dsimp [d]; linarith [min_le_right (l-a) (b-r)]
  let f := intervalWeight (l - d) (r + d)
  have hab := hal.trans (hlr.trans hrb)
  have hwide : l - d < r + d := by linarith
  have hsub : Icc (l - d) (r + d) ⊆ Icc (a + 2*d) (b - 2*d) := by
    rintro x ⟨hx, hx'⟩
    exact ⟨by linarith, by linarith⟩
  have hinner (x : ℝ) (hx : x ∈ Icc l r) : x ∈ Icc (a + 2*d) (b - 2*d) :=
    hsub ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hfmin (x : ℝ) (hx : x ∈ Icc l r) : d ≤ f x :=
    (le_min (by linarith [hx.1]) (by linarith [hx.2])).trans (le_max_right _ _)
  have hfl (x y : ℝ) : |f x - f y| ≤ 1 * |x - y| := by
    simpa using intervalWeight_lipschitz (l-d) (r+d) x y
  obtain ⟨C, hC, hdef⟩ := eventually_weighted_jump_deficit X hab hI hd hwide.le hsub
    (sub_nonneg.mpr hwide.le) (by norm_num : (0:ℝ) ≤ 1) (integrable_intervalWeight _ _)
    (continuous_intervalWeight _ _).measurable (intervalWeight_nonneg _ _)
    (intervalWeight_bound hwide.le) hfl (fun _ hx => intervalWeight_zero_off hx)
    hcap
  have hc₀ : 0 < 2 / π := by positivity
  have hΛ : ∀ᶠ n : ℕ in atTop, ∀ x ∈ Icc a b, (X n).lebesgue x ≤ n := by
    filter_upwards [hcap, eventually_logarithmicLevel_bounds hc₀ c] with n hn hlevel x hx
    exact (hn x hx).trans hlevel.2.2
  obtain ⟨D, hD, hDens⟩ := uniform_exterior_density_bounds hab hI (by linarith : 0 < 2*d)
  obtain ⟨p, hp, hpos⟩ := eventually_exterior_density_positive X hab hI (by linarith : 0 < 2*d) hΛ
  let β := d^2 / D
  have hβ : 0 < β := by dsimp [β]; positivity
  let U (n : ℕ) := logarithmicLevel (2 / π) c n + 1
  have hU : Tendsto U atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 (tendsto_atTop_add_const_right atTop c
      ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hc₀))
  apply squeeze_zero' (.of_forall fun n => by positivity) _ ((Real.tendsto_sqrt_atTop.comp hU).const_div_atTop (C / β))
  filter_upwards [hdef, hpos, hΛ, eventually_logarithmicLevel_bounds hc₀ c] with n htot hnpos hnΛ hlevel
  obtain ⟨hw, hu, hsum⟩ := htot
  have hn : 0 < (n : ℝ) := by exact_mod_cast hlevel.1
  have hUpos : 0 < U n := by dsimp [U]; linarith [hlevel.2.1]
  apply deficient_card_bound _ hβ hUpos hw hu _ hsum
  intro i hi
  obtain ⟨hiJ, hit⟩ := (mem_filter.mp hi).2
  let ρ := (X n).exteriorDensity a b (X n).potentialNormalization ((X n).point i) 0
  have hρ : 0 < ρ := hp.trans_le (hnpos _ (hinner _ hiJ))
  have hρD : ρ ≤ D := (le_abs_self ρ).trans ((hDens n (X n) hlevel.1 hnΛ).1 _ (hinner _ hiJ))
  refine ⟨?_, hit⟩
  change (d^2 / D) / n ≤ (f ((X n).point i))^2 / ((n : ℝ) * ρ)
  rw [div_div, mul_comm (n : ℝ) ρ]
  exact div_le_div₀ (sq_nonneg _) (by nlinarith [hfmin _ hiJ, sq_nonneg (f ((X n).point i)-d)])
    (mul_pos hρ hn) (mul_le_mul_of_nonneg_right hρD hn.le)

/-- At each remaining interior node, the right derivative and the negative
left derivative are both within twice the square-root tolerance of the upper
bound, after division by the local frequency factor. -/
theorem eventually_node_slopes_near_maximal (X : ∀ n, Nodes n) {a b l r c : ℝ}
    (hI : Icc a b ⊆ Icc (-1) 1) (hal : a < l) (hlr : l < r) (hrb : r < b)
    (hcap : ∀ᶠ n : ℕ in atTop, ∀ x ∈ Icc a b,
      (X n).lebesgue x ≤ logarithmicLevel (2 / π) c n) :
    ∀ᶠ n : ℕ in atTop, ∀ i : Fin n, (X n).point i ∈ Icc l r →
      i ∉ deficientJumpNodes (X n) a b l r c →
      let x := (X n).point i
      let U := logarithmicLevel (2 / π) c n + 1
      let ω := π * n * (X n).exteriorDensity a b (X n).potentialNormalization x 0
      derivWithin (X n).lebesgue (Ioi x) x / ω ∈ Icc (U - 2 * √U) U ∧
      -derivWithin (X n).lebesgue (Iio x) x / ω ∈ Icc (U - 2 * √U) U := by
  classical
  let d := min (l - a) (b - r) / 2
  have hd : 0 < d := half_pos (lt_min (sub_pos.mpr hal) (sub_pos.mpr hrb))
  have hsub : Icc l r ⊆ Icc (a + 2*d) (b - 2*d) := by
    rintro x ⟨hx, hx'⟩
    dsimp [d]
    constructor <;> linarith [min_le_left (l-a) (b-r), min_le_right (l-a) (b-r)]
  have hab := hal.trans (hlr.trans hrb)
  have hc₀ : 0 < 2 / π := by positivity
  have hΛ : ∀ᶠ n : ℕ in atTop, ∀ x ∈ Icc a b, (X n).lebesgue x ≤ n := by
    filter_upwards [hcap, eventually_logarithmicLevel_bounds hc₀ c] with n hn hlevel x hx
    exact (hn x hx).trans hlevel.2.2
  obtain ⟨p, hp, hpos⟩ := eventually_exterior_density_positive X hab hI (by linarith : 0 < 2*d) hΛ
  filter_upwards [hpos, eventually_gt_atTop (0:ℕ),
    eventually_sharp_interpolant_derivative X hab hI hd hc₀ hcap zero_lt_one]
    with n hnpos hn hsharp i hiJ hig
  let x := (X n).point i
  let U := logarithmicLevel (2 / π) c n + 1
  let ω := π * n * (X n).exteriorDensity a b (X n).potentialNormalization x 0
  let R := derivWithin (X n).lebesgue (Ioi x) x
  let L := -derivWithin (X n).lebesgue (Iio x) x
  have hρ := hp.trans_le (hnpos x (hsub hiJ))
  have hω : 0 < ω := by dsimp [ω]; positivity
  have hgood : U - √U ≤ (X n).normalizedJump a b i := by
    by_contra! h
    exact hig (mem_filter.mpr ⟨mem_univ _, hiJ, h⟩)
  obtain ⟨hright, hleft⟩ := Nodes.lebesgue_one_sided_deriv_bounds (X n) i (hsharp x (hsub hiJ))
  have hR : R / ω ≤ U := (div_le_iff₀ hω).mpr ((le_abs_self R).trans (by simpa [mul_comm] using hright))
  have hL : L / ω ≤ U := (div_le_iff₀ hω).mpr (by
    have h := (abs_le.mp hleft).1
    change -derivWithin (X n).lebesgue (Iio x) x ≤ U * ω
    linarith [show ω * U = U * ω by ring])
  have hsum : (R / ω + L / ω) / 2 = (X n).normalizedJump a b i := by
    dsimp [R, L, ω, x, Nodes.normalizedJump, Nodes.derivativeJump]
    ring
  change R / ω ∈ Icc (U - 2 * √U) U ∧ L / ω ∈ Icc (U - 2 * √U) U
  rw [← hsum] at hgood
  exact ⟨⟨by linarith, hR⟩, ⟨by linarith, hL⟩⟩

end Erdos1132
