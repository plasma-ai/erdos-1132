module

public import Anonymous1132.Additive.DensityPositive

/-!
# Comparing the local densities of two nested rows

The difference of the logarithmic potentials at heights `h` and `2*h` cancels
the row normalization. Each new node contributes at most `1` to the
unnormalized difference. The vendored potential expansion identifies this
difference with the local density up to a uniform error on an interior interval.
-/

@[expose] public section

open Anonymous1132 Filter Set
open scoped Topology

namespace Erdos1132

private theorem log_height_increment_le_one (t : ℝ) {h : ℝ} (hh : 0 < h) :
    Real.log ‖(t : ℂ) + ((2 * h : ℝ) : ℂ) * Complex.I‖ -
      Real.log ‖(t : ℂ) + (h : ℂ) * Complex.I‖ ≤ 1 := by
  have hsq (s : ℝ) : ‖(t : ℂ) + (s : ℂ) * Complex.I‖ ^ 2 = t ^ 2 + s ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply, pow_two]
  have hpos (s : ℝ) (hs : 0 < s) : 0 < ‖(t : ℂ) + (s : ℂ) * Complex.I‖ := by
    nlinarith [hsq s, norm_nonneg ((t : ℂ) + (s : ℂ) * Complex.I), sq_nonneg t, sq_pos_of_pos hs]
  have hnorm : ‖(t : ℂ) + ((2 * h : ℝ) : ℂ) * Complex.I‖ ≤
      2 * ‖(t : ℂ) + (h : ℂ) * Complex.I‖ := by
    nlinarith [hsq h, hsq (2 * h), hpos h hh, hpos (2 * h) (by positivity), sq_nonneg t]
  have hlog := Real.log_le_log (hpos (2 * h) (by positivity)) hnorm
  rw [Real.log_mul (by norm_num) (hpos h hh).ne'] at hlog
  linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]

private theorem nested_potential_increment (X : ∀ n, Nodes n) (nodes : ℕ → ℝ)
    (hprefix : ∀ n i, (X n).point i = nodes i.val) {n m : ℕ} (hn : 0 < n) (hnm : n ≤ m)
    (x : ℝ) {h : ℝ} (hh : 0 < h) :
    m * ((X m).complexLogPotential x h - (X m).complexLogPotential x (2 * h)) ≤
      n * ((X n).complexLogPotential x h - (X n).complexLogPotential x (2 * h)) +
        ((m : ℝ) - n) := by
  let f (i : ℕ) := Real.log ‖((x - nodes i : ℝ) : ℂ) + ((2 * h : ℝ) : ℂ) * Complex.I‖ -
    Real.log ‖((x - nodes i : ℝ) : ℂ) + (h : ℂ) * Complex.I‖
  have hsum (k : ℕ) (hk : 0 < k) :
      k * ((X k).complexLogPotential x h - (X k).complexLogPotential x (2 * h)) =
        ∑ i ∈ Finset.range k, f i := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp only [Nodes.complexLogPotential, f, hprefix, Finset.sum_sub_distrib]
    field_simp [show (k : ℝ) ≠ 0 by exact_mod_cast hk.ne']
    ring
  rw [hsum m (hn.trans_le hnm), hsum n hn]
  induction m, hnm using Nat.le_induction with
  | base => simp
  | succ k _ ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    linarith [show f k ≤ 1 from log_height_increment_le_one _ hh]

/-- For nested prefixes with an eventual linear Lebesgue bound on a fixed interval,
some fixed proportional increase of row size multiplies the node density by at most
`5/4` on the inset interval. -/
theorem nested_density_comparison (X : ∀ n, Nodes n) (nodes : ℕ → ℝ)
    (hprefix : ∀ n i, (X n).point i = nodes i.val) {a b d : ℝ} (hab : a < b)
    (hI : Icc a b ⊆ Icc (-1) 1) (hd : 0 < d)
    (hΛ : ∀ᶠ n : ℕ in atTop, ∀ y ∈ Icc a b, (X n).lebesgue y ≤ n) :
    ∃ ε > (0 : ℝ), ε < 1 ∧ ∀ᶠ n : ℕ in atTop,
      let m := ⌊(1 + ε) * n⌋₊
      ∀ x ∈ Icc (a + d) (b - d),
        m * (X m).exteriorDensity a b (X m).potentialNormalization x 0 ≤
          5 / 4 * n * (X n).exteriorDensity a b (X n).potentialNormalization x 0 := by
  obtain ⟨C, hC, hpot⟩ := uniform_complex_potential_expansion hab hI hd
  obtain ⟨c, hc, hpos⟩ := eventually_exterior_density_positive X hab hI hd hΛ
  let h := Real.sqrt (Real.pi * c / (256 * C))
  have hh : 0 < h := Real.sqrt_pos.mpr (by positivity)
  have hscale : 256 * C * h ^ 2 = Real.pi * c := by
    dsimp [h]
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  let T := Real.pi * h
  let τ := T * c / 16
  have hT : 0 < T := mul_pos Real.pi_pos hh
  have hτ : 0 < τ := by dsimp [τ]; positivity
  let drop (n : ℕ) (x : ℝ) := (X n).complexLogPotential x h - (X n).complexLogPotential x (2 * h)
  let ρ (n : ℕ) (x : ℝ) := (X n).exteriorDensity a b (X n).potentialNormalization x 0
  have happrox : ∀ᶠ n : ℕ in atTop, ∀ x ∈ Icc (a + d) (b - d),
      |drop n x - T * ρ n x| ≤ τ := by
    have herror := tendsto_potentialErrorSize.eventually (gt_mem_nhds (pow_pos hh 3))
    have hheight := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hh)
    filter_upwards [hΛ, Nat.eventually_pos, herror, hheight] with n hcap hn he hnH x hx
    have h1 := hpot n (X n) hn hcap x hx h hnH.le
    have h2 := hpot n (X n) hn hcap x hx (2 * h) (by linarith)
    have he' := mul_le_mul_of_nonneg_left he.le hC.le
    have hs := congrArg (fun t : ℝ => t * h) hscale
    dsimp [drop, T, τ, ρ]
    apply abs_le.mpr
    constructor <;> nlinarith only [hs, he', (abs_le.mp h1).1, (abs_le.mp h1).2,
      (abs_le.mp h2).1, (abs_le.mp h2).2, mul_nonneg hC.le (pow_nonneg hh.le 3)]
  let ε := min (1 / 2 : ℝ) τ
  have hε : 0 < ε := lt_min (by norm_num) hτ
  have hε1 : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let next (n : ℕ) := ⌊(1 + ε) * n⌋₊
  have hnnext (n : ℕ) : n ≤ next n := Nat.le_floor (by nlinarith [mul_nonneg hε.le (Nat.cast_nonneg (α := ℝ) n)])
  have hnext : Tendsto next atTop atTop := tendsto_atTop_mono hnnext tendsto_id
  refine ⟨ε, hε, hε1, ?_⟩
  filter_upwards [hpos, happrox, hnext.eventually happrox, Nat.eventually_pos] with n hρ hn hm hn0
  change ∀ x ∈ Icc (a + d) (b - d), (next n : ℝ) * ρ (next n) x ≤ 5 / 4 * n * ρ n x
  intro x hx
  have hnR : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hfloor : (next n : ℝ) ≤ (1 + ε) * n := Nat.floor_le (by positivity)
  have hsize : (next n : ℝ) ≤ 2 * n := by nlinarith [mul_le_mul_of_nonneg_right hε1.le hnR]
  have hnew : (next n : ℝ) - n ≤ τ * n := by
    linarith [mul_le_mul_of_nonneg_right (min_le_right (1 / 2 : ℝ) τ) hnR]
  have hinc := nested_potential_increment X nodes hprefix hn0 (hnnext n) x hh
  change (next n : ℝ) * drop (next n) x ≤ n * drop n x + _ at hinc
  have hm' := mul_le_mul_of_nonneg_left (abs_le.mp (hm x hx)).1 (Nat.cast_nonneg (next n) : (0 : ℝ) ≤ _)
  have hn' := mul_le_mul_of_nonneg_left (abs_le.mp (hn x hx)).2 hnR
  have hsize' := mul_le_mul_of_nonneg_right hsize hτ.le
  have hlower := mul_le_mul_of_nonneg_left (hρ x hx) (mul_nonneg hT.le hnR)
  change T * n * c ≤ T * n * ρ n x at hlower
  apply (mul_le_mul_iff_right₀ hT).mp
  dsimp [τ] at hnew hsize' hm' hn'
  nlinarith only [hnew, hinc, hm', hn', hsize', hlower]

end Erdos1132
