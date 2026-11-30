module

public import Erdos1132.GapRigidity
public import Erdos1132.NormalFamily
public import Erdos1132.SineUniqueness
public import Anonymous1132.Additive.LocalRiesz
public import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Equality in the local Riesz derivative bound

For an entire function of the prescribed exponential growth, equality at the
origin forces equality in the Riesz sum at each real zero of cosine.
-/

@[expose] public section

open Anonymous1132 Complex Filter Metric Set
open scoped Topology

namespace Erdos1132

/-- At every zero of cosine, a function attaining the positive derivative
bound at zero has the same value as sine. -/
theorem eq_sin_at_cos_zero_of_deriv_one {F : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F univ)
    (hgrowth : ∀ z, ‖F z‖ ≤ Real.exp |z.im|) (hderiv : deriv F 0 = 1)
    {z : ℂ} (hz : cos z = 0) : F z = sin z := by
  classical
  have hradius : Tendsto (fun m : ℕ => (m : ℝ) * Real.pi) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const Real.pi_pos
  have hpol : ∀ᶠ m : ℕ in atTop, z ∈ cosinePoles m :=
    (hradius.eventually_gt_atTop ‖z‖).mono fun _ hm => cos_zero_mem_cosinePoles hz hm
  have hreal {m : ℕ} {u : ℂ} (hu : u ∈ cosinePoles m) : ‖F u‖ ≤ 1 := by
    simpa [cosinePoles_real hu] using hgrowth u
  -- Each nonnegative summand deficit is at most the total deficit, which tends to zero.
  have hsat : rieszWeight z - (sin z * F z / z ^ 2).re ≤ 0 := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds (hradius.const_div_atTop 16)
    filter_upwards [hpol, eventually_ge_atTop 1] with m hm hm1
    have hterm := Finset.single_le_sum (f := fun u => rieszWeight u - (sin u * F u / u ^ 2).re)
      (fun u hu => sub_nonneg.mpr ((re_le_norm _).trans (rieszSummand_norm_le hu (hreal hu)))) hm
    rw [Finset.sum_sub_distrib, ← Complex.re_sum] at hterm
    change _ ≤ _ - (rieszSum m F).re at hterm
    have herr := (re_le_norm _).trans (local_riesz_error hm1 hF (fun u _ => hgrowth u))
    rw [hderiv, sub_re, one_re] at herr
    have hmass := (abs_le.mp (rieszWeight_sum_error hm1)).1
    simp only [div_eq_mul_inv] at hterm hmass herr ⊢
    linarith
  obtain ⟨m, hm⟩ := hpol.exists
  have hweight : 0 < rieszWeight z := by
    have hne : z ≠ 0 := fun he => zero_not_mem_cosinePoles m (he ▸ hm)
    exact one_div_pos.mpr (sq_pos_of_pos (norm_pos_iff.mpr hne))
  rw [div_eq_mul_one_div, ← rieszWeight_coe hm, Complex.mul_re] at hsat
  simp only [ofReal_re, ofReal_im, mul_zero, sub_zero] at hsat
  have hnorm : ‖sin z * F z‖ ≤ 1 := by simpa [norm_mul, cosinePoles_sin_norm hm] using hreal hm
  have hre : (sin z * F z).re = 1 := le_antisymm ((re_le_norm _).trans hnorm) (by nlinarith)
  have him : (sin z * F z).im = 0 := Complex.abs_re_eq_norm.mp (by
    rw [hre, abs_one]
    exact le_antisymm (hre ▸ re_le_norm _) hnorm)
  have heq : sin z * F z = 1 := Complex.ext hre him
  calc
    F z = (sin z ^ 2) * F z := by rw [cosinePoles_sin_sq hm, one_mul]
    _ = sin z := by rw [pow_two, mul_assoc, heq, mul_one]

/-- The unique normalized entire function attaining the sharp derivative bound is sine. -/
theorem eq_sin_of_deriv_one {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hgrowth : ∀ z, ‖F z‖ ≤ Real.exp |z.im|) (hzero : F 0 = 0) (hderiv : deriv F 0 = 1) :
    F = sin :=
  eq_sin_of_eq_on_cos_zeros hF hgrowth
    (fun _ => eq_sin_at_cos_zero_of_deriv_one (fun z _ => hF.analyticAt z) hgrowth hderiv) hzero

/-- Every locally uniform limit of asymptotically extremal normalized rows is sine. -/
theorem limit_eq_sin_of_normalized_rows {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (hF : ∀ n, Differentiable ℂ (F n)) (hlim : TendstoLocallyUniformly F f atTop)
    (hgrowth : ∀ R : ℝ, ∀ᶠ n in atTop, ∀ z ∈ closedBall (0 : ℂ) R, ‖F n z‖ ≤ Real.exp |z.im|)
    (hzero : Tendsto (fun n => F n 0) atTop (𝓝 0))
    (hderiv : Tendsto (fun n => deriv (F n) 0) atTop (𝓝 1)) : f = sin := by
  have h := tendstoLocallyUniformlyOn_univ.mpr hlim
  have hd : ∀ᶠ n in atTop, DifferentiableOn ℂ (F n) univ := .of_forall fun n => (hF n).differentiableOn
  apply eq_sin_of_deriv_one (differentiableOn_univ.mp (h.differentiableOn hd isOpen_univ))
  · intro z
    apply le_of_tendsto (h.tendsto_at (mem_univ z)).norm
    filter_upwards [hgrowth ‖z‖] with n hn
    exact hn z (by simp [Metric.mem_closedBall, dist_eq_norm])
  · exact tendsto_nhds_unique (h.tendsto_at (mem_univ 0)) hzero
  · exact tendsto_nhds_unique ((h.deriv hd isOpen_univ).tendsto_at (mem_univ 0)) hderiv

/-- If every subsequence has a further subsequence converging uniformly on
compact sets to the same function, the full sequence converges there. -/
private theorem locallyUniformLimit_of_subsequences {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (h : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ,
      TendstoLocallyUniformly (fun n => F (φ (ψ n))) f atTop) :
    TendstoLocallyUniformly F f atTop := by
  apply tendstoLocallyUniformly_iff_forall_isCompact.mpr
  intro K hK
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  by_contra hbad
  obtain ⟨φ, hφ, hfail⟩ := extraction_of_frequently_atTop (not_eventually.mp hbad)
  obtain ⟨ψ, hψ⟩ := h φ hφ
  have hunif := tendstoLocallyUniformly_iff_forall_isCompact.mp hψ K hK
  obtain ⟨n, hn⟩ := (Metric.tendstoUniformlyOn_iff.mp hunif ε hε).exists
  exact hfail (ψ n) hn

/-- A sequence of normalized rows converges locally uniformly to sine when its
value and derivative at the origin tend to zero and one, respectively. -/
theorem tendstoLocallyUniformly_sin_of_normalized_rows {F : ℕ → ℂ → ℂ}
    (hF : ∀ n, Differentiable ℂ (F n))
    (hgrowth : ∀ R : ℝ, ∀ᶠ n in atTop, ∀ z ∈ closedBall (0 : ℂ) R, ‖F n z‖ ≤ Real.exp |z.im|)
    (hzero : Tendsto (fun n => F n 0) atTop (𝓝 0))
    (hderiv : Tendsto (fun n => deriv (F n) 0) atTop (𝓝 1)) :
    TendstoLocallyUniformly F sin atTop := by
  apply locallyUniformLimit_of_subsequences
  intro φ hφ
  have hbound (R : ℝ) : ∃ C : ℝ, ∀ᶠ n in atTop, ∀ z ∈ closedBall (0 : ℂ) R, ‖F (φ n) z‖ ≤ C := by
    refine ⟨Real.exp R, ?_⟩
    filter_upwards [hφ.tendsto_atTop.eventually (hgrowth R)] with n hn z hz
    exact (hn z hz).trans (Real.exp_le_exp.mpr ((abs_im_le_norm z).trans (by simpa using hz)))
  obtain ⟨ψ, f, hψ, hlim⟩ := exists_locallyUniformly_convergent_subseq (fun n => F (φ n)) (fun n => hF (φ n)) hbound
  have hsub := (hφ.comp hψ).tendsto_atTop
  have heq := limit_eq_sin_of_normalized_rows (fun n => hF (φ (ψ n))) hlim
    (fun R => hsub.eventually (hgrowth R)) (hzero.comp hsub) (hderiv.comp hsub)
  exact ⟨ψ, heq ▸ hlim⟩

/-- Restrict a locally uniform complex limit to the real interpolation interval. -/
private theorem tendstoUniformlyOn_real_interval {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (h : TendstoLocallyUniformly F f atTop) (T : ℝ) :
    TendstoUniformlyOn (fun n (t : ℝ) => (F n t).re) (fun t : ℝ => (f t).re) atTop (Icc 0 T) := by
  have hcompact := (isCompact_Icc (a := 0) (b := T)).image Complex.continuous_ofReal
  have hcomplex := tendstoLocallyUniformly_iff_forall_isCompact.mp h _ hcompact
  exact Complex.uniformContinuous_re.comp_tendstoUniformlyOn <|
    (hcomplex.comp Complex.ofReal).mono (subset_preimage_image _ _)

/-- Locally uniform convergence to sine excludes every short equal-value gap. -/
theorem eventually_re_lt_of_complex_sine_limit {F : ℕ → ℂ → ℂ}
    (hF : ∀ n, Differentiable ℂ (F n)) (h : TendstoLocallyUniformly F sin atTop)
    {T : ℝ} (hT : 0 < T) (hTπ : T < Real.pi) :
    ∀ᶠ n in atTop, ∀ t ∈ Ioc 0 T, (F n 0).re < (F n t).re := by
  have h' := (tendstoLocallyUniformlyOn_univ.mpr h).deriv
    (.of_forall fun n => (hF n).differentiableOn) isOpen_univ
  have hs := tendstoUniformlyOn_real_interval h T
  have hc := tendstoUniformlyOn_real_interval (tendstoLocallyUniformlyOn_univ.mp h') T
  have hdr (n : ℕ) (t : ℝ) : deriv (fun u : ℝ => (F n u).re) t = (deriv (F n) t).re :=
    ((hF n t).hasDerivAt.real_of_complex).deriv
  simp only [sin_ofReal_re] at hs
  simp only [Function.comp_apply, Complex.deriv_sin, cos_ofReal_re, ← hdr] at hc
  simpa only [ofReal_zero] using
    eventually_lt_of_sine_limit (fun n (t : ℝ) => (F n t).re) hT hTπ hT hs hc

/-- No normalized row in a sufficiently late tail can take the same value
at zero and at a positive endpoint below a fixed threshold less than `π`. -/
theorem eventually_re_lt_of_normalized_rows {F : ℕ → ℂ → ℂ}
    (hF : ∀ n, Differentiable ℂ (F n))
    (hgrowth : ∀ R : ℝ, ∀ᶠ n in atTop, ∀ z ∈ closedBall (0 : ℂ) R, ‖F n z‖ ≤ Real.exp |z.im|)
    (hzero : Tendsto (fun n => F n 0) atTop (𝓝 0))
    (hderiv : Tendsto (fun n => deriv (F n) 0) atTop (𝓝 1))
    {T : ℝ} (hT : 0 < T) (hTπ : T < Real.pi) :
    ∀ᶠ n in atTop, ∀ t ∈ Ioc 0 T, (F n 0).re < (F n t).re :=
  eventually_re_lt_of_complex_sine_limit hF
    (tendstoLocallyUniformly_sin_of_normalized_rows hF hgrowth hzero hderiv) hT hTπ

end Erdos1132
