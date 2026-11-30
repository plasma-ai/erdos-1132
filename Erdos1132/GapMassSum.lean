module

public import Erdos1132.DensityMass
public import Erdos1132.IntervalCutoff
public import Erdos1132.NestedGapCounting
public import Erdos1132.PrefixNodes
public import Anonymous1132.Additive.BernsteinError
public import Anonymous1132.Additive.QuadratureRate
public import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Total normalized mass of consecutive gaps

Between two retained endpoints the sum telescopes. The number of gaps is
one less than the node count, which has the same asymptotic after division by `n`.
-/

@[expose] public section

open Anonymous1132 Filter Finset MeasureTheory Real Set
open scoped Topology

namespace Erdos1132

/-- Approximate the interval from within by a Lipschitz cutoff. Quadrature
counts the cutoff at the nodes, and its two edge strips have small mass. -/
theorem densityMass_le_pointsIn (X : ∀ n, Nodes n) {a b u v C : ℝ}
    (hI : Icc a b ⊆ Icc (-1) 1) (hau : a < u) (huv : u < v) (hvb : v < b)
    (hcap : ∀ᶠ n : ℕ in atTop, ∀ x ∈ Icc a b,
      (X n).lebesgue x ≤ logarithmicLevel (2 / π) C n) :
    ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop,
      Nodes.densityMass (X n) a b u v - Nodes.densityMass (X n) a b u u ≤
        (Nodes.pointsIn (X n) u v).card + η * n := by
  classical
  let d := min (u - a) (b - v)
  have hd : 0 < d := lt_min (sub_pos.mpr hau) (sub_pos.mpr hvb)
  have hab := hau.trans (huv.trans hvb)
  have hJ : Icc u v ⊆ Icc (a + d) (b - d) := by
    apply Set.Icc_subset_Icc <;> dsimp [d]
    · linarith [min_le_left (u - a) (b - v)]
    · linarith [min_le_right (u - a) (b - v)]
  have hlinear : ∀ᶠ n : ℕ in atTop, ∀ x ∈ Icc a b, (X n).lebesgue x ≤ n := by
    filter_upwards [hcap, eventually_logarithmicLevel_bounds (by positivity : 0 < 2 / π) C]
      with n hn hlevel x hx
    exact (hn x hx).trans hlevel.2.2
  obtain ⟨c, hc, B, hB, hreg⟩ := eventually_densityMass_bounds X hab hI hd huv.le hJ hlinear
  intro η hη
  let h := min ((v - u) / 2) (η / (4 * B))
  have hh : 0 < h := lt_min (half_pos (sub_pos.mpr huv)) (div_pos hη (by positivity))
  have hmid : u + h ≤ v - h := by dsimp [h]; linarith [min_le_left ((v-u)/2) (η/(4*B))]
  have hedge : 2 * h * B ≤ η / 2 := by
    have hb := (le_div_iff₀ (show 0 < 4 * B by positivity)).mp (min_le_right ((v-u)/2) (η/(4*B)))
    dsimp [h]
    linarith
  obtain ⟨Q, _, hquad⟩ := uniform_local_quadrature_rate hab hI hd huv.le hJ
    (zero_le_one' ℝ) (show 0 ≤ 1 / h by positivity)
  have hsmall : ∀ᶠ n : ℕ in atTop, Q / quarterRoot n < η / 2 := by
    have hlim := tendsto_inv_quarterRoot_nat.const_mul Q
    simpa only [mul_zero, div_eq_mul_inv, one_mul] using
      hlim.eventually (gt_mem_nhds (show Q * 0 < η / 2 by simpa using half_pos hη))
  filter_upwards [hlinear, hreg, hsmall, eventually_gt_atTop (0 : ℕ)] with n hlin hreg hsmall hn
  let f := intervalCutoff u v h
  have hbound (x : ℝ) : |f x| ≤ 1 := by
    obtain ⟨h₀, h₁⟩ := intervalCutoff_mem_Icc (u := u) (v := v) hh x
    rwa [abs_of_nonneg h₀]
  have hq := hquad n (X n) hn hlin f (continuous_intervalCutoff u v h).measurable hbound
    (intervalCutoff_lipschitz hh) (fun _ hx => intervalCutoff_zero_off hx)
  have hcut := integral_le_intervalCutoff_add hh hmid hreg.1
    (fun x hx => by
      obtain ⟨hx₀, hx₁⟩ := hreg.2.1 x hx
      rwa [abs_of_nonneg (hc.le.trans hx₀)])
  have hsum : ∑ i, f ((X n).point i) ≤ ((Nodes.pointsIn (X n) u v).card : ℝ) := by
    rw [Nodes.card_pointsIn]
    calc
      _ ≤ ∑ i : Fin n, if (X n).point i ∈ Icc u v then (1 : ℝ) else 0 := by
        apply sum_le_sum
        intro i _
        split_ifs with hi
        · exact (intervalCutoff_mem_Icc hh _).2
        · exact le_of_eq (intervalCutoff_zero_off hi)
      _ = _ := by simp
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hcut' : (∫ x in u..v, Nodes.rowDensity (X n) a b x) ≤
      (Nodes.pointsIn (X n) u v).card / (n : ℝ) + η := by
    have he := (abs_le.mp hq).1
    change -(Q / quarterRoot n) ≤ _ - ∫ x, Nodes.rowDensity (X n) a b x * f x at he
    change _ ≤ (∫ x, Nodes.rowDensity (X n) a b x * f x) + 2 * h * B at hcut
    linarith [div_le_div_of_nonneg_right hsum hn'.le]
  simp only [Nodes.densityMass, intervalIntegral.integral_same, mul_zero, sub_zero]
  have h := mul_le_mul_of_nonneg_right hcut' hn'.le
  rwa [add_mul, div_mul_cancel₀ _ hn'.ne', mul_comm _ (n : ℝ)] at h

theorem sum_rowGap_eq {s : Finset ℝ} {u v : ℝ} (F : ℝ → ℝ) (hu : u ∈ s) (hv : v ∈ s)
    (hI : ∀ x ∈ s, x ∈ Icc u v) :
    ∑ j ∈ range (s.card - 1), rowGap s F j = F v - F u := by
  obtain ⟨hfirst, hlast⟩ := rowVertex_endpoints hu hv hI
  simpa only [Nat.Ico_zero_eq_range, rowGap, hfirst, hlast] using
    (sum_Ico_sub (fun j => F (rowVertex s j)) (Nat.zero_le (s.card - 1)))

/-- A quadrature lower bound on the node count gives an upper bound on
total mass in terms of the number of gaps. -/
theorem gap_mass_sum_le (s : ℕ → Finset ℝ) (F : ℕ → ℝ → ℝ) {u v : ℝ}
    (hends : ∀ᶠ n in atTop, u ∈ s n ∧ v ∈ s n)
    (hinside : ∀ᶠ n in atTop, ∀ x ∈ s n, x ∈ Icc u v)
    (hcount : ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop,
      F n v - F n u ≤ (s n).card + η * n) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      ∑ j ∈ range ((s n).card - 1), rowGap (s n) (F n) j ≤
        ((range ((s n).card - 1)).card : ℝ) + δ * n := by
  intro δ hδ
  have hlarge := (tendsto_natCast_atTop_atTop.const_mul_atTop' (half_pos hδ)).eventually_ge_atTop 1
  filter_upwards [hends, hinside, hcount (δ / 2) (half_pos hδ), hlarge] with n hends hin hquad hn
  rw [sum_rowGap_eq _ hends.1 hends.2 hin, card_range,
    Nat.cast_sub (Finset.card_pos.mpr ⟨u, hends.1⟩ : 0 < (s n).card), Nat.cast_one]
  linarith

end Erdos1132
