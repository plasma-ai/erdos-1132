module

public import Erdos1132.DensityMass
public import Erdos1132.LocalNodeCount
public import Erdos1132.NestedGapObstruction
public import Erdos1132.GapStatistics

/-!
# No interior interval admits an eventual critical upper bound

Choose two old nodes inside the putative interval. Every later row partitions
the interval between them. Near-unit gap masses allow only sublinear growth
in its node count, contradicting its positive local density.
-/

@[expose] public section

open Anonymous1132 Filter Real Set

namespace Erdos1132

/-- The prefixes of a sequence cannot obey an eventual upper bound of
`(2/π) log n + C` throughout any nondegenerate interval in `[-1,1]`. -/
theorem not_eventually_bounded_prefix (nodes : ℕ → ℝ) (X : (n : ℕ) → Nodes n)
    (hprefix : ∀ n (i : Fin n), (X n).point i = nodes i.val)
    {a b C : ℝ} (hab : a < b) (hI : Icc a b ⊆ Icc (-1) 1) :
    ¬ ∀ᶠ n : ℕ in atTop, ∀ x ∈ Icc a b,
      (X n).lebesgue x ≤ logarithmicLevel (2 / π) C n := by
  intro hcap
  have hlinear : ∀ᶠ n : ℕ in atTop, ∀ x ∈ Icc a b, (X n).lebesgue x ≤ n := by
    filter_upwards [hcap, eventually_logarithmicLevel_bounds (by positivity : 0 < 2 / π) C]
      with n hn hlevel x hx
    exact (hn x hx).trans hlevel.2.2
  let d := (b - a) / 4
  have hd : 0 < d := by dsimp [d]; positivity
  have hinter : a + d < b - d := by dsimp [d]; linarith
  obtain ⟨k, hk, hcount⟩ := eventually_positive_node_count X hI
    (show a < a + d by linarith) hinter (show b - d < b by linarith) hcap
  obtain ⟨u, v, hu, huv, hv, hends⟩ := exists_retained_interval nodes X hprefix hk hcount
  have hau : a < u := by linarith
  have hvb : v < b := by linarith
  have hJ : Icc u v ⊆ Icc (a+d) (b-d) := Icc_subset_Icc hu hv
  let s (n : ℕ) := Nodes.pointsIn (X n) u v
  let F (n : ℕ) := Nodes.densityMass (X n) a b u
  obtain ⟨κ, hκ, hdensity⟩ := eventually_positive_node_count X hI hau huv hvb hcap
  obtain ⟨ε, hε, _, hcompare⟩ :=
    nested_densityMass_comparison X nodes hprefix hab hI hd huv.le hJ hlinear
  obtain ⟨c, hc, B, hB, hreg⟩ := eventually_densityMass_bounds X hab hI hd huv.le hJ hlinear
  obtain ⟨hbad, hlong, hlength⟩ :=
    critical_gap_statistics X hI hau huv hvb hcap hends
  apply not_nested_gap_statistics s F hε (show 0 < (9 / 10 : ℝ) / B by positivity) hκ
    _ hends _ hdensity _ _ _ hbad hlong hlength
  · exact Eventually.of_forall fun n => monotone_prefix_pointsIn nodes X hprefix u v
      (Nat.le_floor (by nlinarith [mul_nonneg hε.le (Nat.cast_nonneg (α := ℝ) n)]))
  · exact Eventually.of_forall fun n x hx => ((Nodes.mem_pointsIn (X n)).mp hx).1
  · filter_upwards [hreg] with n hn
    intro x hx y hy hxy
    have h := (hn.2.2.2 x y hx.1 hxy hy.2).1
    exact sub_nonneg.mp ((mul_nonneg (mul_nonneg hc.le (Nat.cast_nonneg _)) (sub_nonneg.mpr hxy)).trans h)
  · filter_upwards [hcompare] with n hn x hx y hy hxy
    exact hn x y hx.1 hxy hy.2
  · filter_upwards [hreg, eventually_gt_atTop (0 : ℕ)] with n hn hnpos j hj hmass
    have hleft : j < (s n).card := by omega
    have hright : j + 1 < (s n).card := by omega
    have hx := ((Nodes.mem_pointsIn (X n)).mp (rowVertex_mem hleft)).1
    have hy := ((Nodes.mem_pointsIn (X n)).mp (rowVertex_mem hright)).1
    have hxy := (rowVertex_strictMonoOn (s n) hleft hright (Nat.lt_succ_self j)).le
    have hbound := hmass.trans (hn.2.2.2 _ _ hx.1 hxy hy.2).2
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hnpos
    apply (div_le_iff₀ hn').mpr
    apply (div_le_iff₀ hB).mpr
    simpa only [rowGap, id_eq, mul_comm, mul_left_comm, mul_assoc] using hbound

end Erdos1132
