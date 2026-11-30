module

public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Order.LeftRightNhds

/-!
# The category argument for unbounded excess

A continuous row that exceeds a threshold at a point also exceeds it on a
neighborhood. If every closed subinterval contains such a point on every
tail, the corresponding open sets are dense in the interpolation interval.
-/

@[expose] public section

open Filter Set

namespace Erdos1132

/-- Local exceedances on nondegenerate closed intervals give a comeager set
of points where the rows exceed every real threshold on every tail. -/
theorem residual_unbounded_of_interval (g : ℕ → ℝ → ℝ) (hcontinuous : ∀ n, Continuous (g n))
    (hlocal : ∀ a b : ℝ, -1 < a → a < b → b < 1 → ∀ M N : ℕ,
      ∃ x ∈ Icc a b, ∃ n ≥ N, (M : ℝ) < g n x) :
    ∀ᶠ x in residual (Ioo (-1 : ℝ) 1), ∀ M : ℝ, ∀ N : ℕ, ∃ n ≥ N, M < g n x.val := by
  have htail (M N : ℕ) : ∀ᶠ x in residual (Ioo (-1 : ℝ) 1), ∃ n ≥ N, (M : ℝ) < g n x.val := by
    apply residual_of_dense_open
    · apply isOpen_iff_forall_mem_open.mpr
      rintro x ⟨n, hn, hx⟩
      exact ⟨{y | (M : ℝ) < g n y.val}, fun _ hy => ⟨n, hn, hy⟩,
        isOpen_lt continuous_const ((hcontinuous n).comp continuous_subtype_val), hx⟩
    · apply dense_iff_inter_open.mpr
      rintro U hU ⟨x, hx⟩
      have hopen : IsOpen (Subtype.val '' U) := isOpen_Ioo.isOpenMap_subtype_val U hU
      obtain ⟨b, hxb, hsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp
        (nhdsWithin_le_nhds (hopen.mem_nhds (mem_image_of_mem Subtype.val hx)))
      have hb := (Subtype.coe_image_subset _ U) (hsub (right_mem_Icc.mpr hxb.le))
      obtain ⟨y, hy, n, hn, hlarge⟩ := hlocal x.val b x.property.1 hxb hb.2 M N
      obtain ⟨z, hz, rfl⟩ := hsub hy
      exact ⟨z, hz, n, hn, hlarge⟩
  have hall := eventually_countable_forall.mpr fun M => eventually_countable_forall.mpr (htail M)
  filter_upwards [hall] with x hx M N
  obtain ⟨k, hk⟩ := exists_nat_gt M
  obtain ⟨n, hn, hlarge⟩ := hx k N
  exact ⟨n, hn, hk.trans hlarge⟩

end Erdos1132
