module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Basic.Real.Basic

/-!
# Ordered vertices of nested rows

The rank of each retained node identifies the new gaps that subdivide an old
gap. If the rows share the endpoints of the interval, these ranks cover the
full span of the new row.
-/

@[expose] public section

open Set

namespace Erdos1132

/-- The node of rank `i` in the increasing enumeration of the row. -/
noncomputable def rowVertex (s : Finset ℝ) (i : ℕ) : ℝ :=
  if hi : i < s.card then s.orderEmbOfFin rfl ⟨i, hi⟩ else 0

theorem rowVertex_mem {s : Finset ℝ} {i : ℕ} (hi : i < s.card) : rowVertex s i ∈ s := by
  simp [rowVertex, hi]

theorem rowVertex_strictMonoOn (s : Finset ℝ) : StrictMonoOn (rowVertex s) (Iio s.card) := by
  intro i hi j hj hij
  simpa only [rowVertex, dite_eq_left (mem_Iio.mp hi), dite_eq_left (mem_Iio.mp hj)] using
    (s.orderEmbOfFin rfl).strictMono (show (⟨i, hi⟩ : Fin s.card) < ⟨j, hj⟩ from hij)

/-- Every member of the row occurs at a rank below its cardinality. -/
theorem exists_rowVertex_eq {s : Finset ℝ} {x : ℝ} (hx : x ∈ s) :
    ∃ i < s.card, rowVertex s i = x := by
  let j := (s.orderIsoOfFin rfl).symm ⟨x, hx⟩
  refine ⟨j.val, j.isLt, ?_⟩
  rw [rowVertex, dite_eq_left j.isLt]
  exact congrArg Subtype.val ((s.orderIsoOfFin rfl).apply_symm_apply ⟨x, hx⟩)

/-- The open gap between adjacent ranks contains no point of the row. -/
theorem not_mem_Ioo_rowVertex_succ {s : Finset ℝ} {i : ℕ} (hi : i + 1 < s.card)
    {x : ℝ} (hx : x ∈ s) : x ∉ Ioo (rowVertex s i) (rowVertex s (i + 1)) := by
  obtain ⟨j, hj, rfl⟩ := exists_rowVertex_eq hx
  intro h
  have hleft := ((rowVertex_strictMonoOn s).lt_iff_lt (show i < s.card by omega) hj).mp h.1
  have hright := ((rowVertex_strictMonoOn s).lt_iff_lt hj hi).mp h.2
  omega

theorem rowVertex_endpoints {s : Finset ℝ} {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s)
    (hI : ∀ x ∈ s, x ∈ Icc a b) :
    rowVertex s 0 = a ∧ rowVertex s (s.card - 1) = b := by
  have hpos := Finset.card_pos.mpr ⟨a, ha⟩
  have hlast : s.card - 1 < s.card := by omega
  simp only [rowVertex, dite_eq_left hpos, dite_eq_left hlast, Finset.orderEmbOfFin_zero rfl hpos,
    Finset.orderEmbOfFin_last rfl hpos]
  exact ⟨le_antisymm (s.min'_le _ ha) (hI _ (s.min'_mem _)).1,
    le_antisymm (hI _ (s.max'_mem _)).2 (s.le_max' _ hb)⟩

/-- Inclusion sends each old rank to the rank of the same node in the new row.
The first and last ranks agree with the new endpoint ranks when both endpoints
are retained. -/
theorem exists_row_refinement {s t : Finset ℝ} {a b : ℝ} (hst : s ⊆ t)
    (ha : a ∈ s) (hb : b ∈ s) (hI : ∀ x ∈ t, x ∈ Icc a b) :
    ∃ rank : ℕ → ℕ, rank 0 = 0 ∧ rank (s.card - 1) = t.card - 1 ∧
      StrictMonoOn rank (Iio s.card) ∧
      ∀ i < s.card, rank i < t.card ∧ rowVertex t (rank i) = rowVertex s i := by
  let rank (i : ℕ) := if hi : i < s.card then
    ((t.orderIsoOfFin rfl).symm ⟨rowVertex s i, hst (rowVertex_mem hi)⟩).val else 0
  have hvertex (i : ℕ) (hi : i < s.card) :
      rank i < t.card ∧ rowVertex t (rank i) = rowVertex s i := by
    let x : t := ⟨rowVertex s i, hst (rowVertex_mem hi)⟩
    let j := (t.orderIsoOfFin rfl).symm x
    have hrank : rank i = j.val := dite_eq_left hi
    refine ⟨hrank ▸ j.isLt, ?_⟩
    rw [hrank, rowVertex, dite_eq_left j.isLt]
    exact congrArg Subtype.val ((t.orderIsoOfFin rfl).apply_symm_apply x)
  have hs := rowVertex_endpoints ha hb fun x hx => hI x (hst hx)
  have ht := rowVertex_endpoints (hst ha) (hst hb) hI
  have hps := Finset.card_pos.mpr ⟨a, ha⟩
  have hpt := Finset.card_pos.mpr ⟨a, hst ha⟩
  have hsLast : s.card - 1 < s.card := by omega
  have htLast : t.card - 1 < t.card := by omega
  have hinj := (rowVertex_strictMonoOn t).injOn
  refine ⟨rank, hinj (hvertex 0 hps).1 hpt ((hvertex 0 hps).2.trans (hs.1.trans ht.1.symm)),
    hinj (hvertex _ hsLast).1 htLast ((hvertex _ hsLast).2.trans (hs.2.trans ht.2.symm)), ?_,
    hvertex⟩
  intro i hi j hj hij
  apply ((rowVertex_strictMonoOn t).lt_iff_lt (hvertex i hi).1 (hvertex j hj).1).mp
  rw [(hvertex i hi).2, (hvertex j hj).2]
  exact rowVertex_strictMonoOn s hi hj hij

end Erdos1132
