module

public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryPhysicalFinalBaseRank

/-!
# Filtered-rowPrefix rank of an ordinary physical right row

The mixed numeric writer prints ordinary constraints by filtering the
source constraint list. This file identifies its filtered position with
the final physical row number from the exact source/gadget roster.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

/-- A source list's accepted index subtype has the same cardinality as
the physically filtered list, with no distinctness assumption on rows. -/
theorem card_filtered_fin_indices
    {α : Type*} (items : List α) (predicate : α → Bool) :
    Fintype.card {index : Fin items.length //
      predicate (items.get index) = true} =
      (items.filter predicate).length := by
  classical
  let indices := (List.finRange items.length).filter
    (fun index => predicate (items.get index))
  have hnodup : indices.Nodup :=
    (List.nodup_finRange items.length).filter _
  calc
    Fintype.card {index : Fin items.length //
        predicate (items.get index) = true} =
        (Finset.univ.filter
          (fun index : Fin items.length =>
            predicate (items.get index) = true)).card :=
          Fintype.card_subtype _
    _ = indices.toFinset.card := by
      simp [indices, List.toFinset_filter, List.toFinset_finRange]
    _ = indices.length := List.toFinset_card_of_nodup hnodup
    _ = (items.filter predicate).length := by
      rw [← List.countP_eq_length_filter,
        ← List.countP_eq_length_filter]
      change List.countP (predicate ∘ fun index => items.get index)
          (List.finRange items.length) = List.countP predicate items
      rw [← List.countP_map]
      simp only [← List.ofFn_eq_map, List.ofFn_get]

/-- The accepted source indices below a selected occurrence are the
accepted indices of that occurrence's list rowPrefix. -/
private noncomputable def canonicalEarlierBasePrefixEquiv
    {d : ℕ} (P : Presentation d)
    (newRight : List (Statement.Signature P.K d))
    (input : PlaneInput (P.extend [] newRight))
    (index : CanonicalBaseRightIndex P newRight input) :
    {prior : CanonicalBaseRightIndex P newRight input //
      prior.1 < index.1} ≃
    {prior : Fin (input.val.right.take index.1.val).length //
      (((input.val.right.take index.1.val).get prior).label <
        P.palette.right.length)} := by
  let rowPrefix := input.val.right.take index.1.val
  have hlength : rowPrefix.length = index.1.val := by
    exact List.length_take_of_le index.1.isLt.le
  let encode :
      {prior : CanonicalBaseRightIndex P newRight input //
        prior.1 < index.1} →
      {prior : Fin rowPrefix.length //
        (rowPrefix.get prior).label < P.palette.right.length} :=
    fun prior => ⟨⟨prior.1.1.val, by
      rw [hlength]
      exact prior.2⟩, by
      have hget :
          (rowPrefix.get ⟨prior.1.1.val, by
            rw [hlength]
            exact prior.2⟩).label =
          (input.val.right.get prior.1.1).label := by
        simp [rowPrefix, List.get_eq_getElem, List.getElem_take]
      exact hget.trans_lt prior.1.2⟩
  apply Equiv.ofBijective encode
  constructor
  · intro first second heq
    apply Subtype.ext
    apply Subtype.ext
    exact Fin.ext (congrArg
      (fun prior : {prior : Fin rowPrefix.length //
        (rowPrefix.get prior).label < P.palette.right.length} => prior.1.val)
      heq)
  · intro prior
    let original : Fin input.val.right.length :=
      ⟨prior.1.val, by
        have h := prior.1.isLt
        have hindex : prior.1.val < index.1.val := by omega
        exact lt_trans hindex index.1.isLt⟩
    have hbase : (input.val.right.get original).label <
        P.palette.right.length := by
      have hget : (rowPrefix.get prior.1).label =
          (input.val.right.get original).label := by
        simp [rowPrefix, original, List.get_eq_getElem, List.getElem_take]
      exact hget.symm ▸ prior.2
    have hbefore : original < index.1 := by
      change prior.1.val < index.1.val
      rw [← hlength]
      exact prior.1.isLt
    refine ⟨⟨⟨original, hbase⟩, hbefore⟩, ?_⟩
    apply Subtype.ext
    rfl

/-- The recovered ordinary row number is literally the length of the
earlier base-label source right-row filter. -/
theorem canonicalFinalRightRowEquiv_base_filter_rank
    {d : ℕ} (P : Presentation d)
    (newRight : List (Statement.Signature P.K d))
    (input : PlaneInput (P.extend [] newRight))
    (family : FixedPaletteSubstitution P [] newRight)
    (index : CanonicalBaseRightIndex P newRight input) :
    (canonicalFinalRightRowEquiv P newRight input family
      (.inl index)).val =
      ((input.val.right.take index.1.val).filter
        (fun row => decide (row.label < P.palette.right.length))).length := by
  rw [canonicalFinalRightRowEquiv_base_rank]
  have hcard := Nat.card_congr
    (canonicalEarlierBasePrefixEquiv P newRight input index)
  rw [hcard]
  rw [Nat.card_eq_fintype_card]
  simpa only [decide_eq_true_eq] using
    (card_filtered_fin_indices
      (input.val.right.take index.1.val)
      (fun row => decide (row.label < P.palette.right.length)))

end SymPlGH.Bridge
