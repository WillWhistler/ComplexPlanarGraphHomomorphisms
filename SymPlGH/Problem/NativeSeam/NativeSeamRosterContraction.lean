module

public import SymPlGH.Problem.NativeSeam.NativeSeamRosterCurrent

/-!
# Valuation of the deterministic native roster

The written vertex numbers only change the assignment coordinates.
Each original coupon retains its edge factors and complete marked
words. Summing the written query gives the contraction on the
original named seams.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSeamRosterNames

open SymPlGH.TwoSorted.NativeRailPiece SymPlGH.TwoSorted.NativeRailPlacement
open scoped Classical BigOperators

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
    {C Wire : Type} {Port : C → Type}
    {seam : ∀ c, Port c → Wire} {side : Wire → Bool}
    {pieces : ∀ c, NativeOrderedRailPiece R (Port c) (side ∘ seam c)}
    (D : NativeSeamRosterNames seam side pieces)

local notation "A" => NativeSeamGraph.ofOrderedPieces seam side pieces

/-- A colouring of the layout vertices. -/
abbrev LayoutAssignment :=
  (Fin D.layout.graph.leftVertices → Fin l) × (Fin D.layout.graph.rightVertices → Fin r)

variable [Fintype C] [Fintype Wire]

private def renumberAssignment : D.LayoutAssignment ≃ (A).NumberedAssignment :=
  ((D.leftNumber.symm.trans (A).occurrence.leftNumber).arrowCongr (Equiv.refl (Fin l))).prodCongr
    ((D.rightNumber.symm.trans (A).occurrence.rightNumber).arrowCongr (Equiv.refl (Fin r)))

private def leftAddress (c : C) (v : Fin ((A).input c).graph.val.leftVertices) :
    Fin D.layout.graph.leftVertices :=
  D.leftNumber ⟨(A).vertex c (.inl v),(A).vertex_side c (.inl v)⟩

private def rightAddress (c : C) (v : Fin ((A).input c).graph.val.rightVertices) :
    Fin D.layout.graph.rightVertices :=
  D.rightNumber ⟨(A).vertex c (.inr v),(A).vertex_side c (.inr v)⟩

private theorem readLeft (a : D.LayoutAssignment) (c : C) (v : Fin ((A).input c).graph.val.leftVertices) :
    (D.renumberAssignment a).1 ((A).leftAddress c v) = a.1 (D.leftAddress c v) := by
  let origin := (⟨(A).vertex c (.inl v),(A).vertex_side c (.inl v)⟩ : {x // (A).vertexSide x = false})
  change a.1 (D.leftNumber ((A).occurrence.leftNumber.symm ((A).occurrence.leftNumber origin))) =
    a.1 (D.leftNumber origin)
  exact congrArg (a.1 ∘ D.leftNumber) ((A).occurrence.leftNumber.symm_apply_apply origin)

private theorem readRight (a : D.LayoutAssignment) (c : C) (v : Fin ((A).input c).graph.val.rightVertices) :
    (D.renumberAssignment a).2 ((A).rightAddress c v) = a.2 (D.rightAddress c v) := by
  let origin := (⟨(A).vertex c (.inr v),(A).vertex_side c (.inr v)⟩ : {x // (A).vertexSide x = true})
  change a.2 (D.rightNumber ((A).occurrence.rightNumber.symm ((A).occurrence.rightNumber origin))) =
    a.2 (D.rightNumber origin)
  exact congrArg (a.2 ∘ D.rightNumber) ((A).occurrence.rightNumber.symm_apply_apply origin)

omit [Fintype C] [Fintype Wire] in
private theorem pieceWeight_original (a : D.LayoutAssignment) (c : C) :
    pieceWeight (P := P) D.layout a.1 a.2 (D.numberedPiece c) =
      (A).localWeight c (a.1 ∘ D.leftAddress c) (a.2 ∘ D.rightAddress c) :=
  (A).pieceWeight_ofFielded c D.layout a.1 a.2 (D.leftAddress c) (D.rightAddress c)

private theorem assignmentWeight_original (a : D.LayoutAssignment) :
    assignmentWeight (P := P) D.layout a.1 a.2 =
      ∏ c, (A).localFactor ((A).numberedColourChart (D.renumberAssignment a)).1 c
        (((A).numberedColourChart (D.renumberAssignment a)).2 c) := by
  rw [assignmentWeight_eq_pieceWeights,D.layout_numberedPieces,List.map_ofFn,List.prod_ofFn]
  let factor (c : C) := pieceWeight (P := P) D.layout a.1 a.2 (D.numberedPiece c)
  change (∏ i, factor (D.rowCoupon i)) = _
  rw [D.rowCoupon.prod_comp factor]
  apply Finset.prod_congr rfl
  intro c _
  rw [show factor c = _ from D.pieceWeight_original a c]
  unfold NativeSeamGraph.localFactor
  have left : (A).readLeft c ((A).numberedColourChart (D.renumberAssignment a)).1
      (((A).numberedColourChart (D.renumberAssignment a)).2 c) = a.1 ∘ D.leftAddress c :=
    funext fun v => ((A).readLeft_of_numberedColourChart (D.renumberAssignment a) c v).trans (D.readLeft a c v)
  have right : (A).readRight c ((A).numberedColourChart (D.renumberAssignment a)).1
      (((A).numberedColourChart (D.renumberAssignment a)).2 c) = a.2 ∘ D.rightAddress c :=
    funext fun v => ((A).readRight_of_numberedColourChart (D.renumberAssignment a) c v).trans (D.readRight a c v)
  rw [left,right]

/-- The legal deterministic query has the contraction of the
original placed marked coupons at their named shared wires. -/
theorem layoutQuery_value (legal : Legal R D.layout) :
    residueValue R ((queryProgram R).run ⟨D.layout,legal⟩) = (A).tensorContraction := by
  rw [queryProgram_run]
  exact query_value_eq_sum_localReads R ⟨D.layout,legal⟩
    (D.renumberAssignment.trans (A).numberedColourChart) (A).localFactor D.assignmentWeight_original

end SymPlGH.TwoSorted.NativeSeamRosterNames
