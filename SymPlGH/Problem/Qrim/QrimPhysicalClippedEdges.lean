module

public import SymPlGH.Problem.Qrim.QrimPhysicalVertexChart

/-!
# The clipped numeric word reads the original directed edge pieces

The word lists the retained even pieces of every measured strip in
original edge order. A cut return gives its original R label on
the centre and the paid P label at the two stems.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.QrimPlacedRows

open PlanarHom PlanarHom.Complexity PlanarHom.MultiGraph PlanarHom.MultiGraph.PlaneDrawing
open SymPlGH.Complexity.Structured Kasteleyn
open scoped Classical


attribute [local irreducible] numberedQrimContactRowsProgram numberedQrimVerticesProgram

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G} {A : ExactRibbonAtlas D}
  {returns : Finset E} {column : V → Bool} (C : QrimPlacedRows A returns column)

abbrev ClippedPiece := {p : (qrimReturnCuts A C.activeReturns).Piece // p.2.val % 2 = 0}

def clippedSlotCount (e : E) : ℕ :=
  if e ∈ C.activeReturns then 3 else 1

def clippedAt (e : E) (slot : Fin (C.clippedSlotCount e)) :
    C.ClippedPiece :=
  ⟨⟨e,⟨2 * slot.val,by
      have fits := slot.isLt
      rw [qrimReturnCuts_count]
      by_cases active : e ∈ C.activeReturns <;> simp only [clippedSlotCount, active, ite_true,
          ite_false] at fits ⊢ <;> omega⟩⟩,
    by simp⟩

private theorem clippedAt_injective (e : E) : Function.Injective (C.clippedAt e) := by
  intro i j same
  apply Fin.ext
  have sameIndex := congrArg (fun p : C.ClippedPiece => p.val.2.val) same
  change 2 * i.val = 2 * j.val at sameIndex
  omega

private theorem clippedAt_complete (p : C.ClippedPiece) :
    ∃ j, C.clippedAt p.val.1 j = p := by
  have fits := p.val.2.isLt
  have even := p.property
  have range := Nat.lt_of_lt_of_le fits
    (Nat.le_of_eq (congrArg (· + 1) (qrimReturnCuts_count A C.activeReturns p.val.1)))
  have bound : p.val.2.val / 2 < C.clippedSlotCount p.val.1 := by
    by_cases active : p.val.1 ∈ C.activeReturns <;> simp only [clippedSlotCount, active, ite_true,
        ite_false] at range ⊢ <;> omega
  refine ⟨⟨_,bound⟩,Subtype.ext (Sigma.ext rfl (heq_of_eq (Fin.ext ?_)))⟩
  change 2 * (p.val.2.val / 2) = p.val.2.val
  omega

/-- A proof-side roster of the actual even pieces, in the numeric
compiler's original edge order. -/
def clippedPieceSlots (edges : List E) : List C.ClippedPiece :=
  edges.flatMap fun e => List.ofFn (C.clippedAt e)

theorem clippedPieceSlots_nodup (edges : List E) (unique : edges.Nodup) :
    (C.clippedPieceSlots edges).Nodup := by
  refine List.nodup_flatMap.mpr ⟨?_,?_⟩
  · intro e _
    rw [List.ofFn_eq_map]
    exact (List.nodup_finRange _).map (C.clippedAt_injective e)
  · refine List.Pairwise.imp_of_mem ?_ unique
    intro e f _ _ apart
    apply List.disjoint_left.mpr
    intro piece fromE fromF
    obtain ⟨i,one⟩ := List.mem_ofFn.mp fromE
    obtain ⟨j,two⟩ := List.mem_ofFn.mp fromF
    exact apart (congrArg (fun p : C.ClippedPiece => p.val.1) (one.trans two.symm))

theorem clippedPieceSlots_mem (edges : List E) (covers : ∀ e, e ∈ edges) (p : C.ClippedPiece) :
    p ∈ C.clippedPieceSlots edges := by
  obtain ⟨j,same⟩ := C.clippedAt_complete p
  exact List.mem_flatMap.mpr ⟨p.val.1,covers _,List.mem_ofFn.mpr ⟨j,same⟩⟩

variable {g : MixedCode} {b u : ℕ} {valid : g.Valid b u}
  {D' : PlaneDrawing (g.toMultiGraph valid)} {A' : ExactRibbonAtlas D'}
  {returns' : Finset (Fin g.edges.length)} {column' : Fin g.vertices → Bool}
  (P : QrimPlacedRows A' returns' column')
  (input : QrimRowsInput)
  (component : {part // part ∈ numberedQrimRowPartsProgram.run input.1} ≃
    QrimRowComponent (g.toMultiGraph valid) returns' column')
  (read : ∀ p, numberedQrimOneContactRowProgram.run (input,p.val) =
    (p.val.headD 0,(P.row (component p)).contour.word.map
      (realQrimContact (G := g.toMultiGraph valid) Fin.valEmbedding Fin.valEmbedding column')))

abbrev placementVertex := P.numberedQrimVertexEquiv (Equiv.refl _) Fin.valEmbedding input component read

/-- A clipped occurrence retains the label from the actual original
edge, except for the two new normalized carrier stems. -/
def clippedPieceEntry (paidP : ℕ) (p : P.ClippedPiece) : QrimBinaryOccurrence :=
  let shape := qrimClippedReturnGraph A' P.activeReturns
  let u := (P.placementVertex input component read (.inl (.inl (shape.src p)))).val
  let v := (P.placementVertex input component read (.inl (.inl (shape.dst p)))).val
  (u,v,if p.val.1 ∈ P.activeReturns ∧ p.val.2.val ≠ 2 then paidP else g.edges[p.val.1.val].2.2)

private theorem chart_clippedVertex (e : Fin g.edges.length)
    (i : Fin ((qrimReturnCuts A' P.activeReturns).count e + 2)) :
    let layout := qrimCouponLayout g.vertices
      (numberedQrimVerticesProgram.run (numberedQrimContactRowsProgram.run input))
    (P.placementVertex input component read (.inl (.inl
      ((qrimReturnCuts A' P.activeReturns).vertex (g.toMultiGraph valid) e i)))).val =
      if i.val = 0 then g.edges[e.val].1
      else if i.val = (qrimReturnCuts A' P.activeReturns).count e + 1 then g.edges[e.val].2.1
      else qrimNumberedRowCut layout.2 e.val (i.val-1) := by
  intro layout
  by_cases start : i.val = 0
  · rw [ite_eq_left start]
    unfold OrderedEdgeCuts.vertex
    rw [dite_eq_left (Fin.ext start)]
    exact P.numberedQrimVertexEquiv_old (Equiv.refl _) Fin.valEmbedding input component read _
  · rw [ite_eq_right start]
    unfold OrderedEdgeCuts.vertex
    rw [dite_eq_right (fun h => start (congrArg Fin.val h))]
    by_cases finish : i.val = (qrimReturnCuts A' P.activeReturns).count e+1
    · rw [ite_eq_left finish,dite_eq_left (Fin.ext finish)]
      exact P.numberedQrimVertexEquiv_old (Equiv.refl _) Fin.valEmbedding input component read _
    · rw [ite_eq_right finish,dite_eq_right (fun h => finish (congrArg Fin.val h))]
      have active : e ∈ P.activeReturns := by
        by_contra missing
        have fits := i.isLt
        have zero : (qrimReturnCuts A' P.activeReturns).count e = 0 := by simp [missing]
        have endPoint : i.val = (qrimReturnCuts A' P.activeReturns).count e+1 := by omega
        exact finish endPoint
      have bound : i.val - 1 < 4 := by
        have fits := i.isLt
        have count : (qrimReturnCuts A' P.activeReturns).count e = 4 := by simp [active]
        omega
      exact P.numberedQrimVertexEquiv_cut (Equiv.refl _) Fin.valEmbedding input component read ⟨e,active⟩ ⟨_,bound⟩

private theorem clippedPieceEntry_at (paidP : ℕ) (e : Fin g.edges.length) :
    let layout := qrimCouponLayout g.vertices
      (numberedQrimVerticesProgram.run (numberedQrimContactRowsProgram.run input))
    (List.ofFn (P.clippedAt e)).map (P.clippedPieceEntry input component read paidP) =
      (qrimClippedOccurrenceProgram paidP).run (layout.2,e.val,g.edges[e.val]) := by
  intro layout
  have sameActive : e.val ∈ layout.2.2 ↔ e ∈ P.activeReturns :=
    P.numberedQrimVertices_edge_read input Fin.valEmbedding Fin.valEmbedding component read e
  rw [qrimClippedOccurrenceProgram_run,List.map_ofFn]
  by_cases live : e ∈ P.activeReturns
  · rw [ite_eq_left (sameActive.mpr live)]
    have width : P.clippedSlotCount e = 3 := by simp [clippedSlotCount,live]
    let raw : Fin 3 → QrimBinaryOccurrence :=
      ![(g.edges[e.val].1,qrimNumberedRowCut layout.2 e.val 0,paidP),
        (qrimNumberedRowCut layout.2 e.val 1,qrimNumberedRowCut layout.2 e.val 2,g.edges[e.val].2.2),
        (qrimNumberedRowCut layout.2 e.val 3,g.edges[e.val].2.1,paidP)]
    have readAt (j : Fin 3) :
        P.clippedPieceEntry input component read paidP (P.clippedAt e (j.cast width.symm)) = raw j := by
      simp only [clippedPieceEntry,qrimClippedReturnGraph,OrderedEdgeCuts.graph,
        P.chart_clippedVertex input component read]
      fin_cases j <;> simp [raw,clippedAt,live,layout]
    apply List.ext_getElem
    · simp [width]
    · intro i left right
      have fits : i < 3 := by simpa using right
      let j : Fin 3 := ⟨i,fits⟩
      rw [List.getElem_ofFn]
      exact (readAt j).trans (by interval_cases i <;> rfl)
  · rw [ite_eq_right (fun marked => live (sameActive.mp marked))]
    have width : P.clippedSlotCount e = 1 := by simp [clippedSlotCount,live]
    apply List.ext_getElem
    · simp [width]
    · intro i left right
      have zero : i = 0 := by simpa using right
      subst i
      simp only [List.getElem_ofFn,Function.comp_apply,clippedPieceEntry,qrimClippedReturnGraph,
        OrderedEdgeCuts.graph,P.chart_clippedVertex input component read]
      simp [clippedAt,live]

/-- The exact printed clipped body has one word for every physical
retained piece in the original numbered edge list. -/
theorem clippedPieceSlots_entries (paidP : ℕ) :
    let layout := qrimCouponLayout g.vertices
      (numberedQrimVerticesProgram.run (numberedQrimContactRowsProgram.run input))
    (P.clippedPieceSlots (List.finRange g.edges.length)).map
        (P.clippedPieceEntry input component read paidP) =
      (qrimClippedOccurrencesProgram paidP).run (layout.2,g.edges) := by
  intro layout
  rw [qrimClippedOccurrencesProgram_run,List.mapIdx_eq_ofFn,List.ofFn_eq_map]
  rw [clippedPieceSlots,List.map_flatMap]
  simp only [List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro e _
  exact P.clippedPieceEntry_at input component read paidP e

end SymPlGH.TwoSorted.QrimPlacedRows
