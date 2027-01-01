module

public import SymPlGH.Problem.Qrim.QrimNumberedDomainLayout
public import SymPlGH.Problem.Qrim.QrimSharedBinaryRead
public import SymPlGH.Problem.Qrim.QrimCompiledDrawing

/-!
# The actual Q-rim output belongs to the paid typed language

The old edges, clips and both types of Q lanes retain the
indicated palette and endpoints. The fixed template compiler
adds only the typed placements at those same shared coordinates.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.QrimPlacedRows

open PlanarHom PlanarHom.Complexity PlanarHom.MultiGraph
open PlanarHom.MultiGraph.PlaneDrawing PlanarHom.FixedGadgetNetwork
open PlanarHom.PrescribedDomains PlanarHom.TypedGadgetAppend
open SymPlGH.Complexity.Structured
open scoped Classical


attribute [local irreducible] numberedQrimNetworkProgram numberedQrimContactRowsProgram numberedQrimVerticesProgram

variable {g : MixedCode} {b u : ℕ} {valid : g.Valid b (u+2)}
  {D : PlaneDrawing (g.toMultiGraph valid)} {A : ExactRibbonAtlas D}
  {returns : Finset (Fin g.edges.length)} {column : Fin g.vertices → Bool}
  (C : QrimPlacedRows A returns column) (input : QrimRowsInput)
  (component : {part // part ∈ numberedQrimRowPartsProgram.run input.1} ≃
    QrimRowComponent (g.toMultiGraph valid) returns column)
  (read : ∀ p, numberedQrimOneContactRowProgram.run (input,p.val) =
    (p.val.headD 0,(C.row (component p)).contour.word.map
      (realQrimContact (G := g.toMultiGraph valid) Fin.valEmbedding Fin.valEmbedding column)))

private abbrev issued := numberedQrimVerticesProgram.run (numberedQrimContactRowsProgram.run input)

abbrev QrimNumberedQueryTyping.network (paidP paidQ : Fin b) (tag : Fin 2) :=
  (numberedQrimNetworkProgram paidP.val paidQ.val tag u).run (g,numberedQrimContactRowsProgram.run input)
open QrimNumberedQueryTyping

variable {B : Fin b → Fin 2 → Fin 2 → Prop} {T : Fin u → Fin 2 → Prop}
  {ordinary : List (ℕ × ℕ)} {old : ℕ → Fin 2}

include read in
private theorem numberedClipped_typed (initial : Tagged B T ordinary g old)
    (paidP : Fin b) (tag : Fin 2) (paidAt : B paidP tag tag)
    (old_read : ∀ v : Fin g.vertices, old v.val = qrimOldTag column tag v)
    (edge : QrimBinaryOccurrence)
    (present : edge ∈ (qrimClippedOccurrencesProgram paidP.val).run
      ((qrimCouponLayout g.vertices (issued input)).2,g.edges))
    (fits : edge.2.2 < b) :
    let tags := qrimBaseTag old g.vertices (issued input).2.length tag
    B ⟨edge.2.2,fits⟩ (tags edge.1) (tags edge.2.1) := by
  intro tags
  let layout := (qrimCouponLayout g.vertices (issued input)).2
  rw [qrimClippedOccurrencesProgram_run] at present
  obtain ⟨piece,seen,atPiece⟩ := List.mem_flatten.mp present
  obtain ⟨i,hi,same⟩ := List.mem_mapIdx.mp seen
  let e : Fin g.edges.length := ⟨i,hi⟩
  let oldEdge := g.edges[i]
  have oldValid := valid.1 oldEdge (List.getElem_mem hi)
  have readSource : tags oldEdge.1 = old oldEdge.1 := qrimBaseTag_old old _ _ tag _ oldValid.1
  have readTarget : tags oldEdge.2.1 = old oldEdge.2.1 := qrimBaseTag_old old _ _ tag _ oldValid.2.1
  rw [← same,qrimClippedOccurrenceProgram_run] at atPiece
  change edge ∈ (if i ∈ layout.2 then
    [(oldEdge.1,qrimNumberedRowCut layout i 0,paidP.val),
      (qrimNumberedRowCut layout i 1,qrimNumberedRowCut layout i 2,oldEdge.2.2),
      (qrimNumberedRowCut layout i 3,oldEdge.2.1,paidP.val)]
    else [oldEdge]) at atPiece
  by_cases active : i ∈ layout.2
  · have returned : e ∈ C.activeReturns :=
      (C.numberedQrimVertices_edge_read input Fin.valEmbedding Fin.valEmbedding component read e).mp active
    have isReturn : e ∈ returns := by
      unfold activeReturns at returned
      simp only [Finset.mem_filter] at returned
      exact returned.1
    have rows := C.rowEdge e isReturn
    have left : old oldEdge.1 = tag := by
      change old ((g.toMultiGraph valid).src e).val = tag
      rw [old_read,qrimOldTag,rows.1]
      rfl
    have right : old oldEdge.2.1 = tag := by
      change old ((g.toMultiGraph valid).dst e).val = tag
      rw [old_read,qrimOldTag,rows.2]
      rfl
    have cut (j : Fin 4) : tags (qrimNumberedRowCut layout i j.val) = tag := by
      have lower := (qrimNumberedRowCut_range layout i j.val active j.isLt).1
      rw [qrimNumberedRowCutProgram_run] at lower
      exact qrimBaseTag_cut old g.vertices (issued input).2.length tag _ lower
    rw [ite_eq_left active] at atPiece
    simp only [List.mem_cons,List.not_mem_nil,or_false] at atPiece
    rcases atPiece with position | position | position
    · subst edge
      change B paidP (tags oldEdge.1) (tags (qrimNumberedRowCut layout i (0 : Fin 4).val))
      rw [readSource,left,cut]
      exact paidAt
    · subst edge
      change B ⟨oldEdge.2.2,oldValid.2.2⟩
        (tags (qrimNumberedRowCut layout i (1 : Fin 4).val)) (tags (qrimNumberedRowCut layout i (2 : Fin 4).val))
      rw [cut,cut]
      have permitted := initial.edges oldEdge (List.getElem_mem hi)
      rw [left,right] at permitted
      exact permitted
    · subst edge
      change B paidP (tags (qrimNumberedRowCut layout i (3 : Fin 4).val)) (tags oldEdge.2.1)
      rw [cut,readTarget,right]
      exact paidAt
  · rw [ite_eq_right active,List.mem_singleton] at atPiece
    subst edge
    rw [readSource,readTarget]
    exact initial.edges oldEdge (List.getElem_mem hi)

include read in
private theorem numberedRimLane_typed (paidQ : Fin b) (tag : Fin 2)
    (paidAt : B paidQ (1-tag) (1-tag)) (old_read : ∀ v : Fin g.vertices, old v.val = qrimOldTag column tag v)
    (edge : QrimBinaryOccurrence)
    (present : edge ∈ (qrimNumberedLaneOccurrencesProgram paidQ.val).run
      ((qrimCouponLayout g.vertices (issued input)).1,numberedQrimContactRowsProgram.run input))
    (fits : edge.2.2 < b) :
    let tags := qrimBaseTag old g.vertices (issued input).2.length tag
    B ⟨edge.2.2,fits⟩ (tags edge.1) (tags edge.2.1) := by
  intro tags
  rw [← C.numberedRimLaneSlots_entries input component (Equiv.refl _) Fin.valEmbedding read paidQ.val] at present
  obtain ⟨lane,_,rfl⟩ := List.mem_map.mp present
  let address := C.numberedQrimSharedSiteEquiv (Equiv.refl _) Fin.valEmbedding input component read
  let source : C.SharedSite := .inl (.inr (C.rimLaneSource lane))
  let target : C.SharedSite := .inl ((C.rimLaneTarget lane).map Subtype.val id)
  have sourceAddress : (address source).val =
      (C.numberedRimLaneEntry input component (Equiv.refl _) Fin.valEmbedding read paidQ.val lane).1 :=
    (C.numberedQrimSharedSiteEquiv_atPlaced (Equiv.refl _) Fin.valEmbedding input component read source).trans
      (congrArg (fun s => (C.numberedQrimVertexEquiv (Equiv.refl _) Fin.valEmbedding input component read s).val)
        (C.rimLaneSource_placed lane))
  have targetAddress : (address target).val =
      (C.numberedRimLaneEntry input component (Equiv.refl _) Fin.valEmbedding read paidQ.val lane).2.1 :=
    (C.numberedQrimSharedSiteEquiv_atPlaced (Equiv.refl _) Fin.valEmbedding input component read target).trans
      (congrArg (fun s => (C.numberedQrimVertexEquiv (Equiv.refl _) Fin.valEmbedding input component read s).val)
        (C.rimLaneTarget_placed lane))
  have toColumn : C.sharedQrimTag tag target = 1-tag := by
    unfold target
    rcases C.rimLaneTarget lane with v | p
    · change qrimOldTag column tag v.val = _
      simp only [qrimOldTag,v.property,ite_true]
    · rfl
  have tagAt (s : C.SharedSite) : tags (address s).val = C.sharedQrimTag tag s :=
    C.qrimBaseTag_atSharedSite input component read old tag old_read s
  change B paidQ (tags _) (tags _)
  rw [← sourceAddress,← targetAddress,tagAt source,tagAt target,toColumn]
  exact paidAt

include read in
/-- The physical output of the measured Q-rim placement carries the
actual typed graph promise of the paid palette. -/
theorem actualQrimCompile_encoded (initial : Tagged B T ordinary g old)
    (cross maskP maskQ paidP : Fin b) (tag : Fin 2) (h : ℕ)
    (crossAt : B cross tag (1-tag)) (rowAt : B maskP tag tag)
    (columnAt : B maskQ (1-tag) (1-tag)) (paidAt : B paidP tag tag)
    (old_read : ∀ v : Fin g.vertices, old v.val = qrimOldTag column tag v) :
    let w := network (g := g) (u := u) input paidP maskQ tag
    EncodedGraph B T (compile [qrimCrossingTemplate cross maskP maskQ tag h u] w) := by
  intro w
  let kit := qrimCrossingTemplate cross maskP maskQ tag h u
  let tags := qrimBaseTag old g.vertices (issued input).2.length tag
  have fit : w.Valid [kit] b (u+2) := C.actualNetwork_valid input component read cross maskP maskQ paidP tag h
  have growth : g.vertices ≤ w.base.vertices := by
    change g.vertices ≤ ((numberedQrimNetworkProgram paidP.val maskQ.val tag u).run
      (g,numberedQrimContactRowsProgram.run input)).base.vertices
    rw [numberedQrimNetworkProgram_run]
    exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have base : Tagged B T ordinary w.base tags := by
    refine ⟨fit.1,numberedQrimNetwork_domains ordinary _ old paidP.val maskQ.val u tag initial.domains,?_,?_,?_⟩
    · intro e seen
      have falls := (fit.1.1 e seen).2.2
      change e ∈ ((numberedQrimNetworkProgram paidP.val maskQ.val tag u).run
        (g,numberedQrimContactRowsProgram.run input)).base.edges at seen
      rw [numberedQrimNetworkProgram_run] at seen
      dsimp only at seen
      rw [qrimCouponLayoutProgram_run] at seen
      rcases List.mem_append.mp seen with original | new
      · exact C.numberedClipped_typed input (component := component) read initial paidP tag paidAt old_read e original
          falls
      · exact C.numberedRimLane_typed input component read maskQ tag columnAt old_read e new falls
    · intro j hj
      exact ⟨(initial.ordinary_valid j hj).1.trans_le growth,(initial.ordinary_valid j hj).2⟩
    · intro j hj
      change T _ (qrimBaseTag old g.vertices (issued input).2.length tag j.1)
      rw [qrimBaseTag_old old _ _ tag _ (initial.ordinary_valid j hj).1]
      exact initial.ordinary_typed j hj
  have enough (a : Gate) (seen : a ∈ w.gates) :
      ∃ fresh,TemplateTyping (ut := u) B (gateTemplate [kit] a) fresh ∧
        ∀ v, v < (gateTemplate [kit] a).boundary → tags (a.2.getD v 0) = fresh v := by
    rw [actualNetwork_gates (g := g) (domains := u) input paidP.val maskQ.val tag] at seen
    obtain ⟨key,printed,rfl⟩ := List.mem_map.mp seen
    obtain ⟨d, rfl⟩ := (C.numberedQrimVertices_dart_read input Fin.valEmbedding Fin.valEmbedding component read key).mp
        printed
    refine ⟨qrimTemplateSort tag, qrimCrossingTemplate_typed B cross maskP maskQ tag h u crossAt rowAt columnAt,?_⟩
    intro v hv
    exact C.actualQrimGate_tags input (component := component) read old tag old_read d ⟨v,hv⟩
  obtain ⟨final,placed,_⟩ := compile_tagged [kit] B T ordinary w.base.vertices tags w.gates
    fit.2.2 enough w.base tags base le_rfl (fun _ _ => rfl)
  exact placed.encodedGraph (C.actualQrimCompile_planar input component read cross maskP maskQ paidP tag h).2

end SymPlGH.TwoSorted.QrimPlacedRows
