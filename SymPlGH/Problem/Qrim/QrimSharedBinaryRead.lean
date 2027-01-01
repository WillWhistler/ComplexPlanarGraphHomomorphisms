module

public import SymPlGH.Problem.Qrim.QrimSharedAssignments

/-!
# Exact binary factor reads on the numbered shared assignment

The paid P stems, old R occurrence and exterior Q lane factors
read the shared variables of the same network as its gate sum.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.QrimPlacedRows

open PlanarHom PlanarHom.Complexity PlanarHom.FixedGadgetNetwork PlanarHom.MultiGraph
open PlanarHom.MultiGraph.PlaneDrawing SymPlGH.Complexity.Structured Kasteleyn
open scoped Classical BigOperators


attribute [local irreducible] numberedQrimNetworkProgram numberedQrimContactRowsProgram numberedQrimVerticesProgram

variable {g : MixedCode} {b domains : ℕ} {valid : g.Valid b (domains+2)}
  {D : PlaneDrawing (g.toMultiGraph valid)} {A : ExactRibbonAtlas D}
  {returns : Finset (Fin g.edges.length)} {column : Fin g.vertices → Bool}
  (C : QrimPlacedRows A returns column) (input : QrimRowsInput)
  (component : {part // part ∈ numberedQrimRowPartsProgram.run input.1} ≃
    QrimRowComponent (g.toMultiGraph valid) returns column)
  (read : ∀ p, numberedQrimOneContactRowProgram.run (input,p.val) =
    (p.val.headD 0,(C.row (component p)).contour.word.map
      (realQrimContact (G := g.toMultiGraph valid) Fin.valEmbedding Fin.valEmbedding column)))

abbrev QrimSharedBinaryRead.issued := numberedQrimVerticesProgram.run (numberedQrimContactRowsProgram.run input)
open QrimSharedBinaryRead

abbrev QrimSharedBinaryRead.network (paidP paidQ : Fin b) (tag : Fin 2) :=
  (numberedQrimNetworkProgram paidP.val paidQ.val tag domains).run
    (g,numberedQrimContactRowsProgram.run input)

variable {X K : Type} [CommSemiring K]

private theorem shared_read_binary (paidP paidQ : Fin b) (tag : Fin 2)
    (M : Fin b → Matrix X X K) (a : C.SharedSite → X)
    (s t : C.SharedSite) (entry : Fin b) :
    let w := network (g := g) (domains := domains) input paidP paidQ tag
    let chart := C.numberedQrimNetworkSiteEquiv input component read paidP paidQ tag
    MixedCode.binaryValue w.base.vertices b M (a ∘ chart.symm) ((chart s).val,(chart t).val,entry.val) =
      M entry (a s) (a t) := by
  intro w chart
  have bound : (chart s).val < w.base.vertices ∧ (chart t).val < w.base.vertices ∧ entry.val < b :=
    ⟨(chart s).isLt,(chart t).isLt,entry.isLt⟩
  simp only [MixedCode.binaryValue,dite_eq_left bound,Function.comp_apply,chart.symm_apply_apply,Fin.eta]

/-- The entry on the actual old binary occurrence, after inserting
the two normalized carrier stems exactly where needed. -/
def qrimPlacedClippedFactor (paidP : Fin b) (M : Fin b → Matrix X X K) (a : C.SharedSite → X)
    (e : Fin g.edges.length) : K :=
  let left := a (.inl (.inl ((g.toMultiGraph valid).src e)))
  let right := a (.inl (.inl ((g.toMultiGraph valid).dst e)))
  let old : Fin b := ⟨g.edges[e.val].2.2,(valid.1 _ (List.getElem_mem e.isLt)).2.2⟩
  if live : e ∈ C.activeReturns then
    let cut (i : Fin 4) := a (.inr (⟨e,live⟩,i))
    M paidP left (cut 0) * M old (cut 1) (cut 2) * M paidP (cut 3) right
  else M old left right

/-- Read every actual emitted clipped binary word, keeping the
old edge order and the label of the R piece. -/
theorem actualQrimBase_clippedProduct (paidP paidQ : Fin b) (tag : Fin 2)
    (M : Fin b → Matrix X X K) (a : C.SharedSite → X) :
    let w := network (g := g) (domains := domains) input paidP paidQ tag
    let chart := C.numberedQrimNetworkSiteEquiv input component read paidP paidQ tag
    let layout := qrimCouponLayout g.vertices (issued input)
    (((qrimClippedOccurrencesProgram paidP.val).run (layout.2,g.edges)).map
      (MixedCode.binaryValue w.base.vertices b M (a ∘ chart.symm))).prod =
      ∏ e : Fin g.edges.length, C.qrimPlacedClippedFactor paidP M a e := by
  intro w chart layout
  let val := MixedCode.binaryValue w.base.vertices b M (a ∘ chart.symm)
  have atCut (e : {e // e ∈ C.activeReturns}) (i : Fin 4) :
      (chart (.inr (e,i))).val = qrimNumberedRowCut layout.2 e.val.val i.val :=
    (C.numberedQrimSharedSiteEquiv_atPlaced (Equiv.refl _) Fin.valEmbedding input component read (.inr (e,i))).trans
      (C.numberedQrimVertexEquiv_cut (Equiv.refl _) Fin.valEmbedding input component read e i)
  have paid (s t : C.SharedSite) (label : Fin b) :
      val ((chart s).val,(chart t).val,label.val) = M label (a s) (a t) :=
    C.shared_read_binary input component read paidP paidQ tag M a s t label
  have one (e : Fin g.edges.length) :
      (((qrimClippedOccurrenceProgram paidP.val).run (layout.2,e.val,g.edges[e.val])).map val).prod =
        C.qrimPlacedClippedFactor paidP M a e := by
    let left : C.SharedSite := .inl (.inl ((g.toMultiGraph valid).src e))
    let right : C.SharedSite := .inl (.inl ((g.toMultiGraph valid).dst e))
    let label : Fin b := ⟨g.edges[e.val].2.2,(valid.1 _ (List.getElem_mem e.isLt)).2.2⟩
    have marked : e.val ∈ layout.2.2 ↔ e ∈ C.activeReturns :=
      C.numberedQrimVertices_edge_read input Fin.valEmbedding Fin.valEmbedding component read e
    have src : (chart left).val = g.edges[e.val].1 := rfl
    have dst : (chart right).val = g.edges[e.val].2.1 := rfl
    rw [qrimClippedOccurrenceProgram_run,qrimPlacedClippedFactor]
    by_cases live : e ∈ C.activeReturns
    · rw [ite_eq_left (marked.mpr live),dite_eq_left live]
      let piece (j : Fin 4) : C.SharedSite := .inr (⟨e,live⟩,j)
      have a0 := paid left (piece 0) paidP
      have a1 := paid (piece 1) (piece 2) label
      have a2 := paid (piece 3) right paidP
      change val ((chart left).val,(chart (.inr (⟨e,live⟩,0))).val,paidP.val) = _ at a0
      change val ((chart (.inr (⟨e,live⟩,1))).val,(chart (.inr (⟨e,live⟩,2))).val,label.val) = _ at a1
      change val ((chart (.inr (⟨e,live⟩,3))).val,(chart right).val,paidP.val) = _ at a2
      rw [src,atCut] at a0
      rw [atCut,atCut] at a1
      rw [atCut,dst] at a2
      simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,← mul_assoc]
      exact congrArg₂ (· * ·) (congrArg₂ (· * ·) a0 a1) a2
    · rw [ite_eq_right (fun e => live (marked.mp e)),dite_eq_right live]
      have keep := paid left right label
      rw [src,dst] at keep
      simpa only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] using keep
  change (((qrimClippedOccurrencesProgram paidP.val).run (layout.2,g.edges)).map val).prod = _
  rw [qrimClippedOccurrencesProgram_run,List.mapIdx_eq_ofFn,List.map_flatten,List.prod_flatten]
  simp only [List.map_ofFn,List.prod_ofFn,Function.comp_apply]
  exact Finset.prod_congr rfl (fun e _ => one e)

/-- The source is a literal retained cap tip. -/
def rimLaneSource : C.RimEdge → C.PrivateColumnSite
  | .inl u => .inl (u,(C.dart u).2)
  | .inr tip => .inl tip

/-- The target is a cap tip, an old column or the paid crossing's own pin. -/
def rimLaneTarget : C.RimEdge → {v // column v = true} ⊕ C.PrivateColumnSite
  | .inl u => .inr (.inl (C.next u,!(C.dart (C.next u)).2))
  | .inr i =>
      if side : column ((g.toMultiGraph valid).dartPair (C.dart i.1)).2 = true
      then .inl ⟨_,side⟩
      else .inr (.inr (⟨C.dart i.1,C.dart_is_active i.1 (Bool.eq_false_of_not_eq_true side)⟩,i.2))

theorem rimLaneSource_placed (e : C.RimEdge) :
    C.placedSharedSite (.inl (.inr (C.rimLaneSource e))) = C.rimLaneGraph.src e := by
  cases e <;> rfl

theorem rimLaneTarget_placed (e : C.RimEdge) :
    C.placedSharedSite (.inl ((C.rimLaneTarget e).map Subtype.val id)) = C.rimLaneGraph.dst e := by
  rcases e with u | i
  · rfl
  · change _ = Sum.inl (C.laneDestination i)
    cases side : column ((g.toMultiGraph valid).dartPair (C.dart i.1)).2 <;>
      simp [rimLaneTarget,laneDestination,placedSharedSite,side]

/-- Every emitted gap and flank reads its actual shared endpoints,
including old target columns visited more than once. -/
theorem actualQrimBase_laneProduct (paidP paidQ : Fin b) (tag : Fin 2)
    (M : Fin b → Matrix X X K) (a : C.SharedSite → X) :
    let w := network (g := g) (domains := domains) input paidP paidQ tag
    let chart := C.numberedQrimNetworkSiteEquiv input component read paidP paidQ tag
    let layout := qrimCouponLayout g.vertices (issued input)
    (((qrimNumberedLaneOccurrencesProgram paidQ.val).run (layout.1,numberedQrimContactRowsProgram.run input)).map
      (MixedCode.binaryValue w.base.vertices b M (a ∘ chart.symm))).prod =
      ∏ e : C.RimEdge, M paidQ (a (.inl (.inr (C.rimLaneSource e))))
        (a (.inl ((C.rimLaneTarget e).map Subtype.val id))) := by
  intro w chart layout
  let slots := C.numberedRimLaneSlots input component
  let rank := List.Nodup.getEquivOfForallMemList slots (C.numberedRimLaneSlots_nodup input component)
    (C.numberedRimLaneSlots_mem input component)
  let readEntry := C.numberedRimLaneEntry input component (Equiv.refl _) Fin.valEmbedding read paidQ.val
  let val := MixedCode.binaryValue w.base.vertices b M (a ∘ chart.symm)
  have exactSlots : slots.map readEntry =
      (qrimNumberedLaneOccurrencesProgram paidQ.val).run (layout.1,numberedQrimContactRowsProgram.run input) :=
    C.numberedRimLaneSlots_entries input component (Equiv.refl _) Fin.valEmbedding read paidQ.val
  have same (e : C.RimEdge) :
      val (readEntry e) =
        M paidQ (a (.inl (.inr (C.rimLaneSource e)))) (a (.inl ((C.rimLaneTarget e).map Subtype.val id))) := by
    let s : C.SharedSite := .inl (.inr (C.rimLaneSource e))
    let t : C.SharedSite := .inl ((C.rimLaneTarget e).map Subtype.val id)
    have src : (chart s).val = (readEntry e).1 := by
      calc
        _ = (C.numberedQrimVertexEquiv (Equiv.refl _) Fin.valEmbedding input component read
            (C.placedSharedSite s)).val :=
          C.numberedQrimSharedSiteEquiv_atPlaced (Equiv.refl _) Fin.valEmbedding input component read s
        _ = _ := by dsimp only [s]; rw [C.rimLaneSource_placed]; rfl
    have dst : (chart t).val = (readEntry e).2.1 := by
      calc
        _ = (C.numberedQrimVertexEquiv (Equiv.refl _) Fin.valEmbedding input component read
            (C.placedSharedSite t)).val :=
          C.numberedQrimSharedSiteEquiv_atPlaced (Equiv.refl _) Fin.valEmbedding input component read t
        _ = _ := by dsimp only [t]; rw [C.rimLaneTarget_placed]; rfl
    have data : ((chart s).val,(chart t).val,paidQ.val) = readEntry e := Prod.ext src (Prod.ext dst rfl)
    exact data ▸ C.shared_read_binary input component read paidP paidQ tag M a s t paidQ
  change (((qrimNumberedLaneOccurrencesProgram paidQ.val).run (layout.1,numberedQrimContactRowsProgram.run input)).map
    val).prod = _
  rw [← exactSlots,List.map_map,← List.ofFn_getElem (xs := slots),List.map_ofFn,List.prod_ofFn]
  exact Fintype.prod_equiv rank _ _ (fun i => same (rank i))

end SymPlGH.TwoSorted.QrimPlacedRows
