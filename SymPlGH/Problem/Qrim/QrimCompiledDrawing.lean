module

public import SymPlGH.Problem.Qrim.QrimPhysicalClippedEdges
public import SymPlGH.Problem.Qrim.QrimPhysicalLaneEdges
public import SymPlGH.Problem.Qrim.QrimPhysicalCouponEdges
public import SymPlGH.Problem.Qrim.QrimNumberedNetworkValid
public import SymPlGH.Problem.SingleTemplateCompilerLayout

/-!
# The issued paid Q-rim query is the already drawn graph

The old clipped, measured rim and crossing edge occurrences all
use the same vertex chart. The fixed-template compiler gives the
final indices, with no identification of repeated numeric rows.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.QrimPlacedRows

open PlanarHom PlanarHom.Complexity PlanarHom.FixedGadgetNetwork PlanarHom.MultiGraph
open PlanarHom.MultiGraph.PlaneDrawing SymPlGH.Complexity.Structured Kasteleyn
open scoped Classical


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

private abbrev FullEdge (h : ℕ) :=
  (C.ClippedPiece ⊕ (QrimReturnDart C.activeReturns × QrimCrossingEdge h)) ⊕ C.RimEdge

private abbrev BaseEdge := C.ClippedPiece ⊕ C.RimEdge

private def splitFullEdge (h : ℕ) :
    C.FullEdge h ≃ C.BaseEdge ⊕ (QrimReturnDart C.activeReturns × QrimCrossingEdge h) where
  toFun
    | .inl (.inl old) => .inl (.inl old)
    | .inl (.inr gate) => .inr gate
    | .inr lane => .inl (.inr lane)
  invFun
    | .inl (.inl old) => .inl (.inl old)
    | .inl (.inr lane) => .inr lane
    | .inr gate => .inl (.inr gate)
  left_inv := by rintro ((old | gate) | lane) <;> rfl
  right_inv := by rintro ((old | lane) | gate) <;> rfl

private def baseEdgeSlots : List C.BaseEdge :=
  (C.clippedPieceSlots (List.finRange g.edges.length)).map Sum.inl ++
    (C.numberedRimLaneSlots input component).map Sum.inr

private theorem baseEdgeSlots_nodup : (C.baseEdgeSlots input component).Nodup := by
  rw [baseEdgeSlots,List.nodup_append]
  refine ⟨(C.clippedPieceSlots_nodup _ (List.nodup_finRange _)).map Sum.inl_injective,
    (C.numberedRimLaneSlots_nodup input component).map Sum.inr_injective,?_⟩
  intro e one f two same
  obtain ⟨old,_,rfl⟩ := List.mem_map.mp one
  obtain ⟨lane,_,rfl⟩ := List.mem_map.mp two
  cases same

private theorem baseEdgeSlots_mem (e : C.BaseEdge) : e ∈ C.baseEdgeSlots input component := by
  rcases e with p | e
  · exact List.mem_append_left _
      (List.mem_map.mpr ⟨p,C.clippedPieceSlots_mem _ List.mem_finRange p,rfl⟩)
  · exact List.mem_append_right _
      (List.mem_map.mpr ⟨e,C.numberedRimLaneSlots_mem input component e,rfl⟩)

private def baseEdgeEntry (paidP paidQ : ℕ) : C.BaseEdge → QrimBinaryOccurrence :=
  Sum.elim (C.clippedPieceEntry input component read paidP)
    (C.numberedRimLaneEntry input component (Equiv.refl _) Fin.valEmbedding read paidQ)

abbrev QrimCompiledDrawing.issued := numberedQrimVerticesProgram.run (numberedQrimContactRowsProgram.run input)
open QrimCompiledDrawing
abbrev QrimCompiledDrawing.topology (paidP paidQ : ℕ) (tag : Fin 2) :=
  (numberedQrimNetworkProgram paidP paidQ tag domains).run (g,numberedQrimContactRowsProgram.run input)

private theorem baseEdgeSlots_entries (paidP paidQ : ℕ) (tag : Fin 2) :
    (C.baseEdgeSlots input component).map (C.baseEdgeEntry input component read paidP paidQ) =
      (topology (g := g) (domains := domains) input paidP paidQ tag).base.edges := by
  simp only [topology,numberedQrimNetworkProgram_run,qrimCouponLayoutProgram_run,
    baseEdgeSlots,baseEdgeEntry,List.map_append,List.map_map]
  exact congrArg₂ List.append
    (C.clippedPieceSlots_entries input component read paidP)
    (C.numberedRimLaneSlots_entries input component (Equiv.refl _) Fin.valEmbedding read paidQ)

include read in
theorem actualNetwork_valid (cross maskP maskQ paidP : Fin b) (tag : Fin 2) (h : ℕ) :
    (topology (g := g) (domains := domains) input paidP.val maskQ.val tag).Valid
      [qrimCrossingTemplate cross maskP maskQ tag h domains] b (domains+2) := by
  apply numberedQrimNetworkProgram_valid
  · exact valid
  · intro row present p occurrence side
    obtain ⟨v,rfl⟩ := (C.numberedQrimContacts_atOccurrence
      Fin.valEmbedding Fin.valEmbedding input component read p).mp (List.mem_flatMap.mpr ⟨row,present,occurrence⟩)
    exact ((g.toMultiGraph valid).dartPair (C.dart v)).2.isLt

private theorem actualNetwork_vertices (paidP paidQ : ℕ) (tag : Fin 2) :
    (topology (g := g) (domains := domains) input paidP paidQ tag).base.vertices =
      g.vertices + (issued input).2.length + 4 * (issued input).1.2.length := by
  rw [topology,numberedQrimNetworkProgram_run]

theorem actualNetwork_gates (paidP paidQ : ℕ) (tag : Fin 2) :
    (topology (g := g) (domains := domains) input paidP paidQ tag).gates =
      (issued input).1.1.map (fun dart =>
        (0,(qrimNumberedCrossingPortsProgram.run (qrimCouponLayout g.vertices (issued input),dart)))) := by
  simp only [topology,numberedQrimNetworkProgram_run,qrimCouponLayoutProgram_run,
    qrimNumberedCrossingRosterProgram_run,List.map_map]
  rfl

include read

/-- The compiled network has the full physical drawing at its
literal endpoint labels, including both paid copies of every
retained return occurrence. -/
theorem actualQrimCompile_incidence (cross maskP maskQ paidP : Fin b) (tag : Fin 2) (h : ℕ) :
    let w := topology (g := g) (domains := domains) input paidP.val maskQ.val tag
    let T := qrimCrossingTemplate cross maskP maskQ tag h domains
    ∃ fit : (compile [T] w).Valid b (domains+2),
      Nonempty (IncidenceEquiv (C.fullPaidRimGraph h) ((compile [T] w).toMultiGraph fit)) := by
  intro w T
  have typed : w.Valid [T] b (domains+2) :=
    C.actualNetwork_valid input component read cross maskP maskQ paidP tag h
  have fit := compile_valid [T] typed.2.1 w.base w.gates typed.1 le_rfl typed.2.2
  let only (a : Gate) (has : a ∈ w.gates) : a.1 = 0 := Nat.lt_one_iff.mp (typed.2.2 a has).1
  have baseVertices := actualNetwork_vertices (g := g) (domains := domains) input paidP.val maskQ.val tag
  have gatesWritten := actualNetwork_gates (g := g) (domains := domains) input paidP.val maskQ.val tag
  have gates : w.gates.length = (issued input).1.1.length :=
    (congrArg List.length gatesWritten).trans (List.length_map _)
  have vertices := compile_singleton_vertices T w only
  let chart := C.numberedQrimVertexEquiv (Equiv.refl _) Fin.valEmbedding input component read
  have all_vertices : (compile [T] w).vertices =
      g.vertices + (issued input).2.length + 4 * (issued input).1.2.length + (issued input).1.1.length * 4 := by
    rw [vertices,baseVertices,gates]
    rfl
  let vertex := chart.trans (finCongr all_vertices.symm)
  let gateRank := (C.numberedQrimDartRank input Fin.valEmbedding Fin.valEmbedding component read).trans
    (finCongr gates.symm)
  let localRank := qrimTemplateEdgeNumber cross maskP maskQ tag h domains
  let base := List.Nodup.getEquivOfForallMemList (C.baseEdgeSlots input component)
    (C.baseEdgeSlots_nodup input component) (C.baseEdgeSlots_mem input component)
  have listed := C.baseEdgeSlots_entries input component read paidP.val maskQ.val tag
  have baseLength : (C.baseEdgeSlots input component).length = w.base.edges.length := by
    simpa only [List.length_map] using congrArg List.length listed
  let baseRank := base.symm.trans (finCongr baseLength)
  let block := baseRank.sumCongr (gateRank.prodCongr localRank)
  let edge := ((C.splitFullEdge h).trans block).trans (compileEdgeNumber T w only)
  have atBase (e : C.BaseEdge) :
      w.base.edges[(baseRank e).val] = C.baseEdgeEntry input component read paidP.val maskQ.val e := by
    have same := congrArg (fun xs => xs[(baseRank e).val]?) listed
    have fits : (baseRank e).val < (C.baseEdgeSlots input component).length := (base.symm e).isLt
    rw [List.getElem?_map,List.getElem?_eq_getElem fits,List.getElem?_eq_getElem (baseRank e).isLt,
      Option.map_some] at same
    exact (Option.some.inj same).symm.trans (congrArg (C.baseEdgeEntry input component read paidP.val maskQ.val)
      (base.apply_symm_apply e))
  have atGate (d : QrimReturnDart C.activeReturns) :
      w.gates[(gateRank d).val].2 = qrimNumberedCrossingPortsProgram.run
        (qrimCouponLayout g.vertices (issued input),bodyPortNumber Fin.valEmbedding d.val) := by
    have visible := (C.numberedQrimVertices_dart_read input Fin.valEmbedding Fin.valEmbedding component read _).mpr ⟨d,
        rfl⟩
    have look := List.getElem?_idxOf visible
    have same := congrArg (fun xs => xs[(gateRank d).val]?) gatesWritten
    change (issued input).1.1[(gateRank d).val]? = _ at look
    rw [List.getElem?_eq_getElem (gateRank d).isLt,List.getElem?_map,look,Option.map_some] at same
    exact congrArg Prod.snd (Option.some.inj same)
  have remap (d : QrimReturnDart C.activeReturns) (v : QrimCrossingVertex) :
      remapVertex T (w.base.vertices + (gateRank d).val * T.privateCount) w.gates[(gateRank d).val].2
        (qrimTemplateVertexNumber v).val = (vertex (C.crossingVertex d v)).val := by
    rw [atGate,baseVertices]
    change remapVertex T
      (g.vertices + (issued input).2.length + 4 * (issued input).1.2.length +
        (issued input).1.1.idxOf (bodyPortNumber Fin.valEmbedding d.val) * 4) _ _ =
      (chart (C.crossingVertex d v)).val
    rw [Nat.mul_comm ((issued input).1.1.idxOf _)]
    exact C.numberedQrimVertexEquiv_remapCrossing (Equiv.refl _) Fin.valEmbedding input component read
      cross maskP maskQ tag h domains d v
  have atEdge (e : C.FullEdge h) :
      ((compile [T] w).edges[(edge e).val].1,(compile [T] w).edges[(edge e).val].2.1) =
      ((vertex ((C.fullPaidRimGraph h).src e)).val,(vertex ((C.fullPaidRimGraph h).dst e)).val) := by
    change ((compile [T] w).edges[(compileEdgeNumber T w only (block (C.splitFullEdge h e))).val].1,
      (compile [T] w).edges[(compileEdgeNumber T w only (block (C.splitFullEdge h e))).val].2.1) = _
    rw [compileEdgeNumber_word]
    rcases e with (old | ⟨d,k⟩) | lane
    · change (w.base.edges[(baseRank (.inl old)).val].1,w.base.edges[(baseRank (.inl old)).val].2.1) = _
      rw [atBase]
      rfl
    · change (((remapEdge T (w.base.vertices + (gateRank d).val * T.privateCount) w.gates[(gateRank d).val].2
          T.edges[(localRank k).val]).1),
        ((remapEdge T (w.base.vertices + (gateRank d).val * T.privateCount) w.gates[(gateRank d).val].2
          T.edges[(localRank k).val]).2.1)) = _
      rw [qrimTemplateEdgeNumber_at]
      exact Prod.ext (remap d ((qrimCrossingGraph h).src k)) (remap d ((qrimCrossingGraph h).dst k))
    · change (w.base.edges[(baseRank (.inr lane)).val].1,w.base.edges[(baseRank (.inr lane)).val].2.1) = _
      rw [atBase]
      rfl
  exact ⟨fit,⟨⟨vertex,edge,fun e => Fin.ext (congrArg Prod.fst (atEdge e)),
    fun e => Fin.ext (congrArg Prod.snd (atEdge e))⟩⟩⟩

/-- Planarity attaches to the actual encoded query for the measured
input chart, with validity proved from the same contact read. -/
theorem actualQrimCompile_planar (cross maskP maskQ paidP : Fin b) (tag : Fin 2) (h : ℕ) :
    (compile [qrimCrossingTemplate cross maskP maskQ tag h domains]
      (topology (g := g) (domains := domains) input paidP.val maskQ.val tag)).PlanarValid b (domains+2) := by
  obtain ⟨fit,⟨equiv⟩⟩ := C.actualQrimCompile_incidence input component read cross maskP maskQ paidP tag h
  obtain ⟨drawing,_,_,_,_,_⟩ := C.exists_fullPaidRimDrawing h
  exact (MixedCode.planarValid_iff _ fit).mpr ⟨drawing.transport equiv⟩

end SymPlGH.TwoSorted.QrimPlacedRows

namespace SymPlGH.TwoSorted

open PlanarHom PlanarHom.Complexity PlanarHom.MultiGraph SymPlGH.Complexity.Structured

/-- A legal original connected input and its literal row/column
marks give a legal planar query on the costed compiler's output. -/
theorem numberedPaidQrimQueryProgram_planar {b domains : ℕ} (g : MixedCode)
    (plane : g.PlanarValid b (domains+2))
    (connected : (GraphComponentCode.support g).Connected) (edgeful : 0 < g.edges.length)
    (cross maskP maskQ paidP : Fin b) (tag : Fin 2) (h returnLabel : ℕ) (sides : List Bool)
    (rowEdge : ∀ e ∈ qrimMixedReturnOccurrences returnLabel g,
      sides.getD ((g.toMultiGraph plane.1).src e).val false = false ∧
        sides.getD ((g.toMultiGraph plane.1).dst e).val false = false)
    (crossEdge : ∀ e ∉ qrimMixedReturnOccurrences returnLabel g,
      (sides.getD ((g.toMultiGraph plane.1).src e).val false = false ∧
        sides.getD ((g.toMultiGraph plane.1).dst e).val false = true) ∨
      (sides.getD ((g.toMultiGraph plane.1).src e).val false = true ∧
        sides.getD ((g.toMultiGraph plane.1).dst e).val false = false)) :
    ((numberedPaidQrimQueryProgram cross maskP maskQ paidP tag h domains returnLabel).run
      (g,sides)).PlanarValid b (domains+2) := by
  rw [numberedPaidQrimQueryProgram_run]
  obtain ⟨D,A,C,_,component,read⟩ := exists_numberedQrimDrawing_ofMixedCode g plane connected edgeful
    returnLabel sides h rowEdge crossEdge
  exact C.actualQrimCompile_planar _ component read cross maskP maskQ paidP tag h

end SymPlGH.TwoSorted
