module

public import SymPlGH.Paper.Witnesses.OrdinaryEulerQueryProgramRaw

/-!
# The list pipeline computes the leafed query

On the record of an even pinned plane input `J` the list pipeline `rawQueryRecord` gives the graph
code of the bipartite double of the leafed query `J.leafQuery`, the pinned vertices in the order
of the prescribed face, and the pins (`rawQueryRecord_eq`). The rows of the centred black faces are
the rows of the paid replacement, the emitted occurrences with their copies are the edges of the
sorted query, and the leaf counts agree vertex by vertex.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement SymPlGH.ProjectingSpider SymPlGH.TwoSorted
open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn PlanarHom.PlanarityLRRealization
open SymPlGH.Bridge.RotationWheel.MeasuredPlaneDrawing
open SymPlGH.Algorithm.Pfaffian SymPlGH.Source SymPlGH.Record

/-! ### Counting on lists -/

theorem card_filter_finRange {n : ℕ} (q : Fin n → Bool) :
    ((Finset.univ : Finset (Fin n)).filter fun e => q e = true).card =
        ((List.finRange n).filter q).length := by
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _), List.toFinset_filter,
    List.toFinset_finRange]

theorem card_filter_get {α : Type*} (p : α → Bool) (l : List α) :
    ((Finset.univ : Finset (Fin l.length)).filter fun e => p (l.get e) = true).card =
        (l.filter p).length := by
  rw [card_filter_finRange (fun e => p (l.get e))]
  have hl : l = (List.finRange l.length).map l.get := by rw [← List.ofFn_eq_map, List.ofFn_get]
  conv_rhs => rw [hl]
  rw [List.filter_map, List.length_map]
  rfl

theorem leftDegreeN_eq (Q : SymPlGH.TwoSorted.GraphCode) (v : ℕ) :
    QueryRaw.leftDegreeN Q v = if h : v < Q.leftVertices then leftDegree Q ⟨v, h⟩ else 0 := by
  unfold QueryRaw.leftDegreeN leftDegree
  split_ifs with h
  · rw [← card_filter_get (fun e => decide (e.1 = v)) Q.edges]
    simp
  · rfl

/-! ### The replicated occurrences -/

theorem replicate_emitted (period : ℕ) (out : ReverseFaceEmitterOutput)
    (plane : ∃ h : (reverseFaceEmittedCode out).Valid,
        ((reverseFaceEmittedCode out).toGraph h).IsPlane)
    (hlen : (reverseFaceEmittedFlags out).length = (reverseFaceEmittedCode out).edges.length) :
    (FlaggedPlaneInput.replicateEdges ⟨(⟨reverseFaceEmittedCode out, plane⟩,
        reverseFaceEmittedFlags out), hlen⟩
      1 (period - 1)).val =
      ⟨out.1.1, out.1.2, (out.2.1.map fun ef => List.replicate
          (if ef.2 then period - 1 else 1) ef.1).flatten⟩ := by
  simp only [FlaggedPlaneInput.replicateEdges, PlaneInput.replicateEdgeOccurrences,
    GraphCode.replicateEdgeOccurrences]
  congr 2
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [FlaggedPlaneInput.flag, List.get_eq_getElem]

namespace PinnedFaceInput

variable {q : ℕ} (J : PinnedFaceInput q) (period T₂ : ℕ)

theorem graphOf_pathsData : QueryRaw.graphOf J.pathsData = J.graph := by
  unfold QueryRaw.graphOf PinnedFaceInput.pathsData
  cases hJ : J.graph with
  | mk n es => simp [GraphCode.toPlanarHomMixedCode, List.map_map, Function.comp_def]

theorem emitterInput_pathsData (even : ∀ v, Even
    ((codeGraph J.graph J.valid).selectedDegree Finset.univ v)) :
    letI := J.roots even
    QueryRaw.emitterInput J.pathsData =
      paidRows J.rotation (centralBlack J.rotation J.face) (J.centralBlack_faceRotation even)
        (centralDisplacedBlackOrbit J.rotation (checkerboard_succeeds_of_even J even) J.face)
        (centralVisitEdgeEquiv J.rotation (checkerboard_succeeds_of_even J even) J.face)
            noSigns := by
  have hd : rawDartNumber (J.face.1.val, J.face.2) = (rowsDartNumber J.rotation J.face).val := by
    rw [rowsDartNumber_val]; rfl
  unfold QueryRaw.emitterInput
  rw [graphOf_pathsData]
  change centralRowsProgram.run (J.graph.vertices,
      ((J.graph.edges, []), rawRowsTables (rawRows J.rotation)),
    rawDartNumber (J.face.1.val, J.face.2)) = _
  rw [rawRowsTables_eq, hd, centralRowsProgram_atVisits J.rotation
      (checkerboard_succeeds_of_even J even) J.face []]
  rfl

theorem sorted_pathsData (even : ∀ v, Even
    ((codeGraph J.graph J.valid).selectedDegree Finset.univ v)) :
    QueryRaw.sorted period J.pathsData = (J.queryJ even period).val := by
  unfold QueryRaw.sorted QueryRaw.emitted
  rw [emitterInput_pathsData J even]
  exact (replicate_emitted period _ _ _).symm

theorem degreeN_eq (v : Fin J.graph.vertices) :
    QueryRaw.degreeN J.graph v.val = (J.graph.toGraph J.valid).degree v := by
  unfold QueryRaw.degreeN PlanarCounting.Statement.MultiGraph.degree
  rw [← card_filter_get (fun e => decide (e.1 = v.val)) J.graph.edges,
    ← card_filter_get (fun e => decide (e.2 = v.val)) J.graph.edges]
  congr 1 <;> congr 1 <;> ext e <;>
    simp [PlanarCounting.Statement.GraphCode.toGraph, Fin.ext_iff, List.get_eq_getElem]

theorem contains_pins_iff (v : Fin J.graph.vertices) :
    ((J.pathsData.2.map Prod.fst).contains v.val = true) ↔ (J.pinOf v).isSome := by
  simp [PinnedFaceInput.pathsData, PinnedFaceInput.pinPairs, PinnedFaceInput.pinOf,
      List.find?_isSome,
    Fin.ext_iff]

theorem leafCountN_pathsData (even : ∀ v, Even
    ((codeGraph J.graph J.valid).selectedDegree Finset.univ v))
    (v : ℕ) : QueryRaw.leafCountN period T₂ J.pathsData v = J.leafCount even period T₂ v := by
  have hd : QueryRaw.leftDegreeN (QueryRaw.sorted period J.pathsData) v =
      J.queryDegree even period v := by
    rw [sorted_pathsData J period even, leftDegreeN_eq]; rfl
  unfold QueryRaw.leafCountN PinnedFaceInput.leafCount
  rw [hd, graphOf_pathsData]
  by_cases hv : v < J.graph.vertices
  · simp only [hv, ↓reduceDIte, ite_true]
    have hc := contains_pins_iff J ⟨v, hv⟩
    by_cases hs : (J.pinOf ⟨v, hv⟩).isSome
    · simp only [hs, ite_true, hc.mpr hs]
    · have : ¬ ((J.pathsData.2.map Prod.fst).contains v = true) := fun h => hs (hc.mp h)
      simp only [this, hs, Bool.false_eq_true, ite_false]
      rw [show QueryRaw.degreeN J.graph v = _ from degreeN_eq J ⟨v, hv⟩]
  · simp only [hv, ↓reduceDIte, ite_false]

theorem leafQuery_pathsData (even : ∀ v, Even
    ((codeGraph J.graph J.valid).selectedDegree Finset.univ v)) :
    QueryRaw.leafQuery period T₂ J.pathsData = J.leafQuery even period T₂ := by
  unfold QueryRaw.leafQuery
  rw [sorted_pathsData J period even]
  exact congrArg (Leaves.addLeaves _) (funext fun v => leafCountN_pathsData J period T₂ even v)

theorem ports_pathsData :
    QueryRaw.ports J.pathsData = List.ofFn fun j : Fin J.sortedPins.length => (J.pinAt j).val := by
  unfold QueryRaw.ports
  rw [visits_map_fst]
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_ofFn, PinnedFaceInput.pinAt]
  rw [List.getD_eq_getElem _ _ (by simpa using h1)]

/-- **The list pipeline on an even pinned plane input** gives the graph code of the bipartite
double of its leafed query, the pinned vertices in the order of the prescribed face, and its
pins. -/
theorem rawQueryRecord_eq (even : ∀ v, Even
    ((codeGraph J.graph J.valid).selectedDegree Finset.univ v)) :
    rawQueryRecord period T₂ J.pathsData =
      (Double.code (J.leafQuery even period T₂),
          (List.ofFn fun j : Fin J.sortedPins.length => (J.pinAt j).val,
        J.pins.map fun p => (p.1.val, p.2.val))) := by
  unfold rawQueryRecord
  rw [leafQuery_pathsData J period T₂ even, ports_pathsData]
  rfl

end PinnedFaceInput

namespace PinnedFaceInput

variable {q : ℕ} (J : PinnedFaceInput q)

/-- On an even pinned plane input the emitter of the pipeline is the paid emitter: its ledger is
the ledger of the paid replacement. -/
theorem emitted_pathsData (even : ∀ v, Even
    ((codeGraph J.graph J.valid).selectedDegree Finset.univ v)) :
    letI := J.roots even
    QueryRaw.emitted J.pathsData =
      paidOut J.rotation (centralBlack J.rotation J.face) (J.centralBlack_faceRotation even)
        (centralDisplacedBlackOrbit J.rotation (checkerboard_succeeds_of_even J even) J.face)
        (centralVisitEdgeEquiv J.rotation (checkerboard_succeeds_of_even J even) J.face)
            noSigns := by
  unfold QueryRaw.emitted
  rw [emitterInput_pathsData J even]

end PinnedFaceInput

end SymPlGH.Paper.Witnesses
