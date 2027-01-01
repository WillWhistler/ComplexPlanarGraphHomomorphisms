/-
Adapted from `undec-formal/Undec/Core/Holant/Source/PermutationIndexedContractionAdvance.lean`,
commit `360b06e0919b7e9a910fdee5caebb34b2a02ad22`.
Changes: namespaces `Undec.Core.Holant.Source` to `SymPlGH.Source`; module-system wrappers removed; imports resolved to SymPlGH modules.
Use in the proof of record: Lemma 17.26:
contraction of a spanning tree per component and the noncrossing cap order.
-/

module

public import SymPlGH.Source.Permutation.PermutationIndexedContractionPrefix
public import SymPlGH.Source.Permutation.PermutationContractionLabelBridge

/-!
# Advancing an indexed rank-certified edge contraction

The static selected edge is located in the current survivor carrier.
Its endpoints remain paired and are in distinct current rotation
classes by the processed-edge rank invariant.
-/

@[expose] public section

namespace SymPlGH.Source

open Permutation
open scoped Classical

universe u v w

variable {edge : Type v} {vertex : Type w}
variable {before : FiniteContractionState.{u}}
variable {data : IndexedContractionData before edge vertex}
variable {processed : Finset edge}

namespace IndexedContractionPrefix

/-- The first physical dart of an unprocessed selected edge in the
current survivor carrier. -/
noncomputable def selectedStart
    (stage : IndexedContractionPrefix before data processed)
    (chosen : edge) (hnew : chosen ∉ processed) : stage.state.carrier :=
  stage.origin.symm
    (remainingEdgeStart data.start data.finish data.signedInjective
      processed chosen hnew)

/-- The paired second dart of an unprocessed selected edge. -/
noncomputable def selectedFinish
    (stage : IndexedContractionPrefix before data processed)
    (chosen : edge) (hnew : chosen ∉ processed) : stage.state.carrier :=
  stage.origin.symm
    (remainingEdgeFinish data.start data.finish data.signedInjective
      processed chosen hnew)

/-- The selected start dart has the edge's start as origin. -/
theorem selectedStart_origin
    (stage : IndexedContractionPrefix before data processed)
    (chosen : edge) (hnew : chosen ∉ processed) :
    (stage.origin (stage.selectedStart chosen hnew)).val =
      data.start chosen := by
  simp [selectedStart, remainingEdgeStart]

/-- The selected finish dart has the edge's finish as origin. -/
theorem selectedFinish_origin
    (stage : IndexedContractionPrefix before data processed)
    (chosen : edge) (hnew : chosen ∉ processed) :
    (stage.origin (stage.selectedFinish chosen hnew)).val =
      data.finish chosen := by
  simp [selectedFinish, remainingEdgeFinish]

/-- The selected start and finish darts differ. -/
theorem selectedStart_ne_finish
    (stage : IndexedContractionPrefix before data processed)
    (chosen : edge) (hnew : chosen ∉ processed) :
    stage.selectedStart chosen hnew ≠
      stage.selectedFinish chosen hnew := by
  intro heq
  have h := congrArg stage.origin heq
  have h' :
      remainingEdgeStart data.start data.finish data.signedInjective
          processed chosen hnew =
        remainingEdgeFinish data.start data.finish data.signedInjective
          processed chosen hnew := by
    simpa [selectedStart, selectedFinish] using h
  exact (remainingEdgeStart_ne_finish data.start data.finish
    data.signedInjective processed chosen hnew) h'

/-- The selected start and finish darts are paired. -/
theorem selected_paired
    (stage : IndexedContractionPrefix before data processed)
    (chosen : edge) (hnew : chosen ∉ processed) :
    stage.state.system.right (stage.selectedStart chosen hnew) =
      stage.selectedFinish chosen hnew := by
  apply stage.origin.injective
  apply Subtype.ext
  rw [stage.rightCommutes,
    stage.selectedStart_origin,
    data.paired,
    stage.selectedFinish_origin]

/-- If the chosen edge has maximal child rank among the processed ones, its two darts lie at
    different vertices. -/
theorem selected_nonloop
    (stage : IndexedContractionPrefix before data processed)
    (chosen : edge) (hnew : chosen ∉ processed)
    (hordered : ∀ previous ∈ processed,
      data.rank (data.child previous) ≤ data.rank (data.child chosen)) :
    ¬ stage.state.system.left.SameCycle
      (stage.selectedStart chosen hnew)
      (stage.selectedFinish chosen hnew) := by
  intro hcycle
  have hpath := (stage.classes
    (stage.selectedStart chosen hnew)
    (stage.selectedFinish chosen hnew)).mp hcycle
  rw [stage.selectedStart_origin,
    stage.selectedFinish_origin,
    data.startLabel, data.finishLabel] at hpath
  exact (processedIndexedEdgeStep_next_not_connected
    processed data.child data.parent data.childInjective data.rank
    (fun previous _ => data.rankDescent previous)
    chosen hnew hordered (data.rankDescent chosen)) hpath

/-- A fresh selected edge is still within the source-paid edge-count
budget; no separate positive-count premise is needed by the trace. -/
theorem edgeCount_pos_of_unprocessed
    [Fintype edge]
    (stage : IndexedContractionPrefix before data processed)
    (chosen : edge) (hnew : chosen ∉ processed) :
    0 < stage.state.edgeCount := by
  have hproper : processed ≠ (Finset.univ : Finset edge) := by
    intro heq
    exact hnew (heq.symm ▸ Finset.mem_univ chosen)
  have hcard := Finset.card_lt_card
    (Finset.ssubset_univ_iff.mpr hproper)
  rw [Finset.card_univ] at hcard
  have hbound : Fintype.card edge ≤ before.edgeCount := by
    simpa only [Nat.card_eq_fintype_card] using data.edgeCountBound
  have hcount := stage.edgeCount
  omega

end IndexedContractionPrefix
end SymPlGH.Source
