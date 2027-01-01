module

public import SymPlGH.Problem.Marked.MarkedMirror
public import SymPlGH.Problem.Marked.MarkedOrderedReindex

/-!
# Exact evaluation of a marked mirror

Two coefficient readings compare the same old assignments. The
reflected graph uses the old palette, with each conjugate edge and
mark implemented by its fixed physical replacement.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open scoped Classical BigOperators

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {K : Type} [CommSemiring K] (read opposite : P.field.K →+* K)

namespace MarkedMirrorPlacement

variable (M : MarkedMirrorPlacement R)
  (edge : ∀ x y, read (P.block x y ^ (M.period-1)) = opposite (P.block x y))
  (left : ∀ m x, read (P.leftFields.get (M.leftLabel m) x) = opposite (P.leftFields.get m x))
  (right : ∀ m y, read (P.rightFields.get (M.rightLabel m) y) = opposite (P.rightFields.get m y))

private theorem read_pinnedWord {S A : Type} [DecidableEq S]
    (W : A → S → P.field.K) (flip : A → A) (row : List A) (pin : Option S) (x : S)
    (readFlip : ∀ m x, read (W (flip m) x) = opposite (W m x)) :
    read (pinnedMarkWeight W (row.map flip) pin x) = opposite (pinnedMarkWeight W row pin x) := by
  by_cases allowed : ∀ a ∈ pin, x = a
  · simp only [pinnedMarkWeight,ite_eq_left allowed,map_list_prod,List.map_map]
    congr 1
    apply List.map_congr_left
    intro mark _
    exact readFlip mark x
  · simp only [pinnedMarkWeight,ite_eq_right allowed,map_zero]

include edge left right in
/-- Under `read`, the pinned value of the mirrored input is the image under `opposite` of the
    pinned value of the original input. -/
theorem pinnedValue (G : FieldedInput P)
    (leftPin : Fin G.graph.val.leftVertices → Option (Fin l))
    (rightPin : Fin G.graph.val.rightVertices → Option (Fin r)) :
    read ((M.input G).pinnedValue leftPin rightPin) = opposite (G.pinnedValue leftPin rightPin) := by
  have replicated := weightedEdgeTableValue_replicateEdgeOccurrences G.graph (fun _ => M.period-1) P.block
    (fun i => pinnedMarkWeight P.leftFields.get ((G.leftMarks i).map M.leftLabel) (leftPin i))
    (fun j => pinnedMarkWeight P.rightFields.get ((G.rightMarks j).map M.rightLabel) (rightPin j))
  change read (weightedEdgeTableValue (G.graph.replicateEdgeOccurrences (fun _ => M.period-1)).val
    (Classical.choose (G.graph.replicateEdgeOccurrences (fun _ => M.period-1)).property)
    (fun _ => P.block)
    (fun v => pinnedMarkWeight P.leftFields.get ((G.leftMarks v).map M.leftLabel) (leftPin v))
    (fun v => pinnedMarkWeight P.rightFields.get ((G.rightMarks v).map M.rightLabel) (rightPin v))) = _
  refine (congrArg read replicated).trans ?_
  simp only [FieldedInput.pinnedValue,weightedEdgeTableValue,map_sum,map_mul,map_prod,edge,
    read_pinnedWord read opposite _ M.leftLabel _ _ _ left,
    read_pinnedWord read opposite _ M.rightLabel _ _ _ right]

end MarkedMirrorPlacement

namespace ResidueBoundaryGadget

variable {n : ℕ} {word : Fin n → Bool} (G : ResidueBoundaryGadget R word)
  (M : MarkedMirrorPlacement R)
  (edge : ∀ x y, read (P.block x y ^ (M.period-1)) = opposite (P.block x y))
  (left : ∀ m x, read (P.leftFields.get (M.leftLabel m) x) = opposite (P.leftFields.get m x))
  (right : ∀ m y, read (P.rightFields.get (M.rightLabel m) y) = opposite (P.rightFields.get m y))

include edge left right in
/-- The native mirror reads the conjugate interpretation at the
reversed pins, over any common exact or complex target. -/
theorem mirrorMarked_tensor (pins : Fin n → Fin l ⊕ Fin r) :
    read ((G.mirrorMarked M).tensor pins) = opposite (G.tensor (pins ∘ Fin.rev)) := by
  have fits : (∀ i, shoreSide (pins i) = (word ∘ Fin.rev) i) ↔
      ∀ i, shoreSide ((pins ∘ Fin.rev) i) = word i := by
    constructor <;> intro h i <;>
      simpa only [Function.comp_apply,Fin.rev_rev] using h i.rev
  have transported (v : ShoreVertices G.input.graph.val) :
      portState (reversePorts G.ports) pins v = portState G.ports (pins ∘ Fin.rev) v :=
    portState_reindexPorts G.ports Fin.revPerm pins v
  by_cases typed : ∀ i, shoreSide ((pins ∘ Fin.rev) i) = word i
  · simp only [tensor,ite_eq_left typed,ite_eq_left (fits.mpr typed),mirrorMarked]
    change read ((M.input G.input).pinnedValue
      (fun v : Fin G.input.graph.val.leftVertices => (portState (reversePorts G.ports) pins (.inl v)).bind leftState)
      (fun v : Fin G.input.graph.val.rightVertices => (portState (reversePorts G.ports) pins (.inr v)).bind rightState)) = _
    simp only [transported]
    exact M.pinnedValue read opposite edge left right G.input _ _
  · simp only [tensor,ite_eq_right typed,ite_eq_right (mt fits.mp typed),map_zero]

end ResidueBoundaryGadget
end SymPlGH.TwoSorted
