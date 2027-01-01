module

public import SymPlGH.Problem.NormalizedMomentBoundary
public import SymPlGH.Problem.TwoSorted.TwoSortedDegreeBoundaryMoments

/-!
# Normalize the actual original degree-moment boundary

The normalized mark words keep the original ordered graph and
ports. The checked denormalization read supplies their exact
nonzero scalar correction.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Classical

variable {F : ExactFieldPresentation} {l r c d n : ℕ} (D : TwinPhaseCompletionData F l r c d)
  {word : Fin n → Bool}

def normalizedLeftLabel : Fin D.completedPresentation.leftFields.length →
    Fin D.normalizedCompletedPresentation.leftFields.length :=
  Fin.cast (D.completed_leftFields_length.trans D.normalizedCompleted_leftFields_length.symm)

def normalizedRightLabel : Fin D.completedPresentation.rightFields.length →
    Fin D.normalizedCompletedPresentation.rightFields.length :=
  Fin.cast (D.completed_rightFields_length.trans D.normalizedCompleted_rightFields_length.symm)

/-- Retable only the placed moment labels, preserving every original
vertex, edge and ordered boundary occurrence. -/
def normalizeBoundary (G : ResidueBoundaryGadget D.completedPalette word) :
    ResidueBoundaryGadget D.normalizedCompletedPalette word :=
  G.retableOnGraph (fun v => (G.input.leftMarks v).map D.normalizedLeftLabel)
    (fun v => (G.input.rightMarks v).map D.normalizedRightLabel) (by
      constructor
      · intro v away
        simpa only [List.map_map,Function.comp_def,normalizedLeftLabel,
          completedPalette,normalizedCompletedPalette,Fin.val_cast] using G.legal.1 v away
      · intro v away
        simpa only [List.map_map,Function.comp_def,normalizedRightLabel,
          completedPalette,normalizedCompletedPalette,Fin.val_cast] using G.legal.2 v away)

/-- Normalizing the boundary of a gadget with unmarked terminals keeps its terminals unmarked. -/
theorem normalizeBoundary_unmarked (G : ResidueBoundaryGadget D.completedPalette word)
    (bare : G.UnmarkedTerminals) : (D.normalizeBoundary G).UnmarkedTerminals := by
  constructor
  · intro v h
    change (G.input.leftMarks v).map D.normalizedLeftLabel = []
    rw [bare.1 v h,List.map_nil]
  · intro v h
    change (G.input.rightMarks v).map D.normalizedRightLabel = []
    rw [bare.2 v h,List.map_nil]

set_option backward.isDefEq.respectTransparency false in
private theorem eq_of_input_ports {G H : ResidueBoundaryGadget D.completedPalette word}
    (input : G.input = H.input) (ports : HEq G.ports H.ports) : G = H := by
  rcases G with ⟨g,gs,gt,go,gl⟩
  rcases H with ⟨h,hs,ht,ho,hl⟩
  cases input
  cases ports
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Denormalizing a normalized boundary recovers it. -/
theorem denormalize_normalizeBoundary (G : ResidueBoundaryGadget D.completedPalette word) :
    D.denormalizeBoundary (D.normalizeBoundary G) = G := by
  rcases G with ⟨⟨graph,left,right⟩,ports,typed,ordered,legal⟩
  have roundtripLeft (v : Fin graph.val.leftVertices) :
      (D.denormalizeBoundary (D.normalizeBoundary
        ⟨⟨graph,left,right⟩,ports,typed,ordered,legal⟩)).input.leftMarks v = left v := by
    unfold denormalizeBoundary normalizeBoundary ResidueBoundaryGadget.retableOnGraph
    simp only [List.map_map]
    calc
      _ = (left v).map id := List.map_congr_left (fun m _ => Fin.ext rfl)
      _ = _ := List.map_id _
  have roundtripRight (v : Fin graph.val.rightVertices) :
      (D.denormalizeBoundary (D.normalizeBoundary
        ⟨⟨graph,left,right⟩,ports,typed,ordered,legal⟩)).input.rightMarks v = right v := by
    unfold denormalizeBoundary normalizeBoundary ResidueBoundaryGadget.retableOnGraph
    simp only [List.map_map]
    calc
      _ = (right v).map id := List.map_congr_left (fun m _ => Fin.ext rfl)
      _ = _ := List.map_id _
  let H := D.denormalizeBoundary (D.normalizeBoundary ⟨⟨graph,left,right⟩,ports,typed,ordered,legal⟩)
  have hl : H.input.leftMarks = left := funext roundtripLeft
  have hr : H.input.rightMarks = right := funext roundtripRight
  exact D.eq_of_input_ports (congrArg₂ (fun a b => FieldedInput.mk graph a b) hl hr) HEq.rfl

/-- The forward normalization uses the same exact correction as
the existing inverse, including at a marked ordered boundary. -/
theorem normalizeBoundary_tensor (G : ResidueBoundaryGadget D.completedPalette word)
    (pins : Fin n → Fin c ⊕ Fin d) :
    (G.tensor pins : F.K) =
      D.boundaryNormalizationFactor (D.normalizeBoundary G) *
        (show F.K from (D.normalizeBoundary G).tensor pins) := by
  have read := congrFun (D.denormalizeBoundary_tensor (D.normalizeBoundary G)) pins
  rw [D.denormalize_normalizeBoundary G] at read
  exact read

/-- On the actual bare graph, normalization changes the existing
private moment labels and retains the original full phase of every pin. -/
theorem tensor_eq_normalizedDegreeBoundary (G : ResidueBoundaryGadget D.bareBoundaryPalette word)
    (pins : Fin n → Fin l ⊕ Fin r) :
    let H := D.normalizeBoundary (D.degreeMomentBoundary G)
    (G.tensor pins : F.K) = D.boundaryPhaseGauge (D.fullBoundaryResidues G) pins *
      (D.boundaryNormalizationFactor H * (show F.K from H.tensor (D.boundaryClass ∘ pins))) := by
  exact (D.tensor_eq_degreeMomentBoundary G pins).trans
    (congrArg (fun v : F.K => D.boundaryPhaseGauge (D.fullBoundaryResidues G) pins * v)
      (D.normalizeBoundary_tensor (D.degreeMomentBoundary G) (D.boundaryClass ∘ pins)))

end SymPlGH.TwoSorted.TwinPhaseCompletionData
