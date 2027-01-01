module

public import SymPlGH.Problem.Actual.ActualCrossCone
public import SymPlGH.Problem.Marked.MarkedBinaryStrip
public import SymPlGH.Problem.Ordered.OrderedMomentSplitRead
public import PlanarHom.FisherTrianglePermutation
public import PlanarHom.PlaneDrawingSelectiveReverse

/-!
# Bare boundaries of actual typed binary gadgets

Number the same cofacial graph by its shores. The original pins and
all edge occurrences are unchanged, and the bare value on the two
prescribed domains is the exact binary table.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement SymPlGH SymPlGH.TypedPendant
open PlanarHom PlanarHom.MultiGraph PlanarHom.TwoTerminal PlanarHom.TypedGadgetAppend
open PlanarHom.PrescribedDomains
open SymPlGH.TwoSorted.TwinPhaseCompletionData (nativeColourTag nativeColourTag_eq_iff)
open scoped Classical BigOperators

def tagSide (s : Fin 2) : Bool := decide (s = 1)

@[simp] theorem boolShoreTag_tagSide (s : Fin 2) : boolShoreTag (tagSide s) = s := by
  fin_cases s <;> rfl

private theorem tagSide_injective : Function.Injective tagSide :=
  fun _ _ h => by simpa only [boolShoreTag_tagSide] using congrArg boolShoreTag h

namespace ActualBipartiteBinary

variable {s t : Fin 2} (A : ActualBipartiteBinary s t)

private def flip (e : Fin A.edges) : Bool :=
  tagSide (extend s t A.privateTag (A.graph.src e))

private def occurrence : ShoreOccurrenceGraph (Bool ⊕ Fin A.privateVertices) (Fin A.edges) where
  graph := A.graph.reverseWhere A.flip
  side := tagSide ∘ extend s t A.privateTag
  sourceLeft e := by
    have cross : tagSide (extend s t A.privateTag (A.graph.src e)) ≠
        tagSide (extend s t A.privateTag (A.graph.dst e)) :=
      fun h => A.cross e (tagSide_injective h)
    cases src : tagSide (extend s t A.privateTag (A.graph.src e)) <;>
      cases dst : tagSide (extend s t A.privateTag (A.graph.dst e)) <;>
      simp_all [flip,MultiGraph.reverseWhere,Function.comp_apply]
  targetRight e := by
    have cross : tagSide (extend s t A.privateTag (A.graph.src e)) ≠
        tagSide (extend s t A.privateTag (A.graph.dst e)) :=
      fun h => A.cross e (tagSide_injective h)
    cases src : tagSide (extend s t A.privateTag (A.graph.src e)) <;>
      cases dst : tagSide (extend s t A.privateTag (A.graph.dst e)) <;>
      simp_all [flip,MultiGraph.reverseWhere,Function.comp_apply]

private def orderedDrawing : OrderedPortDrawing A.occurrence.graph (binaryStripPorts _) := by
  let draw := binaryStripOrderedDrawing (Classical.choice A.plane.exists_stripDrawing)
  let picture : PlaneDrawing A.occurrence.graph := draw.drawing.reorient A.flip (fun _ => rfl) (fun _ => rfl)
  exact ⟨picture,draw.nonnegative,fun e time interior =>
    draw.curves e _ (PlaneDrawing.orientedTime_inside (A.flip e) time interior),draw.axis,draw.order⟩

variable {F : ExactFieldPresentation} {l r c d : ℕ} (D : TwinPhaseCompletionData F l r c d)

end ActualBipartiteBinary
end SymPlGH.TwoSorted
