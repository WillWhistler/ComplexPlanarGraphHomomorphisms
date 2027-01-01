module

public import SymPlGH.Problem.PhysicalOppositeDiamond
public import PlanarHom.TypedMixedPhysicalAvailabilityGram
public import PlanarHom.TwoTerminalParallelStrip
public import PlanarHom.PlaneDrawingSelectiveReverse

/-!
# The two-pole plane bridge

The private vertices numbered zero and one are the two poles.
Vertices two and three are the two marked row vertices. The two
exposed row vertices remain the ordered terminals. Reversing
individual edges puts every occurrence in row-to-pole order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom PlanarHom.TwoTerminal PlanarHom.TypedBipartiteContext

/-- In the geometric diamond, the poles are the chord endpoints. -/
def poleChord : TwoTerminal (Fin 1 ⊕ Fin 1) (Fin 2 ⊕ Fin 2) :=
  crossGramPath.parallel crossGramPath

def polePrivateEquiv : (Bool ⊕ (Fin 1 ⊕ Fin 1)) ≃ Fin 4 :=
  (Equiv.sumCongr finTwoEquiv.symm finSumFinEquiv).trans finSumFinEquiv

theorem oppositeDiamondCopies_two (i : Fin 4) : oppositeDiamondCopies 2 i = 1 := by
  fin_cases i <;> rfl

def poleArmEquiv : (Σ i : Fin 4, Fin (oppositeDiamondCopies 2 i)) ≃ Fin 4 where
  toFun p := p.1
  invFun i := ⟨i, (finCongr (oppositeDiamondCopies_two i)).symm 0⟩
  left_inv p := by
    obtain ⟨i, j⟩ := p
    have equal : (finCongr (oppositeDiamondCopies_two i)).symm 0 = j :=
      (finCongr (oppositeDiamondCopies_two i)).injective (Subsingleton.elim _ _)
    change (⟨i, (finCongr (oppositeDiamondCopies_two i)).symm 0⟩ :
      Σ i : Fin 4, Fin (oppositeDiamondCopies 2 i)) = ⟨i, j⟩
    rw [equal]
  right_inv _ := rfl

def poleEdgeEquiv : OppositeDiamondEdges 2 (Fin 2 ⊕ Fin 2) ≃ Fin 8 :=
  (Equiv.sumCongr poleArmEquiv finSumFinEquiv).trans finSumFinEquiv

def poleReverse : OppositeDiamondEdges 2 (Fin 2 ⊕ Fin 2) → Bool
  | .inl _ => true
  | .inr (.inl edge) => !finTwoEquiv edge
  | .inr (.inr edge) => !finTwoEquiv edge

/-- The two row terminals, two poles and two private row vertices
form a single outer-cofacial plane edge gadget. -/
def poleBridgeGraph : TwoTerminal (Fin 4) (Fin 8) :=
  reindexInternal ((expandedOppositeDiamond 2 poleChord).reverseWhere poleReverse)
    polePrivateEquiv poleEdgeEquiv

/-- Every edge is ordered from a row vertex to one of the poles. -/
theorem poleBridgeGraph_ends (e : Fin 8) :
    poleBridgeGraph.src e =
      ![.inl false, .inl false, .inl true, .inl true, .inr 2, .inr 2, .inr 3, .inr 3] e ∧
    poleBridgeGraph.dst e = .inr (![0, 1, 0, 1, 0, 1, 0, 1] e) := by
  fin_cases e <;> exact ⟨rfl, rfl⟩

private theorem poleReverse_planar
    {I E : Type} {G : TwoTerminal I E} (planar : PlanarEdgeGadget G)
    (flip : E → Bool) : PlanarEdgeGadget (G.reverseWhere flip) := by
  obtain ⟨drawing, outer⟩ := planar
  refine ⟨drawing.reverseWhere flip, ?_⟩
  have samePoints : (drawing.reverseWhere flip).point = drawing.point := rfl
  have sameRanges (e : E) :
      Set.range ((drawing.reverseWhere flip).curve e) = Set.range (drawing.curve e) := by
    unfold MultiGraph.PlaneDrawing.reverseWhere
    cases h : flip e
    · simp only [h]
      rfl
    · simp only [h]
      change Set.range (fun t => drawing.curve e (unitInterval.symm t)) = Set.range (drawing.curve e)
      exact unitInterval.symm_bijective.surjective.range_comp (drawing.curve e)
  have sameSupport : (drawing.reverseWhere flip).support = drawing.support := by
    simp only [MultiGraph.PlaneDrawing.support, samePoints, sameRanges]
  simpa only [MultiGraph.PlaneDrawing.OuterCofacial, samePoints, sameSupport] using outer

/-- The pole bridge graph is a planar edge gadget. -/
theorem poleBridgeGraph_planar : PlanarEdgeGadget poleBridgeGraph :=
  reindexInternal_planar _ _ _
    (poleReverse_planar
      (expandedOppositeDiamond_planarEdgeGadget 2 poleChord
        (crossGramPath_planar.parallel crossGramPath_planar)) poleReverse)

end SymPlGH.TwoSorted
