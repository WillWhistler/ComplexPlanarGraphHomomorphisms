module

public import SymPlGH.Problem.BoundaryArrayWitness
public import SymPlGH.Problem.Ordered.OrderedBoundaryJoinValue
public import SymPlGH.Problem.Ordered.OrderedBoundaryCap
public import SymPlGH.Problem.ClosedBoundaryPairValue

/-!
# Closure of the actual ordered graph tensors

The joins and caps keep the labelled occurrences. The two boundary
reindexings here are the geometric change of cut and reflection.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open PlanarHom PlanarHom.MultiGraph unitInterval
open scoped Classical

variable {C K : Type} [Fintype C] [Field K] {a b : ℕ}

/-- Joining two ordered boundary graph values at their final pins gives an ordered boundary graph
    value. -/
theorem joinFinalTensor_actual (tables : Set (Matrix C C K))
    {f : (Fin (a+1) → C) → K} {g : (Fin (b+1) → C) → K}
    (left : f ∈ orderedBoundaryGraphValues tables (a+1))
    (right : g ∈ orderedBoundaryGraphValues tables (b+1)) :
    joinFinalTensor f g ∈ orderedBoundaryGraphValues tables (a+b) := by
  obtain ⟨V,E,_,_,G,⟨D⟩,A,memA,rfl⟩ := left
  obtain ⟨W,F,_,_,H,⟨R⟩,B,memB,rfl⟩ := right
  exact ⟨PUnit ⊕ (V ⊕ W),F ⊕ E,inferInstance,inferInstance,joinFinalBoundaryGraph G H,
    ⟨D.joinFinal R⟩,Sum.elim B A,Sum.rec memB memA,
    (funext (boundaryGraphValue_joinFinal G H A B)).symm⟩

/-- Capping the first two ports keeps an actual boundary tensor actual. -/
theorem capInitialTensor_actual (tables : Set (Matrix C C K))
    {f : (Fin (2+b) → C) → K}
    (presented : f ∈ orderedBoundaryGraphValues tables (2+b)) :
    capInitialTensor f ∈ orderedBoundaryGraphValues tables b := by
  obtain ⟨V,E,_,_,G,⟨D⟩,W,labels,rfl⟩ := presented
  exact ⟨Unit ⊕ V,E,inferInstance,inferInstance,capInitialBoundaryGraph G,
    ⟨D.capInitial⟩,W,labels,(funext (boundaryGraphValue_capInitial G W)).symm⟩

/-- Rotating the boundary keeps an actual boundary tensor actual. -/
theorem rotateBoundaryTensor_actual (tables : Set (Matrix C C K))
    {f : (Fin (a+2) → C) → K} (presented : f ∈ orderedBoundaryGraphValues tables (a+2)) :
    (fun p => f (p ∘ finRotate (a+2))) ∈ orderedBoundaryGraphValues tables (a+2) := by
  obtain ⟨V,E,_,_,G,⟨D⟩,W,labels,rfl⟩ := presented
  refine ⟨V,E,inferInstance,inferInstance,cyclicBoundaryGraph G,
    ⟨D.rotateCut⟩,W,labels,?_⟩
  exact (funext (boundaryGraphValue_reindex_ports G (finRotate (a+2)) W (fun _ => 1))).symm

/-- The two blocks remain in cyclic order after the cut is moved. -/
theorem rotateBlockBoundaryTensor_actual (tables : Set (Matrix C C K))
    {f : (Fin (a+b) → C) → K} (presented : f ∈ orderedBoundaryGraphValues tables (a+b)) :
    (fun p : Fin (b+a) → C => f (p ∘ finAddFlip)) ∈ orderedBoundaryGraphValues tables (b+a) := by
  obtain ⟨V,E,_,_,G,⟨D⟩,W,labels,rfl⟩ := presented
  refine ⟨V,E,inferInstance,inferInstance,cyclicBlockBoundaryGraph G,
    ⟨D.rotateBlocks⟩,W,labels,?_⟩
  exact (funext (boundaryGraphValue_reindex_ports G finAddFlip W (fun _ => 1))).symm

/-- Reverse the ordered boundary and keep all interior occurrence names. -/
def reflectedBoundaryGraph {V E : Type} (G : MultiGraph (Fin a ⊕ V) E) :
    MultiGraph (Fin a ⊕ V) E :=
  G.reindex ((Fin.revPerm (n := a)).sumCongr (Equiv.refl _)) (Equiv.refl _)

/-- Reflect the drawing across the vertical axis and reverse its ordered ports. -/
def OrderedBoundaryDrawing.reflectBoundary {V E : Type}
    {G : MultiGraph (Fin a ⊕ V) E} (D : OrderedBoundaryDrawing G) :
    OrderedBoundaryDrawing (reflectedBoundaryGraph G) := by
  let index := (Fin.revPerm (n := a)).sumCongr (Equiv.refl V)
  let drawing := D.drawing.transport (G.reindexEquiv index (Equiv.refl E))
  let reflected := PlanarHom.HardcoreLogicGadgets.mapPlaneDrawing drawing
    RootHalfPlaneDrawing.reflect RootHalfPlaneDrawing.reflect_injective
  refine ⟨reflected,?_,?_,D.privateVertices,D.privateCurves⟩
  · intro i
    exact D.boundaryAxis i.rev
  · intro i j lt
    change -(D.drawing.point (.inl i.rev)).1 < -(D.drawing.point (.inl j.rev)).1
    exact neg_lt_neg (D.boundaryOrder (Fin.rev_lt_rev.mpr lt))

/-- Reflecting the boundary keeps an actual boundary tensor actual. -/
theorem reflectBoundaryTensor_actual (tables : Set (Matrix C C K))
    {f : (Fin a → C) → K} (presented : f ∈ orderedBoundaryGraphValues tables a) :
    (fun p => f (p ∘ Fin.rev)) ∈ orderedBoundaryGraphValues tables a := by
  obtain ⟨V,E,_,_,G,⟨D⟩,W,labels,rfl⟩ := presented
  exact ⟨V,E,inferInstance,inferInstance,reflectedBoundaryGraph G,⟨D.reflectBoundary⟩,W,labels,
    (funext (boundaryGraphValue_reindex_ports G Fin.revPerm W (fun _ => 1))).symm⟩

end SymPlGH
