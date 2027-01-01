module

public import SymPlGH.Problem.Ordered.OrderedBalancedTemplate
public import SymPlGH.Problem.Mixed.MixedTernaryDiskGeometry
public import SymPlGH.Problem.TernaryDiskCofacial
public import SymPlGH.Problem.Mixed.MixedCofacialFrame
public import SymPlGH.Problem.ClosedBoundaryPairValue
public import PlanarHom.RootedLoop

/-!
# Ordered diagonal-loop realization of a unary mark

A neutral binary label realizes its diagonal as a one-port
mark. The same edge label occurs once in the registered graph
and in the ordered mixed incidence disk.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.MixedTriangles

open PlanarHom PlanarHom.MultiGraph PlanarHom.FixedGadgetNetwork
open scoped Classical BigOperators Matrix

def OrderedNeutralUnaryMark.unaryLoopGraph : MultiGraph (Fin 1 ⊕ Fin 0) (Fin 1) where
  src _ := .inl 0
  dst _ := .inl 0
open OrderedNeutralUnaryMark

def unaryLoopNumbering : IncidenceEquiv RootedGraph.singleLoop unaryLoopGraph where
  vertex := (Equiv.ofUnique PUnit (Fin 1)).sumCongr (Equiv.refl _)
  edge := Equiv.refl _
  src_eq _ := rfl
  dst_eq _ := rfl

def unaryLoopDrawing : OrderedBoundaryDrawing unaryLoopGraph := by
  let D := RootedGraph.singleLoopDrawing.transport unaryLoopNumbering
  refine ⟨{
    point := fun v => (D.point v).swap
    point_injective := fun _ _ h => D.point_injective (congrArg Prod.swap h)
    curve := fun e => ⟨fun t => (D.curve e t).swap, continuous_swap.comp (D.curve e).continuous⟩
    curve_zero := fun e => congrArg Prod.swap (D.curve_zero e)
    curve_one := fun e => congrArg Prod.swap (D.curve_one e)
    interior_injective := fun e f s t hs ht h => D.interior_injective e f s t hs ht (congrArg Prod.swap h)
    interior_avoids := fun e t ht v h => D.interior_avoids e t ht v (congrArg Prod.swap h)
  },?_,?_,?_,?_⟩
  · intro p
    rfl
  · intro p q h
    rw [Subsingleton.elim p q] at h
    exact (lt_irrefl q h).elim
  · intro v
    exact v.elim0
  · intro e t inside
    change 0 < (t : ℝ) * (1 - (t : ℝ))
    exact mul_pos inside.1 (sub_pos.mpr inside.2)

/-- Number the literal loop at its one exposed variable. -/
def diagonalLoopTemplate {b : ℕ} (charge : Fin b → ℤ) (slot : Fin b) :
    OrderedBalancedTemplate charge 1 :=
  ⟨0, 1, unaryLoopGraph, unaryLoopDrawing, fun _ => slot, fun _ => by
    simp [chargeDivergence_eq_sub, unaryLoopGraph]⟩

/-- The signature of the diagonal loop template at a pin colour is the diagonal entry of the slot
    matrix at that colour. -/
theorem diagonalLoopTemplate_value {C K : Type} [Fintype C] [CommSemiring K]
    {b : ℕ} (charge : Fin b → ℤ) (M : Fin b → Matrix C C K) (slot : Fin b)
    (pins : Fin 1 → C) :
    templateSignature (diagonalLoopTemplate charge slot).template M Fin.elim0 pins =
      M slot (pins 0) (pins 0) := by
  rw [OrderedBalancedTemplate.value_eq]
  change boundaryGraphValue unaryLoopGraph (fun _ => M slot) (fun _ => 1) pins = _
  simp [boundaryGraphValue, unaryLoopGraph]

end SymPlGH.MixedTriangles
