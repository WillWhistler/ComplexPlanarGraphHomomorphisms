module

public import SymPlGH.Diagram.OrderedGadgetInsertionDenotation
public import SymPlGH.Diagram.CodeGlueFoldSum
public import SymPlGH.Diagram.CodeGlueFoldSumBoundary

/-!
# Finite-sum value of typed vertex insertion

The ordered interface fold in vertex insertion has one summation variable
per port of the removed vertex. This module exposes those variables as a
single finite assignment.
-/

@[expose] public section

namespace SymPlGH.Diagram.OrderedGadget

universe u

variable {R : Type u} {domainCardinality : ℕ}

/-- The prepared flat tensor reads its outer and left blocks as the
concatenation of host boundary values and interface values. -/
private theorem preparedMatched_outerLeft {n : ℕ}
    (host : OrderedGadget R domainCardinality n)
    (removed : Fin host.shape.vertexCount)
    (gadget :
      OrderedGadget R domainCardinality (host.shape.arity removed))
    (outer : Fin host.shape.boundaryCount → Domain domainCardinality)
    (ports : Fin (host.shape.arity removed) → Domain domainCardinality) :
    let prepared :=
      ShapeCode.prepareSubstitution
        host.shape host.wellFormed removed
        gadget.shape.reverseBoundary
        (gadget.shape.reverseBoundary_wellFormed gadget.wellFormed)
        gadget.boundaryCount_eq
    (ShapeCode.InterfaceCode.matchedInterfaceAssignment
      (host.shape.arity removed) prepared outer ports) ∘
        Fin.castAdd gadget.shape.boundaryCount =
      Fin.append outer ports := by
  let prepared :=
    ShapeCode.prepareSubstitution
      host.shape host.wellFormed removed
      gadget.shape.reverseBoundary
      (gadget.shape.reverseBoundary_wellFormed gadget.wellFormed)
      gadget.boundaryCount_eq
  funext index
  have hindex :
      (Fin.castAdd gadget.shape.boundaryCount index :
        Fin prepared.code.boundaryCount) =
      Fin.cast prepared.boundaryCount_eq.symm
        (Fin.castAdd (host.shape.arity removed) index) := by
    apply Fin.ext
    rfl
  change
    ShapeCode.InterfaceCode.matchedInterfaceAssignment
        (host.shape.arity removed) prepared outer ports
        (Fin.castAdd gadget.shape.boundaryCount index) =
      Fin.append outer ports index
  rw [hindex]
  exact congrFun
    (ShapeCode.InterfaceCode.matchedInterfaceAssignment_outerLeft
      (host.shape.arity removed) prepared outer ports) index

/-- The prepared tensor's right block repeats the interface assignment,
before reversing the gadget boundary. -/
private theorem preparedMatched_right {n : ℕ}
    (host : OrderedGadget R domainCardinality n)
    (removed : Fin host.shape.vertexCount)
    (gadget :
      OrderedGadget R domainCardinality (host.shape.arity removed))
    (outer : Fin host.shape.boundaryCount → Domain domainCardinality)
    (ports : Fin (host.shape.arity removed) → Domain domainCardinality) :
    let prepared :=
      ShapeCode.prepareSubstitution
        host.shape host.wellFormed removed
        gadget.shape.reverseBoundary
        (gadget.shape.reverseBoundary_wellFormed gadget.wellFormed)
        gadget.boundaryCount_eq
    (ShapeCode.InterfaceCode.matchedInterfaceAssignment
      (host.shape.arity removed) prepared outer ports) ∘
        Fin.natAdd
          (host.shape.boundaryCount + host.shape.arity removed) =
      ports ∘ finCongr gadget.boundaryCount_eq := by
  let prepared :=
    ShapeCode.prepareSubstitution
      host.shape host.wellFormed removed
      gadget.shape.reverseBoundary
      (gadget.shape.reverseBoundary_wellFormed gadget.wellFormed)
      gadget.boundaryCount_eq
  funext index
  have hindex :
      (Fin.natAdd
        (host.shape.boundaryCount + host.shape.arity removed)
        index : Fin prepared.code.boundaryCount) =
      Fin.cast prepared.boundaryCount_eq.symm
        (Fin.natAdd
          (host.shape.boundaryCount + host.shape.arity removed)
          (finCongr gadget.boundaryCount_eq index)) := by
    apply Fin.ext
    rfl
  change
    ShapeCode.InterfaceCode.matchedInterfaceAssignment
        (host.shape.arity removed) prepared outer ports
        (Fin.natAdd
          (host.shape.boundaryCount + host.shape.arity removed)
          index) =
      ports (finCongr gadget.boundaryCount_eq index)
  rw [hindex]
  exact congrFun
    (ShapeCode.InterfaceCode.matchedInterfaceAssignment_rightBlock
      (host.shape.arity removed) prepared outer ports)
    (finCongr gadget.boundaryCount_eq index)

end SymPlGH.Diagram.OrderedGadget
