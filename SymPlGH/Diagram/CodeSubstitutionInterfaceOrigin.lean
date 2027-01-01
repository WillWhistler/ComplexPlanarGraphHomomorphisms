module

public import SymPlGH.Diagram.CodeGlueFoldAllFarPairing
public import SymPlGH.Diagram.CodeOrientedSubstitution

/-!
# Boundary flag origins before reversed-boundary substitution

The canonical interface preparation has three boundary blocks: old host
boundary, exposed selected-host ports, and reversed gadget boundary.
These equations identify the last two blocks at every port, including
the reversal that is essential for the native physical insertion.
-/

@[expose] public section

namespace SymPlGH.Diagram.ShapeCode

/-- In the substitution prepared with the reversed gadget, the left interface flag of a port is the
    host's port flag, placed among the host flags. -/
theorem prepareReversed_leftInterfaceFlag
    (host : ShapeCode) (hhost : host.WellFormed)
    (removed : Fin host.vertexCount)
    (gadget : ShapeCode) (hgadget : gadget.WellFormed)
    (hinterface : gadget.boundaryCount = host.arity removed)
    (port : Fin (host.arity removed)) :
    let input := host.prepareSubstitution hhost removed
      gadget.reverseBoundary (gadget.reverseBoundary_wellFormed hgadget)
      (reversedBoundaryInterfaceEq host removed gadget hinterface)
    input.leftInterfaceFlag port =
      Fin.castAdd gadget.flag_count (host.portFlag removed port) := by
  dsimp only
  let excised := host.exciseVertex hhost removed
  let reversed := gadget.reverseBoundary
  let input := host.prepareSubstitution hhost removed reversed
    (gadget.reverseBoundary_wellFormed hgadget)
    (reversedBoundaryInterfaceEq host removed gadget hinterface)
  have hindex :
      Fin.cast input.boundaryCount_eq.symm
        (leftInterfaceIndex (outerBoundaryCount := host.boundaryCount) port) =
      Fin.castAdd reversed.boundaryCount
        (Fin.natAdd host.boundaryCount port) := by
    apply Fin.ext
    rfl
  change (excised.disjointUnion reversed).boundaryFlag
      (Fin.cast input.boundaryCount_eq.symm
        (leftInterfaceIndex (outerBoundaryCount := host.boundaryCount) port)) = _
  rw [hindex, disjointUnion_boundaryFlag_castAdd,
    exciseVertex_boundaryFlag_port]
  rfl

/-- In the substitution prepared with the reversed gadget, the right interface flag of a port is
    the gadget's boundary flag at the reversed index, placed after the host flags. -/
theorem prepareReversed_rightInterfaceFlag
    (host : ShapeCode) (hhost : host.WellFormed)
    (removed : Fin host.vertexCount)
    (gadget : ShapeCode) (hgadget : gadget.WellFormed)
    (hinterface : gadget.boundaryCount = host.arity removed)
    (port : Fin (host.arity removed)) :
    let input := host.prepareSubstitution hhost removed
      gadget.reverseBoundary (gadget.reverseBoundary_wellFormed hgadget)
      (reversedBoundaryInterfaceEq host removed gadget hinterface)
    input.rightInterfaceFlag port =
      Fin.natAdd host.flag_count
        (gadget.boundaryFlag (Fin.rev (Fin.cast hinterface.symm port))) := by
  dsimp only
  let excised := host.exciseVertex hhost removed
  let reversed := gadget.reverseBoundary
  let input := host.prepareSubstitution hhost removed reversed
    (gadget.reverseBoundary_wellFormed hgadget)
    (reversedBoundaryInterfaceEq host removed gadget hinterface)
  let rightPort : Fin reversed.boundaryCount :=
    Fin.cast hinterface.symm port
  have hindex :
      Fin.cast input.boundaryCount_eq.symm
        (rightInterfaceIndex (outerBoundaryCount := host.boundaryCount) port) =
      Fin.natAdd excised.boundaryCount rightPort := by
    apply Fin.ext
    rfl
  change (excised.disjointUnion reversed).boundaryFlag
      (Fin.cast input.boundaryCount_eq.symm
        (rightInterfaceIndex (outerBoundaryCount := host.boundaryCount) port)) = _
  rw [hindex]
  rw [disjointUnion_boundaryFlag_natAdd]
  rfl

end SymPlGH.Diagram.ShapeCode
