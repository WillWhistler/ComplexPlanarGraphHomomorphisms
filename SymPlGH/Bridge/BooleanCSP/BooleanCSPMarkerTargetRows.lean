module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPIncidenceCopyOrder
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPPhysicalTargetCode

/-!
# Ordered ports of the induced Boolean CSP marker target

The copy-port order induced by the supplied planar incidence order
keeps each old occurrence at its old port number and puts the marker
last. These literal row readouts are the input to the remaining
rotation-table comparison.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem.CSP

/-- At an old local copy port, the direct target still names the same
occurrence edge, now in the first block of the enlarged edge set. -/
theorem BooleanCSPIncidenceCodeOrder.physical_target_left_old_port
    {R : Type} [CommSemiring R]
    (problem : WeightedInstance R 2)
    (numbering : BooleanCSPIncidenceCodeOrder problem)
    (palette : Palette R 2)
    (resource : BooleanCSPDirectPaletteResource
      problem (numbering.copyPortOrder problem) palette)
    (row : Fin (Fintype.card problem.Variable))
    (port : Fin (numbering.variableArity problem row)) :
    let v := numbering.variableIndex.symm row
    let target := numbering.physicalTargetCode problem
      (numbering.copyPortOrder problem) palette resource
    (target.left.get ⟨row.val, by
      simp [target, BooleanCSPIncidenceCodeOrder.physicalTargetCode]⟩).ports.get
      (Fin.cast (by
        simp [target, v, BooleanCSPIncidenceCodeOrder.physicalTargetCode,
          booleanLeftArity, BooleanCopySlot])
        ((finCongr (booleanCopyArity_eq_succ problem v).symm)
          port.castSucc)) =
      Fin.castAdd (Fintype.card problem.Variable)
        (numbering.occurrenceIndex
          ((numbering.localIndex v).symm port).1) := by
  dsimp only
  let v := numbering.variableIndex.symm row
  have hwire := numbering.copyPortOrder_baseWire problem v port
  have htarget := congrArg (numbering.wireIndex problem) hwire
  rw [numbering.wireIndex_occurrence] at htarget
  simp [BooleanCSPIncidenceCodeOrder.physicalTargetCode,
    BooleanCSPIncidenceCodeOrder.variableArity,
    Fin.cast, finCongr]
  convert htarget using 1
  apply Fin.ext
  rfl

/-- The final copy port is the new marker edge belonging to this
variable row. -/
theorem BooleanCSPIncidenceCodeOrder.physical_target_left_marker_port
    {R : Type} [CommSemiring R]
    (problem : WeightedInstance R 2)
    (numbering : BooleanCSPIncidenceCodeOrder problem)
    (palette : Palette R 2)
    (resource : BooleanCSPDirectPaletteResource
      problem (numbering.copyPortOrder problem) palette)
    (row : Fin (Fintype.card problem.Variable)) :
    let v := numbering.variableIndex.symm row
    let target := numbering.physicalTargetCode problem
      (numbering.copyPortOrder problem) palette resource
    (target.left.get ⟨row.val, by
      simp [target, BooleanCSPIncidenceCodeOrder.physicalTargetCode]⟩).ports.get
      (Fin.cast (by
        simp [target, v, BooleanCSPIncidenceCodeOrder.physicalTargetCode,
          booleanLeftArity, BooleanCopySlot])
        ((finCongr (booleanCopyArity_eq_succ problem v).symm)
          (Fin.last (numbering.variableArity problem row)))) =
      Fin.natAdd (Fintype.card (BooleanOccurrencePort problem))
        row := by
  dsimp only
  let v := numbering.variableIndex.symm row
  have hwire := numbering.copyPortOrder_finalWire problem v
  have htarget := congrArg (numbering.wireIndex problem) hwire
  rw [numbering.wireIndex_marker] at htarget
  simp [v] at htarget
  simp [BooleanCSPIncidenceCodeOrder.physicalTargetCode,
    BooleanCSPIncidenceCodeOrder.variableArity,
    Fin.cast, finCongr]
  convert htarget using 1
  apply Fin.ext
  rfl

end SymPlGH.Bridge
