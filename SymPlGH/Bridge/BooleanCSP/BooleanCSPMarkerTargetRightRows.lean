module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPPhysicalTargetCode

/-!
# Numeric right-port rows of the Boolean CSP marker target

The target retains the complete constraint-side occurrence rows and
appends one singleton marker row per source variable. These are
literal readouts of the public target word.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem.CSP

private theorem rightNumericPortList_transport
    {R : Type} (problem : WeightedInstance R 2)
    (numbering : BooleanCSPIncidenceCodeOrder problem)
    (first second : problem.Constraint ⊕ problem.Variable)
    (h : first = second) :
    (List.ofFn fun port : Fin (booleanRightArity problem first) =>
      (numbering.wireIndex problem
        (booleanRightWire problem first port)).val) =
    (List.ofFn fun port : Fin (booleanRightArity problem second) =>
      (numbering.wireIndex problem
        (booleanRightWire problem second port)).val) := by
  cases h
  rfl

/-- The right physical port lists consist of the old constraint port
lists followed by one singleton marker edge per variable. This includes
isolated variables and repeated variable occurrences. -/
theorem BooleanCSPIncidenceCodeOrder.physical_target_right_numeric_rows
    {R : Type} [CommSemiring R]
    (problem : WeightedInstance R 2)
    (numbering : BooleanCSPIncidenceCodeOrder problem)
    (order : BooleanCopyPortOrder problem)
    (palette : Palette R 2)
    (resource : BooleanCSPDirectPaletteResource problem order palette) :
    ((numbering.physicalTargetCode problem order palette resource).right.map
      fun row => row.ports.map Fin.val) =
      (((numbering.rawCode problem).right.map
        fun row => row.ports.map Fin.val) ++
      List.ofFn fun row : Fin (Fintype.card problem.Variable) =>
        [Fintype.card (BooleanOccurrencePort problem) + row.val]) := by
  simp only [BooleanCSPIncidenceCodeOrder.physicalTargetCode,
    BooleanCSPIncidenceCodeOrder.rawCode, List.map_ofFn]
  rw [List.ofFn_add]
  congr 1
  · refine congrArg
      (fun f : Fin (Fintype.card problem.Constraint) → List ℕ =>
        List.ofFn f) ?_
    funext row
    have hvertex :
        (numbering.rightVertexIndex problem).symm
          (Fin.castLE (by omega) row) =
          Sum.inl (numbering.constraintIndex.symm row) := by
      change (numbering.constraintIndex.symm.sumCongr
        numbering.variableIndex.symm)
          (finSumFinEquiv.symm (Fin.castLE (by omega) row)) = _
      have hcast : (Fin.castLE (by omega) row : Fin
          (Fintype.card problem.Constraint + Fintype.card problem.Variable)) =
          Fin.castAdd (Fintype.card problem.Variable) row := Fin.ext rfl
      rw [hcast, finSumFinEquiv_symm_apply_castAdd]
      simp
    simp only [Function.comp_apply, List.map_ofFn]
    calc
      _ = List.ofFn (fun port : Fin
          (booleanRightArity problem
            (Sum.inl (numbering.constraintIndex.symm row))) =>
          (numbering.wireIndex problem
            (booleanRightWire problem
              (Sum.inl (numbering.constraintIndex.symm row)) port)).val) :=
        rightNumericPortList_transport problem numbering _ _ hvertex
      _ = _ := by
        simp [booleanRightArity, booleanRightWire,
          numbering.wireIndex_occurrence problem, Function.comp_def]
        rfl
  · refine congrArg
      (fun f : Fin (Fintype.card problem.Variable) → List ℕ =>
        List.ofFn f) ?_
    funext row
    have hvertex :
        (numbering.rightVertexIndex problem).symm
          (Fin.natAdd (Fintype.card problem.Constraint) row) =
          Sum.inr (numbering.variableIndex.symm row) := by
      change (numbering.constraintIndex.symm.sumCongr
        numbering.variableIndex.symm)
          (finSumFinEquiv.symm
            (Fin.natAdd (Fintype.card problem.Constraint) row)) = _
      rw [finSumFinEquiv_symm_apply_natAdd]
      simp
    simp only [Function.comp_apply, List.map_ofFn]
    calc
      _ = List.ofFn (fun port : Fin
          (booleanRightArity problem
            (Sum.inr (numbering.variableIndex.symm row))) =>
          (numbering.wireIndex problem
            (booleanRightWire problem
              (Sum.inr (numbering.variableIndex.symm row)) port)).val) :=
        rightNumericPortList_transport problem numbering _ _ hvertex
      _ = _ := by
        simp [booleanRightArity, booleanRightWire,
          numbering.wireIndex_marker problem]

end SymPlGH.Bridge
