module

public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedRawChecked

/-!
# Literal right-row slots of the mixed open-CSP writer

The mixed writer retains ordinary rows first and appends one ordered
copy of every witness right row for each exceptional occurrence. The
following equations identify both blocks at their actual numeric
addresses, including repeated source constraint labels and scopes.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP

/-- Literal prefix length of unchanged ordinary right constraints. -/
def caiFuMixedOrdinaryRightCount
    (P : Presentation 2)
    (input : RawInstance) : ℕ :=
  (input.constraints.filter
    (fun (item : RawConstraint) => item.label ≠ P.palette.right.length)).length

/-- A copied witness right row is printed after the ordinary prefix,
at its selected-occurrence-major slot. -/
theorem caiFuMixedRaw_generatedRightAt
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (input : CheckedRawCSP (caiFuCor76MixedLanguage P table))
    (W : OpenCSPWitness (languageOfList P.palette.right) 3)
    (occ : Fin (caiFuMixedRawSelectedCode P table input).val.constraints.length)
    (right : W.Constraint) :
    let slot := (openCSPSubstitutionConstraintEquiv
      (caiFuMixedRawSelectedCode P table input).val W).symm (occ, right)
    (caiFuMixedRawCheckedCode P table input W).val.constraints[
      caiFuMixedOrdinaryRightCount P input.val + slot.val]? =
        some (openCSPSubstitutionConstraint
          (caiFuMixedRawSelectedCode P table input) W occ right) := by
  dsimp only
  let selected := caiFuMixedRawSelectedCode P table input
  let slot : Fin (openCSPSubstitutionConstraintCount selected.val W) :=
    (openCSPSubstitutionConstraintEquiv selected.val W).symm (occ, right)
  have hgenerated := caiFuMixedRaw_generated_eq_checked
    P table input W
  change (rawMixedOpenCSPCode P.palette.right.length W input.val).constraints[
      caiFuMixedOrdinaryRightCount P input.val + slot.val]? = _
  rw [rawMixedOpenCSPCode_constraints, hgenerated]
  rw [List.getElem?_append_right (by
    simp only [caiFuMixedOrdinaryRightCount]
    omega)]
  simp only [caiFuMixedOrdinaryRightCount, Nat.add_sub_cancel_left]
  have hslotBound : slot.val <
      (openCSPSubstitutionRawCode selected W).constraints.length := by
    simpa only [openCSPSubstitutionRawCode_constraints_length] using slot.isLt
  rw [List.getElem?_eq_getElem hslotBound]
  have hslot := openCSPSubstitutionRawCode_constraintAt selected W slot
  have hpair : openCSPSubstitutionConstraintEquiv selected.val W slot =
      (occ, right) :=
    (openCSPSubstitutionConstraintEquiv selected.val W).apply_symm_apply
      (occ, right)
  rw [hpair] at hslot
  have hslot' :
      (openCSPSubstitutionRawCode selected W).constraints[slot.val] =
        openCSPSubstitutionConstraint selected W occ right := by
    simpa only [RawInstance.constraintAt, Encoding.Table.entry] using hslot
  rw [hslot']

end SymPlGH.Bridge
