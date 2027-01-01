module

public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualityRotationScan
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPRawPlanarIncidenceSourceCriterion

/-!
# Planar incidence criterion after deleting a right EQ₂ row

All numeric and physical CSP conditions hold unconditionally. The
sole physical premise is planarity of the output rotation
map under the two-edge surgery.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP

/-- The splice code of a right equality is valid when it is plane. -/
theorem FixedLanguageRawPlanarIncidenceSource.spliceEqualityCode_valid_of_plane
    (P : Presentation 2) (foreign original : WeightedLanguage P.K 2)
    (input : FixedLanguageRawPlanarIncidenceSource P foreign)
    (selected : Fin input.val.1.constraints.length)
    (first second : Fin input.val.1.variableCount)
    (hne : first ≠ second)
    (hscope : (input.val.1.constraints.get selected).scope =
      [first.val, second.val])
    (hwell : (input.val.1.eraseEqualityKeepSlot selected first second).WellFormed
      original.toIndexedArityFamily)
    (hplane : (input.spliceEqualityCode P foreign
      selected first second hscope).IsPlane) :
    RawPlanarIncidenceValid P original
      (input.val.1.eraseEqualityKeepSlot selected first second,
        input.spliceEqualityCode P foreign selected first second hscope) := by
  let code := input.val.1.eraseEqualityKeepSlot selected first second
  let raw := input.spliceEqualityCode P foreign selected first second hscope
  have hzero := input.spliceEqualityCode_labels_zero P foreign
    selected first second hscope
  exact rawPlanarIncidenceValid_of_rightMajor P original code hwell raw
    (input.spliceEqualityCode_leftIncidence P foreign
      selected first second hne hscope)
    (input.spliceEqualityCode_rightIncidence P foreign
      selected first second hscope)
    hzero.1 hzero.2
    (input.spliceEqualityCode_rightMajor P foreign
      selected first second hscope)
    (input.spliceEqualityCode_rightArity P foreign
      selected first second hscope)
    (input.spliceEquality_rotationAccepted P foreign
      selected first second hne hscope)
    hplane

/-- The self-erase code of a right equality is valid when it is plane. -/
theorem FixedLanguageRawPlanarIncidenceSource.selfEraseEqualityCode_valid_of_plane
    (P : Presentation 2) (foreign original : WeightedLanguage P.K 2)
    (input : FixedLanguageRawPlanarIncidenceSource P foreign)
    (selected : Fin input.val.1.constraints.length)
    (vertex : Fin input.val.1.variableCount)
    (hscope : (input.val.1.constraints.get selected).scope =
      [vertex.val, vertex.val])
    (hwell : (input.val.1.eraseEqualityKeepSlot selected vertex vertex).WellFormed
      original.toIndexedArityFamily)
    (hplane : (input.selfEraseEqualityCode P foreign
      selected vertex hscope).IsPlane) :
    RawPlanarIncidenceValid P original
      (input.val.1.eraseEqualityKeepSlot selected vertex vertex,
        input.selfEraseEqualityCode P foreign selected vertex hscope) := by
  let code := input.val.1.eraseEqualityKeepSlot selected vertex vertex
  let raw := input.selfEraseEqualityCode P foreign selected vertex hscope
  have hzero := input.selfEraseEqualityCode_labels_zero P foreign
    selected vertex hscope
  exact rawPlanarIncidenceValid_of_rightMajor P original code hwell raw
    (input.selfEraseEqualityCode_leftIncidence P foreign
      selected vertex hscope)
    (input.selfEraseEqualityCode_rightIncidence P foreign
      selected vertex hscope)
    hzero.1 hzero.2
    (input.selfEraseEqualityCode_rightMajor P foreign
      selected vertex hscope)
    (input.selfEraseEqualityCode_rightArity P foreign
      selected vertex hscope)
    (input.selfEraseEquality_rotationAccepted P foreign
      selected vertex hscope)
    hplane

end SymPlGH.Bridge
