module

public import SymPlGH.Complexity.Structured.RationalNormalizedJoinedInputGapProgram
public import SymPlGH.Complexity.Structured.RationalNormalizedEqualityInequalitiesProgram
public import SymPlGH.Complexity.Structured.RationalNormalizedCoordinateInequalitiesProgram
public import SymPlGH.Complexity.Structured.RationalNormalizedMassInequalitiesProgram
public import SymPlGH.Complexity.Structured.FramedListDropLast
public import SymPlGH.Complexity.Structured.FramedListZipDefault
public import SymPlGH.Complexity.Structured.FramedListAppend

/-!
# Complete physical relaxed inequality source

The joined rational source pays for the half-gap tolerance. Removing
its explicit unit row leaves the original and extra equality rows;
their two orientations are printed alongside coordinate and mass
inequalities from the physical variable-marker frames.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

set_option maxRecDepth 8192

abbrev RationalNormalizedFullInequalitySourceProgram.Q := ratBitEncoding
open RationalNormalizedFullInequalitySourceProgram
abbrev RationalNormalizedFullInequalitySourceProgram.QL := listBitEncoding Q
abbrev RationalNormalizedFullInequalitySourceProgram.QLL := listBitEncoding QL
abbrev RationalNormalizedFullInequalitySourceProgram.I := intBitEncoding
abbrev RationalNormalizedFullInequalitySourceProgram.IL := listBitEncoding I
abbrev RationalNormalizedFullInequalitySourceProgram.UL := listBitEncoding unitBitEncoding
abbrev RationalNormalizedFullInequalitySourceProgram.Basic := prodBitEncoding QLL QL
abbrev RationalNormalizedFullInequalitySourceProgram.Extra := prodBitEncoding QLL UL
abbrev RationalNormalizedFullInequalitySourceProgram.Input := prodBitEncoding Basic Extra
abbrev RationalNormalizedFullInequalitySourceProgram.InequalityRow := prodBitEncoding IL Q

/-- Print the complete half-gap inequality list from physically framed
base rows, extra zero-RHS rows and variable markers. -/
noncomputable def rationalNormalizedFullInequalitySourceProgram :
    Program ((List (List ℚ) × List ℚ) ×
      (List (List ℚ) × List Unit))
      (List (List ℤ × ℚ))
      Input (listBitEncoding InequalityRow) := by
  let joined := rationalNormalizedJoinedSourceProgram
  let joinedRows := (projectFirst QLL QL).comp joined
  let joinedRHS := (projectSecond QLL QL).comp joined
  let rows := (dropLastFramedList QL).comp joinedRows
  let rhs := (dropLastFramedList Q).comp joinedRHS
  let equalities := (zipFramedListsWithDefault QL Q 0).comp
    (rows.fanout rhs)
  let epsilon := rationalNormalizedJoinedHalfInputGapProgram
  let equalityInequalities :=
    rationalNormalizedEqualityInequalitiesProgram.comp
      (equalities.fanout epsilon)
  let extra := (projectSecond Basic Extra)
  let markers := (projectSecond QLL UL).comp extra
  let boundaryInput := markers.fanout epsilon
  let coordinates :=
    rationalNormalizedCoordinateInequalitiesProgram.comp
      boundaryInput
  let mass := rationalNormalizedMassInequalitiesProgram.comp
    boundaryInput
  let first := (appendFramedList InequalityRow).comp
    (coordinates.fanout equalityInequalities)
  exact (appendFramedList InequalityRow).comp
    (first.fanout mass)

/-- The program prints all relaxed inequalities of the joined normalized source at the half-gap
    tolerance. -/
@[simp] theorem rationalNormalizedFullInequalitySourceProgram_run
    (input : (List (List ℚ) × List ℚ) ×
      (List (List ℚ) × List Unit)) :
    rationalNormalizedFullInequalitySourceProgram.run input =
      let joined := rationalNormalizedJoinedSourceProgram.run input
      let epsilon :=
        rationalNormalizedJoinedHalfInputGapProgram.run input
      rationalNormalizedCoordinateInequalitiesProgram.run
          (input.2.2, epsilon) ++
        rationalNormalizedEqualityInequalitiesProgram.run
          ((zipFramedListsWithDefault QL Q 0).run
            (joined.1.dropLast, joined.2.dropLast), epsilon) ++
        rationalNormalizedMassInequalitiesProgram.run
          (input.2.2, epsilon) := by
  simp only [rationalNormalizedFullInequalitySourceProgram,
    Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run,
    dropLastFramedList_run, appendFramedList_run]

end SymPlGH.Complexity.Structured
