module

public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.VariableInterpolationArithmetic
public import SymPlGH.Complexity.Structured.RationalNormalization

/-!
# Source-paid normalized network BLP right-hand side

One physical occurrence marker pays for each `1/v` entry, and one
wire/label marker pays for each zero marginal entry. The occurrence
count is read from its marker list and converted to a rational
reciprocal by checked arithmetic.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

abbrev RationalNetworkBLPRHSProgram.U := unitBitEncoding
open RationalNetworkBLPRHSProgram
abbrev RationalNetworkBLPRHSProgram.UL := listBitEncoding U
abbrev RationalNetworkBLPRHSProgram.Q := ratBitEncoding
abbrev RationalNetworkBLPRHSProgram.QL := listBitEncoding Q
abbrev RationalNetworkBLPRHSProgram.Input := prodBitEncoding UL UL

/-- Print the pooled BLP right-hand side from physically framed row
markers. -/
noncomputable def rationalNetworkBLPRHSProgram :
    Program (List Unit × List Unit) (List ℚ) Input QL := by
  let occurrenceMarkers := projectFirst UL UL
  let marginalMarkers := projectSecond UL UL
  let count := (lengthFramedList U).comp occurrenceMarkers
  let reciprocal := rationalInverse.comp
    (naturalToRational.comp count)
  let occurrenceRHS :=
    (retainedWordRow (projectFirst Q U)).comp
      (reciprocal.fanout occurrenceMarkers)
  let marginalRHS :=
    (mapFramedList (constant U Q 0)).comp marginalMarkers
  exact (appendFramedList Q).comp
    (occurrenceRHS.fanout marginalRHS)

/-- The right-hand side has entry `1 / v` for each of the `v` occurrence rows and zero for each
    marginal row. -/
@[simp] theorem rationalNetworkBLPRHSProgram_run
    (occurrenceMarkers marginalMarkers : List Unit) :
    rationalNetworkBLPRHSProgram.run
      (occurrenceMarkers, marginalMarkers) =
      List.replicate occurrenceMarkers.length
        ((occurrenceMarkers.length : ℚ)⁻¹) ++
      List.replicate marginalMarkers.length 0 := by
  simp [rationalNetworkBLPRHSProgram]
  change marginalMarkers.map (fun _ => (0 : ℚ)) =
    List.replicate marginalMarkers.length 0
  simp

end SymPlGH.Complexity.Structured
