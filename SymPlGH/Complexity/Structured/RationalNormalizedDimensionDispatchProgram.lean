module

public import SymPlGH.Complexity.Structured.RationalNormalizedSmallDimensionFeasibilityProgram
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.Conditional

/-!
# Dispatch normalized feasibility by the physical column frame

The marker list determines the dimension. In dimensions zero and one,
the exact small-dimension checkers suffice. A supplied program handles
all larger marker lists. Each branch and each routing operation is a
standard TM2 program.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

abbrev RationalNormalizedDimensionDispatchProgram.QL := listBitEncoding ratBitEncoding
open RationalNormalizedDimensionDispatchProgram
abbrev RationalNormalizedDimensionDispatchProgram.QLL := listBitEncoding QL
abbrev RationalNormalizedDimensionDispatchProgram.UL := listBitEncoding unitBitEncoding
abbrev RationalNormalizedDimensionDispatchProgram.Basic := prodBitEncoding QLL QL
abbrev RationalNormalizedDimensionDispatchProgram.Raw := prodBitEncoding Basic UL

/-- Dispatch from the complete physical normalized source. The supplied
program is used exactly when the column marker frame has length at least
two. -/
noncomputable def rationalNormalizedDimensionDispatchProgram
    (large : Program ((List (List ℚ) × List ℚ) × List Unit)
      Bool Raw boolBitEncoding) :
    Program ((List (List ℚ) × List ℚ) × List Unit)
      Bool Raw boolBitEncoding := by
  let system := projectFirst Basic UL
  let markers := projectSecond Basic UL
  let markerLength := (lengthFramedList unitBitEncoding).comp markers
  let zero : Program _ Bool Raw boolBitEncoding :=
    rationalNormalizedZeroColumnFeasibilityProgram.comp system
  let one : Program _ Bool Raw boolBitEncoding :=
    rationalNormalizedOneColumnFeasibilityProgram.comp system
  let isZero := equal.comp
    (markerLength.fanout (constant Raw natBitEncoding 0))
  let isOne := equal.comp
    (markerLength.fanout (constant Raw natBitEncoding 1))
  let oneOrLarge :=
    (selectByBool boolBitEncoding).comp
      (isOne.fanout (one.fanout large))
  exact (selectByBool boolBitEncoding).comp
    (isZero.fanout (zero.fanout oneOrLarge))

/-- The dispatcher rejects dimension zero, uses the one-column checker in dimension one, and runs
    the supplied program otherwise. -/
@[simp] theorem rationalNormalizedDimensionDispatchProgram_run
    (large : Program ((List (List ℚ) × List ℚ) × List Unit)
      Bool Raw boolBitEncoding)
    (rows : List (List ℚ)) (rhs : List ℚ)
    (markers : List Unit) :
    (rationalNormalizedDimensionDispatchProgram large).run
        ((rows, rhs), markers) =
      if markers.length = 0 then false
      else if markers.length = 1 then
        rationalNormalizedOneColumnFeasibilityProgram.run
          (rows, rhs)
      else large.run ((rows, rhs), markers) := by
  simp [rationalNormalizedDimensionDispatchProgram]

end SymPlGH.Complexity.Structured
