module

public import SymPlGH.Complexity.Structured.RawRational
public import SymPlGH.Complexity.Structured.PhysicalEncodingSize
public import SymPlGH.Complexity.Structured.UnaryRange
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.FramedListAppend

/-!
# Source-paid guard precision for rational square roots

The canonical denominator is already present in the rational source
word. This program frames each of its physical binary bits, maps each
frame to a precision marker, and appends one guard marker.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

abbrev RationalSqrtGuardPrecisionProgram.Q := ratBitEncoding
open RationalSqrtGuardPrecisionProgram
abbrev RationalSqrtGuardPrecisionProgram.N := natBitEncoding
abbrev RationalSqrtGuardPrecisionProgram.NL := listBitEncoding N

/-- Print one precision frame per denominator bit, plus one guard
frame, from a canonical rational input. -/
noncomputable def rationalSqrtGuardPrecisionProgram :
    Program ℚ (List ℕ) Q NL := by
  let parts := rationalPartsProgram
  let denominator :=
    (projectSecond intBitEncoding N).comp parts
  let bitCount :=
    (physicalEncodingSizeUnary N).comp denominator
  let markers := unaryMarkers.comp bitCount
  let zeroFrames :=
    (mapFramedList
      (constant unitBitEncoding N 0)).comp markers
  let one := constant Q NL [0]
  exact (appendFramedList N).comp
    (zeroFrames.fanout one)

/-- The guard list has exactly one frame beyond the physical bit
length of the positive canonical denominator. -/
theorem rationalSqrtGuardPrecisionProgram_length
    (value : ℚ) :
    (rationalSqrtGuardPrecisionProgram.run value).length =
      Nat.size value.den + 1 := by
  simp [rationalSqrtGuardPrecisionProgram,
    rationalPartsProgram_run,
    physicalEncodingSizeUnary_run,
    unaryMarkers]
  exact natBitEncoding_size_eq_natSize value.den

end SymPlGH.Complexity.Structured
