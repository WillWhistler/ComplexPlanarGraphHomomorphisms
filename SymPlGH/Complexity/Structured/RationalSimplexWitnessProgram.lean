module

public import SymPlGH.Complexity.Structured.RationalNonnegativeProgram
public import SymPlGH.Complexity.Structured.RationalListSum
public import SymPlGH.Complexity.Structured.RationalNormalization
public import SymPlGH.Complexity.Structured.RationalFirstNonzeroProgram

/-!
# Source-paid rational simplex witness check

The normalized linear programs use nonnegative rational coordinates
whose sum is one. Both conditions can be checked from a physically
framed candidate vector in standard-TM2 polynomial time.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

abbrev RationalSimplexWitnessProgram.Q := ratBitEncoding
open RationalSimplexWitnessProgram
abbrev RationalSimplexWitnessProgram.QL := listBitEncoding Q

/-- Check that a framed rational vector has total mass one. -/
noncomputable def rationalUnitSumProgram :
    Program (List ℚ) Bool QL boolBitEncoding := by
  let total := rationalListSum
  let one := constant QL Q (1 : ℚ)
  let difference := rationalSubtraction.comp (total.fanout one)
  let nonzero := rationalNonzeroProgram.comp difference
  exact (ofFiniteDomain boolBitEncoding boolBitEncoding Bool.not).comp nonzero

/-- The program decides whether the entries sum to one. -/
@[simp] theorem rationalUnitSumProgram_run (values : List ℚ) :
    rationalUnitSumProgram.run values = decide (values.sum = 1) := by
  simp [rationalUnitSumProgram, rationalNonzeroProgram_run,
    sub_eq_zero]

/-- Check nonnegativity and normalization of a framed rational vector. -/
noncomputable def rationalSimplexWitnessProgram :
    Program (List ℚ) Bool QL boolBitEncoding :=
  andBoolProgram.comp
    (rationalAllNonnegativeProgram.fanout rationalUnitSumProgram)

end SymPlGH.Complexity.Structured
