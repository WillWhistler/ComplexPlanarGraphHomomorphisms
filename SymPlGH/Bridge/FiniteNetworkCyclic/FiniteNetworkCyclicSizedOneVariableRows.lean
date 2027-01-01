module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSizedZeroSolver
public import SymPlGH.Complexity.Structured.NaturalListSum
public import SymPlGH.Complexity.Structured.NaturalMultiplication
public import SymPlGH.Complexity.Structured.NaturalDivision

/-!
# One-variable fixed-cyclic row evaluation

For a valid one-variable system, all term indices are zero. A row
then evaluates as the sum of its printed coefficients times the
candidate residue. This standard-TM2 program handles arbitrarily
many repeated terms and rows.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity SymPlGH.Complexity.Structured

abbrev FiniteNetworkCyclicSizedOneVariableRows.N := natBitEncoding
open FiniteNetworkCyclicSizedOneVariableRows
abbrev FiniteNetworkCyclicSizedOneVariableRows.Pair := prodBitEncoding N N
abbrev FiniteNetworkCyclicSizedOneVariableRows.Terms := listBitEncoding Pair
abbrev FiniteNetworkCyclicSizedOneVariableRows.Equation := prodBitEncoding Terms N
abbrev FiniteNetworkCyclicSizedOneVariableRows.Equations := listBitEncoding Equation

/-- Sum the numeric coefficients of one sparse row, counting repeated
variable entries with multiplicity. -/
def rowCoefficientSum (row : List (ℕ × ℕ) × ℕ) : ℕ :=
  (row.1.map Prod.snd).sum

/-- Source-paid coefficient sum of a complete framed sparse row. -/
noncomputable def cyclicRowCoefficientSumProgram :
    Program (List (ℕ × ℕ) × ℕ) ℕ
      Equation N := by
  let terms : Program _ (List (ℕ × ℕ))
      Equation Terms :=
    projectFirst Terms N
  let coefficients : Program _ (List ℕ)
      Terms (listBitEncoding N) :=
    mapFramedList (projectSecond N N)
  exact naturalListSum.comp (coefficients.comp terms)

/-- The coefficient sum program sums the coefficients of a row. -/
@[simp] theorem cyclicRowCoefficientSumProgram_run
    (row : List (ℕ × ℕ) × ℕ) :
    cyclicRowCoefficientSumProgram.run row =
      rowCoefficientSum row := by
  simp only [cyclicRowCoefficientSumProgram,
    Program.comp_run, projectFirst_run,
    mapFramedList_run, naturalListSum_run,
    rowCoefficientSum]
  congr 1

/-- Costed row test for one fixed numeric candidate. The modulus and
candidate are compiled into the program. -/
noncomputable def cyclicOneVariableRowProgram
    (modulus candidate : ℕ) :
    Program (List (ℕ × ℕ) × ℕ) Bool
      Equation boolBitEncoding := by
  let coefficientSum := cyclicRowCoefficientSumProgram
  let fixedCandidate : Program _ ℕ Equation N :=
    constant Equation N candidate
  let product : Program _ ℕ Equation N :=
    multiplication.comp
      (coefficientSum.fanout fixedCandidate)
  let fixedModulus : Program _ ℕ Equation N :=
    constant Equation N modulus
  let remainder : Program _ ℕ Equation N :=
    (projectSecond N N).comp
      (naturalDivMod.comp
        (product.fanout fixedModulus))
  let target : Program _ ℕ Equation N :=
    projectSecond Terms N
  exact equal.comp (remainder.fanout target)

/-- The one-variable row test checks the candidate against the summed coefficient. -/
@[simp] theorem cyclicOneVariableRowProgram_run
    (modulus candidate : ℕ)
    (row : List (ℕ × ℕ) × ℕ) :
    (cyclicOneVariableRowProgram
      modulus candidate).run row =
        decide ((rowCoefficientSum row * candidate) %
          modulus = row.2) := by
  simp [cyclicOneVariableRowProgram]

/-- Test all source rows for a fixed candidate. -/
noncomputable def cyclicOneVariableRowsProgram
    (modulus candidate : ℕ) :
    Program (List (List (ℕ × ℕ) × ℕ)) Bool
      Equations boolBitEncoding :=
  allBoolFramedListProgram.comp
    (mapFramedList
      (cyclicOneVariableRowProgram modulus candidate))

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
