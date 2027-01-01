module

public import SymPlGH.Problem.TwoSorted.TwoSortedGramGadgetOfficialWordProgram
public import SymPlGH.Problem.GraphMatrix.GraphMatrixActiveIsolateUnaryProgram
public import SymPlGH.Reduction.ProgramRecoveryFiniteQuery
public import PlanarHom.FixedPowerMachines
public import PlanarHom.FixedFieldArithmeticMachines
public import PlanarHom.LocalProgramBridge
public import PlanarHom.MachinePairing
public import PlanarHom.SourceUnaryRecode

/-!
# Exact-field recovery for the two-centre Gram query

The active-vertex query omits declared source isolates. The source-paid
isolate counter supplies the exponent for the fixed number of left
colours. This packet computes the exact correction on rational
coordinates of the supplied fixed number field.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open SymPlGH
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.GraphMatrix
open PlanarHom.Complexity

abbrev TwoSortedGramGadgetExactRecovery.FieldBits (field : ExactFieldPresentation) :=
  (numberFieldEncoding field.planarHomBasis).toFinEncoding
open TwoSortedGramGadgetExactRecovery

abbrev RecoveryBits (field : ExactFieldPresentation) :=
  prodBitEncoding bitEncoding (FieldBits field)

theorem fp_pairIsolatePower
    (field : ExactFieldPresentation) (leftColours : ℕ) :
    FP (BitEncoding.ofLocal (RecoveryBits field))
      (numberFieldEncoding field.planarHomBasis)
      (fun pair : Code × field.K =>
        (leftColours : field.K) ^
          printedIsolateCountProgram.run pair.1) := by
  let E := numberFieldEncoding field.planarHomBasis
  let I := BitEncoding.ofLocal (RecoveryBits field)
  have hsource : FP I (BitEncoding.ofLocal bitEncoding)
      (Prod.fst : Code × field.K → Code) :=
    FP.ofLocalProgram (projectFirst bitEncoding (FieldBits field))
  have hcount : FP (BitEncoding.ofLocal bitEncoding)
      BitEncoding.unaryNat printedIsolateCountProgram.run :=
    (FP.ofLocalProgram printedIsolateCountUnaryProgram).comp
      PlanarHom.SourceUnaryRecode.fp_recode
  exact (hsource.comp hcount).comp
    (PlanarHom.FixedPowerMachines.fp_power
      field.planarHomBasis (leftColours : field.K))

theorem TwoSortedGramGadgetExactRecovery.fp_pairAnswer
    (field : ExactFieldPresentation) :
    FP (BitEncoding.ofLocal (RecoveryBits field))
      (numberFieldEncoding field.planarHomBasis)
      (Prod.snd : Code × field.K → field.K) := by
  exact (FP.ofLocalProgram
    (projectSecond bitEncoding (FieldBits field))).transportOutput
      (by intro _; rfl)

/-- The original graph's exact value is reconstructed from one active
query answer by a standard polynomial-time fixed-field machine. -/
noncomputable def gramTwoCentreExactRecoveryProgram
    (field : ExactFieldPresentation) (leftColours : ℕ) :
    Program (Code × field.K) field.K
      (RecoveryBits field) (FieldBits field) := by
  let I := BitEncoding.ofLocal (RecoveryBits field)
  let E := numberFieldEncoding field.planarHomBasis
  have hpower := fp_pairIsolatePower field leftColours
  have hanswer := fp_pairAnswer field
  have hmul : FP I E
      (fun pair : Code × field.K =>
        (leftColours : field.K) ^
          printedIsolateCountProgram.run pair.1 * pair.2) :=
    (hpower.pair hanswer).comp
      (PlanarHom.FixedFieldArithmetic.fp_multiplication
        field.planarHomBasis)
  exact Program.ofPolytime (RecoveryBits field) (FieldBits field)
    (fun pair => (leftColours : field.K) ^
      printedIsolateCountProgram.run pair.1 * pair.2) hmul

/-- Running `gramTwoCentreExactRecoveryProgram` on `(source, answer)` returns `(leftColours :
    field.K) ^ printedIsolateCountProgram.run source * answer`. -/
@[simp] theorem gramTwoCentreExactRecoveryProgram_run
    (field : ExactFieldPresentation) (leftColours : ℕ)
    (source : Code) (answer : field.K) :
    (gramTwoCentreExactRecoveryProgram field leftColours).run
        (source, answer) =
      (leftColours : field.K) ^
        printedIsolateCountProgram.run source * answer := by
  unfold gramTwoCentreExactRecoveryProgram
  simp [Program.ofPolytime]

end SymPlGH.TwoSorted
