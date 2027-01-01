module

public import SymPlGH.Problem.Nonplanar.NonplanarCSPPurificationReverseReduction
public import SymPlGH.Problem.Nonplanar.NonplanarOpenCSPHardness
public import SymPlGH.Problem.Nonplanar.NonplanarCSPCoordinateOutputSize
public import SymPlGH.Reduction.StructuredAdaptiveGuardedBoundsDerived
public import SymPlGH.Problem.CheckedCSPEncodingComparison
public import SymPlGH.Bridge.Challenge.ChallengeValueMachine
public import SymPlGH.Reduction.StructuredFiniteQuery
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Problem.Nonplanar.NonplanarCSPCandidateGrid
public import SymPlGH.Statement.FieldPowerProgram
public import SymPlGH.Complexity.Structured.ProductRouting
public import SymPlGH.Complexity.Structured.UnaryRange
public import SymPlGH.Complexity.Structured.OfPolytime
public import SymPlGH.Bridge.Challenge.ChallengeFieldArithmetic
public import SymPlGH.Reduction.ProgramRecoveryFiniteQuery

/-!
# Uniform table scaling in a checked finite CSP language

Multiplying each local table entry by one fixed exact scalar multiplies
the whole partition value by that scalar to the number of constraint
occurrences. The count comes from the physical checked CSP word.
-/

@[expose] public section

namespace SymPlGH.Problem

open scoped Classical BigOperators
open SymPlGH.Statement
open SymPlGH.Bridge
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

variable {d : ℕ}

/-- Uniformly scale every local signature of one finite language. -/
def WeightedLanguage.scaleValues
    {F : Type*} [CommSemiring F]
    (L : WeightedLanguage F d) (scalar : F) :
    WeightedLanguage F d :=
  L.mapValues (fun value => scalar * value)

/-- Each constraint occurrence contributes one copy of the scalar. -/
theorem CSP.RawInstance.assignmentWeight_scaleValues
    {F : Type*} [CommSemiring F]
    (L : WeightedLanguage F d)
    (scalar : F)
    (code : CSP.RawInstance)
    (hwell : code.WellFormed L.toIndexedArityFamily)
    (assignment : Fin code.variableCount → Fin d) :
    (code.denoteWeighted (L.scaleValues scalar) hwell).assignmentWeight
        assignment =
      scalar ^ code.constraints.length *
        (code.denoteWeighted L hwell).assignmentWeight assignment := by
  change
    (∏ constraint : Fin code.constraints.length,
      scalar * L.signature (code.labelAt hwell constraint)
        (fun port => assignment
          (code.variableAt hwell constraint port))) =
      scalar ^ code.constraints.length *
        (∏ constraint : Fin code.constraints.length,
          L.signature (code.labelAt hwell constraint)
            (fun port => assignment
              (code.variableAt hwell constraint port)))
  simp [Finset.prod_mul_distrib]

/-- A checked code's scaled-language partition value is the original
value multiplied by the scalar to the physical constraint count. -/
theorem CSP.RawInstance.partitionFunction_scaleValues
    {F : Type*} [CommSemiring F]
    (L : WeightedLanguage F d)
    (scalar : F)
    (code : CSP.RawInstance)
    (hwell : code.WellFormed L.toIndexedArityFamily) :
    (code.denoteWeighted (L.scaleValues scalar) hwell).partitionFunction =
      scalar ^ code.constraints.length *
        (code.denoteWeighted L hwell).partitionFunction := by
  unfold CSP.WeightedInstance.partitionFunction
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro assignment _
  exact CSP.RawInstance.assignmentWeight_scaleValues
    L scalar code hwell assignment

/-- The checked code's raw constraint-list length is available as a
source-paid unary standard-TM2 output. -/
noncomputable def checkedRawCSPConstraintCountProgram
    {F : Type*} (L : WeightedLanguage F d) :
    Program (CheckedRawCSP L) ℕ
      (checkedRawCSPBitEncoding L) unaryNatBitEncoding := by
  let raw := CSP.RawInstance.constraintCountUnaryProgram
  have hpoly : PolytimeComputable
      (checkedRawCSPBitEncoding L) unaryNatBitEncoding
      (fun input : CheckedRawCSP L => input.val.constraints.length) := by
    apply PolytimeComputable.transport_encoding
      (inputMap := fun input : CheckedRawCSP L => input.val)
      (function := fun input : CheckedRawCSP L =>
        input.val.constraints.length)
      (raw := raw.polytime)
    · intro input
      rfl
    · intro input
      rfl
  exact Program.ofPolytime
    (checkedRawCSPBitEncoding L) unaryNatBitEncoding
    (fun input : CheckedRawCSP L => input.val.constraints.length)
    hpoly

/-- Running `checkedRawCSPConstraintCountProgram` on `input` returns
    `input.val.constraints.length`. -/
@[simp] theorem checkedRawCSPConstraintCountProgram_run
    {F : Type*} (L : WeightedLanguage F d)
    (input : CheckedRawCSP L) :
    (checkedRawCSPConstraintCountProgram L).run input =
      input.val.constraints.length := rfl

/-- Multiply one fixed-field oracle answer by the scalar contribution
of every source constraint, using only the physical checked input. -/
noncomputable def scaleCheckedCSPAnswerProgram
    (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (scalar : P.K) :
    Program (CheckedRawCSP L × P.K) P.K
      (prodBitEncoding (checkedRawCSPBitEncoding L)
        P.bitEncoding) P.bitEncoding := by
  let I := checkedRawCSPBitEncoding L
  let input := prodBitEncoding I P.bitEncoding
  let query : Program (CheckedRawCSP L × P.K)
      (CheckedRawCSP L) input I :=
    projectFirst I P.bitEncoding
  let answer : Program (CheckedRawCSP L × P.K)
      P.K input P.bitEncoding :=
    projectSecond I P.bitEncoding
  let count := (checkedRawCSPConstraintCountProgram L).comp query
  let markers := unaryMarkers.comp count
  let scalarValue : Program (CheckedRawCSP L × P.K)
      P.K input P.bitEncoding :=
    constant input P.bitEncoding scalar
  let power := P.fieldPowerMarkersProgram.comp
    (scalarValue.fanout markers)
  exact P.multiplicationProgram.comp (power.fanout answer)

/-- The scale program multiplies the answer by the scalar raised to the number of constraints of
    the instance. -/
@[simp] theorem scaleCheckedCSPAnswerProgram_run
    (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (scalar : P.K)
    (input : CheckedRawCSP L)
    (answer : P.K) :
    (scaleCheckedCSPAnswerProgram P L scalar).run
        (input, answer) =
      scalar ^ input.val.constraints.length * answer := by
  simp [scaleCheckedCSPAnswerProgram, unaryMarkers]

/-- A uniformly scaled checked CSP reduces by one identical query
to the unscaled fixed language. The correction is computed by the
source-paid field power program. -/
noncomputable def checkedRawCSPScaleStructuredFiniteQuery
    (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (scalar : P.K) :
    StructuredFiniteQuery
      (checkedRawCSPBitEncoding (L.scaleValues scalar))
      (checkedRawCSPBitEncoding L)
      P.bitEncoding P.bitEncoding
      (checkedRawCSPPartition (L.scaleValues scalar))
      (checkedRawCSPPartition L) :=
  ({ transformProgram :=
       Program.identity (checkedRawCSPBitEncoding L)
     recoverProgram :=
       scaleCheckedCSPAnswerProgram P (L.scaleValues scalar) scalar
     correct := fun source => by
       rw [scaleCheckedCSPAnswerProgram_run]
       change scalar ^ source.val.constraints.length *
           (source.val.denoteWeighted L source.property).partitionFunction =
         (source.val.denoteWeighted
           (L.scaleValues scalar) source.property).partitionFunction
       exact (CSP.RawInstance.partitionFunction_scaleValues
         L scalar source.val source.property).symm } :
    ProgramRecovery
      (checkedRawCSPBitEncoding (L.scaleValues scalar))
      (checkedRawCSPBitEncoding L)
      P.bitEncoding P.bitEncoding
      (checkedRawCSPPartition (L.scaleValues scalar))
      (checkedRawCSPPartition L)).toStructuredFiniteQuery 0

/-- Adaptive hardness of a uniformly scaled finite CSP language
transports to the original fixed language with its exact coordinate
answer bound. -/
theorem checkedRawCSPStructuredTuringHard_of_scaled
    (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (scalar : P.K)
    (hscaled : CheckedRawCSPStructuredTuringHard
      P (L.scaleValues scalar)) :
    CheckedRawCSPStructuredTuringHard P L := by
  intro problem
  obtain ⟨outer⟩ := hscaled problem
  have hquery : StructuredFiniteQuery
      (CSP.RawInstance.checkedComplexityBitEncoding
        (L.scaleValues scalar).toIndexedArityFamily)
      (CSP.RawInstance.checkedComplexityBitEncoding
        L.toIndexedArityFamily)
      P.bitEncoding P.bitEncoding
      (checkedRawCSPPartition (L.scaleValues scalar))
      (checkedRawCSPPartition L) := by
    simpa only [checkedRawCSPBitEncoding_eq_checkedComplexity]
      using checkedRawCSPScaleStructuredFiniteQuery P L scalar
  exact ⟨outer.compOfOracleOutputSize hquery []
    (checkedRawCSP_coordinatePolynomialOutputSize P L)⟩

end SymPlGH.Problem
