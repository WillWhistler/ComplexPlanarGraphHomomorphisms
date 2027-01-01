module

public import SymPlGH.Problem.TwoSorted.TwoSortedTwinLiftFieldedValue
public import SymPlGH.Problem.TwoSorted.TwoSortedFieldedRecordProgram
public import SymPlGH.Complexity.Structured.EncodedWordLift
public import SymPlGH.Complexity.Structured.EncodeAsBits
public import SymPlGH.Problem.TwoSorted.TwoSortedConnectedTotalRouting
public import SymPlGH.Reduction.ProgramRecoveryFiniteQuery
public import PlanarHom.FixedPowerMachines
public import PlanarHom.SourceUnaryRecode
public import SymPlGH.Problem.TwoSorted.TwoSortedFieldedAdaptiveHardness
public import SymPlGH.Reduction.StructuredFiniteQueryFP

/-!
# Costed two-shore phase twin-lift query

On the degree-divisible subproblem of a fixed fielded two-sorted
palette, one official query to the finite phase-lifted palette has
value equal to the source value times a nonzero scalar. The graph and
mark word are copied byte for byte. Both shore counts, their fixed
field powers, and the exact answer division have polynomial-time
standard-TM2 programs.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open PlanarHom.Complexity
open SymPlGH
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

/-- The phase lift keeps the encoding. -/
theorem encodeFieldedInput_phaseLift
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (leftOrder rightOrder : ℕ)
    (leftRoot rightRoot : P.field.K)
    (input : FieldedInput P) :
    encodeFieldedInput
      (phaseLiftPresentation P leftOrder rightOrder
        leftRoot rightRoot)
      (phaseLiftInput P leftOrder rightOrder
        leftRoot rightRoot input) =
    encodeFieldedInput P input := by
  simp [encodeFieldedInput, phaseLiftInput, List.map_map]
  rfl

/-- The polynomial-time program sending `input` to `phaseLiftInput P leftOrder rightOrder leftRoot
    rightRoot input`. -/
noncomputable def phaseLiftInputProgram
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (leftOrder rightOrder : ℕ)
    (leftRoot rightRoot : P.field.K) :
    Program
      (FieldedInput P)
      (FieldedInput (phaseLiftPresentation P
        leftOrder rightOrder leftRoot rightRoot))
      (fieldedInputBits P)
      (fieldedInputBits
        (phaseLiftPresentation P leftOrder rightOrder
          leftRoot rightRoot)) := by
  let source := fieldedInputBits P
  let target := fieldedInputBits
    (phaseLiftPresentation P leftOrder rightOrder
      leftRoot rightRoot)
  apply Program.ofEncodedWord
    target (encodeAsBits source)
    (phaseLiftInput P leftOrder rightOrder leftRoot rightRoot)
  intro input
  simpa [source, target, fieldedInputBits,
    SymPlGH.Bridge.bitizedEncoding_encode] using
    congrArg SymPlGH.Bridge.encodeAlphabetWord
      (encodeFieldedInput_phaseLift P leftOrder rightOrder
        leftRoot rightRoot input).symm

/-- Running `phaseLiftInputProgram` on `input` returns `phaseLiftInput P leftOrder rightOrder
    leftRoot rightRoot input`. -/
@[simp] theorem phaseLiftInputProgram_run
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (leftOrder rightOrder : ℕ)
    (leftRoot rightRoot : P.field.K)
    (input : FieldedInput P) :
    (phaseLiftInputProgram P leftOrder rightOrder
      leftRoot rightRoot).run input =
    phaseLiftInput P leftOrder rightOrder leftRoot rightRoot input := rfl

/-- Computing the phase lift scalar of a fielded input is in polynomial time. -/
theorem fp_phaseLiftScalar
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (leftOrder rightOrder : ℕ) :
    FP (BitEncoding.ofLocal (fieldedInputBits P))
      (numberFieldEncoding P.field.planarHomBasis)
      (fun input : FieldedInput P =>
        (leftOrder : P.field.K) ^ input.graph.val.leftVertices *
          (rightOrder : P.field.K) ^ input.graph.val.rightVertices) := by
  let E := BitEncoding.ofLocal (fieldedInputBits P)
  let F := numberFieldEncoding P.field.planarHomBasis
  let graph :=
    PlaneInput.publicToNumericProgram.comp (fieldedGraphProgram P)
  have hgraph (input : FieldedInput P) :
      graph.run input = input.graph.val := by
    change PlaneInput.publicToNumericProgram.run
      ((fieldedGraphProgram P).run input) = input.graph.val
    rw [fieldedGraphProgram_run]
    rfl
  have hleft : FP E BitEncoding.unaryNat
      (fun input : FieldedInput P => input.graph.val.leftVertices) := by
    have h := FP.ofLocalProgram (GraphCode.leftCountProgram.comp graph)
    have h0 := h.comp PlanarHom.SourceUnaryRecode.fp_recode
    exact h0.congr (by intro input; simp [hgraph])
  have hright : FP E BitEncoding.unaryNat
      (fun input : FieldedInput P => input.graph.val.rightVertices) := by
    have h := FP.ofLocalProgram (GraphCode.rightCountProgram.comp graph)
    have h0 := h.comp PlanarHom.SourceUnaryRecode.fp_recode
    exact h0.congr (by intro input; simp [hgraph])
  have hleftPower : FP E F
      (fun input : FieldedInput P =>
        (leftOrder : P.field.K) ^ input.graph.val.leftVertices) :=
    hleft.comp (PlanarHom.FixedPowerMachines.fp_power
      P.field.planarHomBasis (leftOrder : P.field.K))
  have hrightPower : FP E F
      (fun input : FieldedInput P =>
        (rightOrder : P.field.K) ^ input.graph.val.rightVertices) :=
    hright.comp (PlanarHom.FixedPowerMachines.fp_power
      P.field.planarHomBasis (rightOrder : P.field.K))
  exact (hleftPower.pair hrightPower).comp
    (PlanarHom.FixedFieldArithmetic.fp_multiplication
      P.field.planarHomBasis)

/-- Every left degree is divisible by the left order and every right degree by the right order. -/
def PhaseDegree
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (leftOrder rightOrder : ℕ)
    (input : FieldedInput P) : Prop :=
  (∀ v : Fin input.graph.val.leftVertices,
    leftOrder ∣ input.graph.val.leftDegree v) ∧
  (∀ v : Fin input.graph.val.rightVertices,
    rightOrder ∣ input.graph.val.rightDegree v)

/-- The fielded inputs satisfying the phase degree condition. -/
abbrev PhaseInput
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (leftOrder rightOrder : ℕ) :=
  {input : FieldedInput P // PhaseDegree P leftOrder rightOrder input}

/-- The bit encoding of `PhaseInput P leftOrder rightOrder`. -/
noncomputable def phaseInputBits
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (leftOrder rightOrder : ℕ) :
    SymPlGH.BitEncoding (PhaseInput P leftOrder rightOrder) :=
  (fieldedInputBits P).restrict (PhaseDegree P leftOrder rightOrder)

/-- The value of a phase input. -/
noncomputable def phaseValue
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    {leftOrder rightOrder : ℕ}
    (input : PhaseInput P leftOrder rightOrder) : P.field.K :=
  fieldedValue P input.val

/-- The polynomial-time program sending `input` to `phaseLiftInput P leftOrder rightOrder leftRoot
    rightRoot input.val`. -/
noncomputable def phaseLiftPromisedInputProgram
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (leftOrder rightOrder : ℕ)
    (leftRoot rightRoot : P.field.K) :
    Program (PhaseInput P leftOrder rightOrder)
      (FieldedInput (phaseLiftPresentation P
        leftOrder rightOrder leftRoot rightRoot))
      (phaseInputBits P leftOrder rightOrder)
      (fieldedInputBits (phaseLiftPresentation P
        leftOrder rightOrder leftRoot rightRoot)) :=
  (phaseLiftInputProgram P leftOrder rightOrder
    leftRoot rightRoot).restrictInput
      (predicate := PhaseDegree P leftOrder rightOrder)

/-- Running `phaseLiftPromisedInputProgram` on `input` returns `phaseLiftInput P leftOrder
    rightOrder leftRoot rightRoot input.val`. -/
@[simp] theorem phaseLiftPromisedInputProgram_run
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (leftOrder rightOrder : ℕ)
    (leftRoot rightRoot : P.field.K)
    (input : PhaseInput P leftOrder rightOrder) :
    (phaseLiftPromisedInputProgram P leftOrder rightOrder
      leftRoot rightRoot).run input =
    phaseLiftInput P leftOrder rightOrder
      leftRoot rightRoot input.val := by
  rfl

noncomputable abbrev TwoSortedTwinLiftFiniteQuery.FieldBits (P : ExactFieldPresentation) :=
  (numberFieldEncoding P.planarHomBasis).toFinEncoding
open TwoSortedTwinLiftFiniteQuery

/-- The program computing the scalar of the phase lift of a phase input. -/
noncomputable def phaseLiftPromisedScalarProgram
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (leftOrder rightOrder : ℕ) :
    Program (PhaseInput P leftOrder rightOrder) P.field.K
      (phaseInputBits P leftOrder rightOrder)
      (FieldBits P.field) := by
  let base : Program (FieldedInput P) P.field.K
      (fieldedInputBits P) (FieldBits P.field) :=
    Program.ofPolytime _ _ _ (fp_phaseLiftScalar P leftOrder rightOrder)
  exact base.restrictInput (predicate := PhaseDegree P leftOrder rightOrder)

/-- The promised scalar is the orders raised to the shore sizes. -/
@[simp] theorem phaseLiftPromisedScalarProgram_run
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (leftOrder rightOrder : ℕ)
    (input : PhaseInput P leftOrder rightOrder) :
    (phaseLiftPromisedScalarProgram P leftOrder rightOrder).run input =
    (leftOrder : P.field.K) ^ input.val.graph.val.leftVertices *
      (rightOrder : P.field.K) ^ input.val.graph.val.rightVertices := rfl

theorem fp_phaseLiftDivide
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (leftOrder rightOrder : ℕ) :
    FP (BitEncoding.ofLocal (SymPlGH.prodBitEncoding
        (phaseInputBits P leftOrder rightOrder) (FieldBits P.field)))
      (numberFieldEncoding P.field.planarHomBasis)
      (fun pair : PhaseInput P leftOrder rightOrder × P.field.K =>
        pair.2 /
          ((leftOrder : P.field.K) ^ pair.1.val.graph.val.leftVertices *
            (rightOrder : P.field.K) ^ pair.1.val.graph.val.rightVertices)) := by
  let I := phaseInputBits P leftOrder rightOrder
  let V := FieldBits P.field
  let F := numberFieldEncoding P.field.planarHomBasis
  let E := BitEncoding.ofLocal (SymPlGH.prodBitEncoding I V)
  have hsource : FP E (BitEncoding.ofLocal I)
      (Prod.fst : PhaseInput P leftOrder rightOrder × P.field.K →
        PhaseInput P leftOrder rightOrder) :=
    FP.ofLocalProgram (projectFirst I V)
  have hanswer : FP E F
      (Prod.snd : PhaseInput P leftOrder rightOrder × P.field.K →
        P.field.K) :=
    (FP.ofLocalProgram (projectSecond I V)).transportOutput
      (by intro _; rfl)
  have hscale : FP (BitEncoding.ofLocal I) F
      (fun input : PhaseInput P leftOrder rightOrder =>
        (leftOrder : P.field.K) ^ input.val.graph.val.leftVertices *
          (rightOrder : P.field.K) ^ input.val.graph.val.rightVertices) :=
    FP.transportInput Subtype.val (by intro _; rfl)
      (fp_phaseLiftScalar P leftOrder rightOrder)
  exact (hanswer.pair (hsource.comp hscale)).comp
    (PlanarHom.FixedFieldArithmetic.fp_division
      P.field.planarHomBasis)

/-- The program recovering the value of a phase input from the answer of its lifted query. -/
noncomputable def phaseLiftAnswerRecoveryProgram
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (leftOrder rightOrder : ℕ) :
    Program (PhaseInput P leftOrder rightOrder × P.field.K)
      P.field.K
      (SymPlGH.prodBitEncoding
        (phaseInputBits P leftOrder rightOrder) (FieldBits P.field))
      (FieldBits P.field) :=
  Program.ofPolytime _ _ _ (fp_phaseLiftDivide P leftOrder rightOrder)

/-- The recovery divides the answer by the promised scalar. -/
@[simp] theorem phaseLiftAnswerRecoveryProgram_run
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (leftOrder rightOrder : ℕ)
    (pair : PhaseInput P leftOrder rightOrder × P.field.K) :
    (phaseLiftAnswerRecoveryProgram P leftOrder rightOrder).run pair =
      pair.2 /
        ((leftOrder : P.field.K) ^ pair.1.val.graph.val.leftVertices *
          (rightOrder : P.field.K) ^ pair.1.val.graph.val.rightVertices) := rfl

end SymPlGH.TwoSorted
