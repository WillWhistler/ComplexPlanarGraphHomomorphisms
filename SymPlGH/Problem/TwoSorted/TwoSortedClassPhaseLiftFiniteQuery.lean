module

public import SymPlGH.Problem.TwoSorted.TwoSortedClassPhaseLiftFieldedValue
public import SymPlGH.Problem.TwoSorted.TwoSortedTwinLiftFiniteQuery

/-!
# Costed right-class phase-lift query

The graph and unary mark word are copied exactly to the uniform
right-class lift. A source-paid fixed-field machine divides the answer
by the number of fibre colours raised to the right vertex count.
The source promise requires right degrees divisible by the supplied
phase order, independently of the fibre cardinality.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open PlanarHom.Complexity
open SymPlGH
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

abbrev ClassFieldBits (field : ExactFieldPresentation) :=
  (numberFieldEncoding field.planarHomBasis).toFinEncoding

/-- The right-class lift preserves the literal public graph and mark
word; only its fixed palette tables change. -/
theorem encodeFieldedInput_rightClassPhaseLift
    {l t : ℕ} (Q : Presentation l t)
    (n : ℕ) (omega : Fin t → Fin n → Q.field.K)
    (input : FieldedInput Q) :
    encodeFieldedInput (rightClassPhaseLiftPresentation Q n omega)
      (rightClassPhaseLiftInput Q n omega input) =
    encodeFieldedInput Q input := by
  simp [encodeFieldedInput, rightClassPhaseLiftInput, List.map_map]
  rfl

/-- Copy the exact official query word to the finite right-class lift
with a standard polynomial-time bit machine. -/
def rightClassPhaseLiftInputProgram
    {l t : ℕ} (Q : Presentation l t)
    (n : ℕ) (omega : Fin t → Fin n → Q.field.K) :
    Program (FieldedInput Q)
      (FieldedInput (rightClassPhaseLiftPresentation Q n omega))
      (fieldedInputBits Q)
      (fieldedInputBits
        (rightClassPhaseLiftPresentation Q n omega)) := by
  let source := fieldedInputBits Q
  let target := fieldedInputBits
    (rightClassPhaseLiftPresentation Q n omega)
  apply Program.ofEncodedWord target (encodeAsBits source)
    (rightClassPhaseLiftInput Q n omega)
  intro input
  simpa [source, target, fieldedInputBits,
    SymPlGH.Bridge.bitizedEncoding_encode] using
    congrArg SymPlGH.Bridge.encodeAlphabetWord
      (encodeFieldedInput_rightClassPhaseLift Q n omega input).symm

/-- Running `rightClassPhaseLiftInputProgram` on `input` returns `rightClassPhaseLiftInput Q n
    omega input`. -/
@[simp] theorem rightClassPhaseLiftInputProgram_run
    {l t : ℕ} (Q : Presentation l t)
    (n : ℕ) (omega : Fin t → Fin n → Q.field.K)
    (input : FieldedInput Q) :
    (rightClassPhaseLiftInputProgram Q n omega).run input =
      rightClassPhaseLiftInput Q n omega input := rfl

/-- The right-fibre scalar has polynomial bit cost in the source
word; the exponent is the physical right vertex count. -/
theorem fp_rightClassScalar
    {l t : ℕ} (Q : Presentation l t) (n : ℕ) :
    FP (BitEncoding.ofLocal (fieldedInputBits Q))
      (numberFieldEncoding Q.field.planarHomBasis)
      (fun input : FieldedInput Q =>
        (n : Q.field.K) ^ input.graph.val.rightVertices) := by
  exact (fp_phaseLiftScalar Q 1 n).congr (by intro input; simp)

/-- Answer division is a standard polynomial-time fixed-field
program on the degree-promised source and one oracle answer. -/
def rightClassPhaseAnswerRecoveryProgram
    {l t : ℕ} (Q : Presentation l t)
    (m n : ℕ) :
    Program (PhaseInput Q 1 m × Q.field.K) Q.field.K
      (prodBitEncoding (phaseInputBits Q 1 m) (ClassFieldBits Q.field))
      (ClassFieldBits Q.field) := by
  let I := phaseInputBits Q 1 m
  let V := ClassFieldBits Q.field
  let E := BitEncoding.ofLocal (prodBitEncoding I V)
  let F := numberFieldEncoding Q.field.planarHomBasis
  have hsource : FP E (BitEncoding.ofLocal I)
      (Prod.fst : PhaseInput Q 1 m × Q.field.K → PhaseInput Q 1 m) :=
    FP.ofLocalProgram (projectFirst I V)
  have hanswer : FP E F
      (Prod.snd : PhaseInput Q 1 m × Q.field.K → Q.field.K) :=
    (FP.ofLocalProgram (projectSecond I V)).transportOutput
      (by intro _; rfl)
  have hscalar : FP (BitEncoding.ofLocal I) F
      (fun input : PhaseInput Q 1 m =>
        (n : Q.field.K) ^ input.val.graph.val.rightVertices) :=
    FP.transportInput Subtype.val (by intro _; rfl)
      (fp_rightClassScalar Q n)
  have hdivide : FP E F
      (fun pair : PhaseInput Q 1 m × Q.field.K =>
        pair.2 / (n : Q.field.K) ^ pair.1.val.graph.val.rightVertices) :=
    (hanswer.pair (hsource.comp hscalar)).comp
      (PlanarHom.FixedFieldArithmetic.fp_division
        Q.field.planarHomBasis)
  exact Program.ofPolytime _ _ _ hdivide

/-- Running `rightClassPhaseAnswerRecoveryProgram` on `(source, answer)` returns `answer / (n :
    Q.field.K) ^ source.val.graph.val.rightVertices`. -/
@[simp] theorem rightClassPhaseAnswerRecoveryProgram_run
    {l t : ℕ} (Q : Presentation l t)
    (m n : ℕ) (source : PhaseInput Q 1 m)
    (answer : Q.field.K) :
    (rightClassPhaseAnswerRecoveryProgram Q m n).run
      (source, answer) =
        answer / (n : Q.field.K) ^ source.val.graph.val.rightVertices := rfl

end SymPlGH.TwoSorted
