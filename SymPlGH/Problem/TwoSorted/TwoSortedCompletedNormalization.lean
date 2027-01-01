module

public import SymPlGH.Problem.TwoSorted.TwoSortedTwinPhaseCompletion
public import SymPlGH.Bridge.Challenge.ChallengeFieldListProduct
public import SymPlGH.Reduction.ProgramRecoveryFiniteQuery

/-!
# Normalized completed twin moments

Each full residue has a fixed nonzero divisor. At an active residue
the divisor is a reference nonzero class moment. At an inactive
residue it is one. The normalized palette keeps the edge table and
the residue law. Its official value differs by one divisor at each
declared vertex, including isolated vertices.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open SymPlGH
open SymPlGH.Bridge
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact
open scoped BigOperators

def referenceClass {I : Type*} (support : Set I) : Option I := by
  classical
  exact if h : support.Nonempty then some (Classical.choose h) else none

/-- Choose the reference class from the nonzero support of the moment
table. The choice depends only on the class labels in that support. -/
def referenceMomentDivisor {I K : Type*} [Field K] (moment : I → K) : K :=
  ((referenceClass {i | moment i ≠ 0}).map moment).getD 1

private theorem referenceMomentDivisor_ne_zero {I K : Type*} [Field K] (moment : I → K) :
    referenceMomentDivisor moment ≠ 0 := by
  classical
  by_cases h : ({i | moment i ≠ 0} : Set I).Nonempty
  · have hmoment : moment (Classical.choose h) ≠ 0 := Classical.choose_spec h
    simpa only [referenceMomentDivisor, referenceClass, dite_eq_left h,
      Option.map_some, Option.getD_some] using hmoment
  · simp only [referenceMomentDivisor, referenceClass, dite_eq_right h,
      Option.map_none, Option.getD_none]
    exact one_ne_zero

private theorem referenceMomentDivisor_eq_moment {I K : Type*} [Field K] (moment : I → K)
    (h : ∃ i, moment i ≠ 0) :
    ∃ i, moment i ≠ 0 ∧ referenceMomentDivisor moment = moment i := by
  have hs : ({i | moment i ≠ 0} : Set I).Nonempty := h
  exact ⟨Classical.choose hs, Classical.choose_spec hs, by
    simp only [referenceMomentDivisor, referenceClass, dite_eq_left hs, Option.map_some,
      Option.getD_some]⟩

def retableResidueInput
    {a b : ℕ} {P Q : Presentation a b} {R : ResiduePalette P} {S : ResiduePalette Q}
    (leftLength : P.leftFields.length = Q.leftFields.length)
    (rightLength : P.rightFields.length = Q.rightFields.length)
    (leftLaw : ∀ m degree, R.left_grade m = degree % R.leftOrder →
      S.left_grade (Fin.cast leftLength m) = degree % S.leftOrder)
    (rightLaw : ∀ m degree, R.right_grade m = degree % R.rightOrder →
      S.right_grade (Fin.cast rightLength m) = degree % S.rightOrder)
    (input : SingleResidueInput R) : SingleResidueInput S :=
  ⟨{ graph := input.val.graph
     leftMarks := fun v => (input.val.leftMarks v).map (Fin.cast leftLength)
     rightMarks := fun v => (input.val.rightMarks v).map (Fin.cast rightLength) }, by
    constructor
    · intro v
      obtain ⟨mark, hword, hgrade⟩ := input.property.1 v
      exact ⟨Fin.cast leftLength mark, by simp [hword], leftLaw _ _ hgrade⟩
    · intro v
      obtain ⟨mark, hword, hgrade⟩ := input.property.2 v
      exact ⟨Fin.cast rightLength mark, by simp [hword], rightLaw _ _ hgrade⟩⟩

private theorem retableResidueInput_publicRecord
    {a b : ℕ} {P Q : Presentation a b} {R : ResiduePalette P} {S : ResiduePalette Q}
    (leftLength : P.leftFields.length = Q.leftFields.length)
    (rightLength : P.rightFields.length = Q.rightFields.length)
    (leftLaw : ∀ m degree, R.left_grade m = degree % R.leftOrder →
      S.left_grade (Fin.cast leftLength m) = degree % S.leftOrder)
    (rightLaw : ∀ m degree, R.right_grade m = degree % R.rightOrder →
      S.right_grade (Fin.cast rightLength m) = degree % S.rightOrder)
    (input : SingleResidueInput R) :
    (retableResidueInput leftLength rightLength leftLaw rightLaw input).val.publicRecord =
      input.val.publicRecord := by
  simp only [retableResidueInput, FieldedInput.publicRecord, List.map_map, Function.comp_def,
    Fin.val_cast]

namespace TwinPhaseCompletionData

variable {field : ExactFieldPresentation} {l r c d : ℕ}
    (D : TwinPhaseCompletionData field l r c d)

/-- The normalizing divisor of a left residue, from the left class moments. -/
def leftResidueDivisor (s : Fin D.period) : field.K :=
  referenceMomentDivisor fun i => classMoment D.leftClass D.leftPhase i s.val

/-- The normalizing divisor of a right residue, from the right class moments. -/
def rightResidueDivisor (s : Fin D.period) : field.K :=
  referenceMomentDivisor fun j => classMoment D.rightClass D.rightPhase j s.val

/-- Every left residue divisor is nonzero. -/
theorem leftResidueDivisor_ne_zero (s : Fin D.period) : D.leftResidueDivisor s ≠ 0 :=
  referenceMomentDivisor_ne_zero _

/-- Every right residue divisor is nonzero. -/
theorem rightResidueDivisor_ne_zero (s : Fin D.period) : D.rightResidueDivisor s ≠ 0 :=
  referenceMomentDivisor_ne_zero _

/-- At an active residue, the left divisor is a nonzero class moment. -/
theorem leftResidueDivisor_eq_reference_of_active (s : Fin D.period)
    (h : ∃ i, classMoment D.leftClass D.leftPhase i s.val ≠ 0) :
    ∃ i, classMoment D.leftClass D.leftPhase i s.val ≠ 0 ∧
      D.leftResidueDivisor s = classMoment D.leftClass D.leftPhase i s.val :=
  referenceMomentDivisor_eq_moment _ h

/-- At an active residue, the right divisor is a nonzero class moment. -/
theorem rightResidueDivisor_eq_reference_of_active (s : Fin D.period)
    (h : ∃ j, classMoment D.rightClass D.rightPhase j s.val ≠ 0) :
    ∃ j, classMoment D.rightClass D.rightPhase j s.val ≠ 0 ∧
      D.rightResidueDivisor s = classMoment D.rightClass D.rightPhase j s.val :=
  referenceMomentDivisor_eq_moment _ h

/-- A left class moment divided by its residue divisor. -/
def normalizedLeftMoment (s : Fin D.period) (i : Fin c) : field.K :=
  classMoment D.leftClass D.leftPhase i s.val / D.leftResidueDivisor s

/-- A right class moment divided by its residue divisor. -/
def normalizedRightMoment (s : Fin D.period) (j : Fin d) : field.K :=
  classMoment D.rightClass D.rightPhase j s.val / D.rightResidueDivisor s

/-- Keep the core exactly and normalize each table at its full residue. -/
def normalizedCompletedPresentation : Presentation c d where
  field := field
  block := D.core
  leftFields := List.ofFn D.normalizedLeftMoment
  rightFields := List.ofFn D.normalizedRightMoment

/-- The normalized completed presentation has one left field per residue. -/
@[simp] theorem normalizedCompleted_leftFields_length :
    D.normalizedCompletedPresentation.leftFields.length = D.period :=
  List.length_ofFn

/-- The normalized completed presentation has one right field per residue. -/
@[simp] theorem normalizedCompleted_rightFields_length :
    D.normalizedCompletedPresentation.rightFields.length = D.period :=
  List.length_ofFn

/-- Full residues remain legal at exactly the same degrees as before. -/
def normalizedCompletedPalette : ResiduePalette D.normalizedCompletedPresentation where
  leftOrder := D.gradeOrder
  rightOrder := D.gradeOrder
  leftPositive := D.gradeOrder_pos
  rightPositive := D.gradeOrder_pos
  left_grade mark := mark.val % D.gradeOrder
  right_grade mark := mark.val % D.gradeOrder
  leftGrade_lt _ := Nat.mod_lt _ D.gradeOrder_pos
  rightGrade_lt _ := Nat.mod_lt _ D.gradeOrder_pos

/-- Inputs of the normalized completed palette. -/
abbrev NormalizedCompletedInput := SingleResidueInput D.normalizedCompletedPalette

theorem leftFieldsLength_eq :
    D.completedPresentation.leftFields.length = D.normalizedCompletedPresentation.leftFields.length :=
  D.completed_leftFields_length.trans D.normalizedCompleted_leftFields_length.symm

theorem rightFieldsLength_eq :
    D.completedPresentation.rightFields.length = D.normalizedCompletedPresentation.rightFields.length :=
  D.completed_rightFields_length.trans D.normalizedCompleted_rightFields_length.symm

/-- Reinterpret the same graph and literal mark rows in the normalized palette. -/
def normalizeCompletedInput (input : D.CompletedInput) : D.NormalizedCompletedInput :=
  retableResidueInput D.leftFieldsLength_eq D.rightFieldsLength_eq
    (fun _ _ h => h) (fun _ _ h => h) input

/-- Reinterpret the normalized record in the original moment palette. -/
def denormalizeCompletedInput (input : D.NormalizedCompletedInput) : D.CompletedInput :=
  retableResidueInput D.leftFieldsLength_eq.symm D.rightFieldsLength_eq.symm
    (fun _ _ h => h) (fun _ _ h => h) input

/-- Normalization keeps the public record. -/
@[simp] theorem normalizeCompletedInput_publicRecord (input : D.CompletedInput) :
    (D.normalizeCompletedInput input).val.publicRecord = input.val.publicRecord :=
  retableResidueInput_publicRecord _ _ _ _ input

/-- Denormalization keeps the public record. -/
@[simp] theorem denormalizeCompletedInput_publicRecord (input : D.NormalizedCompletedInput) :
    (D.denormalizeCompletedInput input).val.publicRecord = input.val.publicRecord :=
  retableResidueInput_publicRecord _ _ _ _ input

/-- Normalizing a denormalized input recovers it. -/
@[simp] theorem normalize_denormalizeCompletedInput (input : D.NormalizedCompletedInput) :
    D.normalizeCompletedInput (D.denormalizeCompletedInput input) = input := by
  apply Subtype.ext
  apply FieldedInput.publicRecord_injective D.normalizedCompletedPresentation
  simp

/-- The normalized oracle reads the normalized moment at each literal
site, including at vertices of degree zero. -/
theorem normalizedCompletedValue_eq_moments (input : D.CompletedInput) :
    singleResidueValue D.normalizedCompletedPalette (D.normalizeCompletedInput input) =
      input.val.graph.val.weightedBaseValue (Classical.choose input.val.graph.property) D.core
        (fun v => D.normalizedLeftMoment (D.leftResidue input v))
        (fun v => D.normalizedRightMoment (D.rightResidue input v)) := by
  unfold singleResidueValue
  rw [fieldedValue_eq_weightedBaseValue]
  congr 1
  · funext v i
    change Fin input.val.graph.val.leftVertices at v
    have hmark :
        (D.normalizeCompletedInput input).val.leftMarks v =
          [Fin.cast D.leftFieldsLength_eq (input.literalLeftLabel v)] :=
      congrArg (List.map (Fin.cast D.leftFieldsLength_eq)) (input.leftMarks_eq_literalSingleton v)
    rw [hmark]
    simp only [List.map_singleton, normalizedCompletedPresentation, List.get_ofFn]
    let value : field.K := D.normalizedLeftMoment (D.leftResidue input v) i
    change [value].prod = value
    exact List.prod_singleton
  · funext v j
    change Fin input.val.graph.val.rightVertices at v
    have hmark :
        (D.normalizeCompletedInput input).val.rightMarks v =
          [Fin.cast D.rightFieldsLength_eq (input.literalRightLabel v)] :=
      congrArg (List.map (Fin.cast D.rightFieldsLength_eq)) (input.rightMarks_eq_literalSingleton v)
    rw [hmark]
    simp only [List.map_singleton, normalizedCompletedPresentation, List.get_ofFn]
    let value : field.K := D.normalizedRightMoment (D.rightResidue input v) j
    change [value].prod = value
    exact List.prod_singleton

/-- The normalization factor of a completed input: the product of the residue divisors over all
    vertices. -/
def completedNormalizationFactor (input : D.CompletedInput) : field.K :=
  (∏ v : Fin input.val.graph.val.leftVertices, D.leftResidueDivisor (D.leftResidue input v)) *
  (∏ v : Fin input.val.graph.val.rightVertices, D.rightResidueDivisor (D.rightResidue input v))

/-- Each declared site contributes its nonzero scalar exactly once. -/
theorem completedValue_eq_normalizationFactor_mul_normalized (input : D.CompletedInput) :
    let original : field.K := singleResidueValue D.completedPalette input
    let normalized : field.K :=
      singleResidueValue D.normalizedCompletedPalette (D.normalizeCompletedInput input)
    original = D.completedNormalizationFactor input * normalized := by
  dsimp only
  rw [D.completedValue_eq_moments, D.normalizedCompletedValue_eq_moments]
  unfold completedNormalizationFactor GraphCode.weightedBaseValue
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  have hl (v : Fin input.val.graph.val.leftVertices) :
      classMoment D.leftClass D.leftPhase (a v) (D.leftResidue input v).val =
        D.leftResidueDivisor (D.leftResidue input v) *
          D.normalizedLeftMoment (D.leftResidue input v) (a v) := by
    unfold normalizedLeftMoment
    rw [mul_comm, div_mul_cancel₀ _ (D.leftResidueDivisor_ne_zero _)]
  have hr (v : Fin input.val.graph.val.rightVertices) :
      classMoment D.rightClass D.rightPhase (b v) (D.rightResidue input v).val =
        D.rightResidueDivisor (D.rightResidue input v) *
          D.normalizedRightMoment (D.rightResidue input v) (b v) := by
    unfold normalizedRightMoment
    rw [mul_comm, div_mul_cancel₀ _ (D.rightResidueDivisor_ne_zero _)]
  simp only [hl, hr, Finset.prod_mul_distrib]
  ring

abbrev NormalizationValueBits (F : ExactFieldPresentation) : BitEncoding F.K :=
  valueBitEncoding F.toValueCodecPresentation

abbrev ResidueRowBits := listBitEncoding natBitEncoding
abbrev TwoSortedCompletedNormalization.ResidueRowsBits := listBitEncoding ResidueRowBits
open TwoSortedCompletedNormalization

/-- Only the semantic palette changes. The encoded graph and every
full residue are copied verbatim. -/
def normalizeCompletedInputProgram :
    Program D.CompletedInput D.NormalizedCompletedInput
      (singleResidueBits D.completedPalette) (singleResidueBits D.normalizedCompletedPalette) :=
  Program.ofPolytime _ _ D.normalizeCompletedInput (by
    apply PolytimeComputable.transport_encoding (inputMap := id)
      (raw := (Program.identity (singleResidueBits D.completedPalette)).polytime)
    · intro input
      rfl
    · intro input
      change encodeAlphabetWord (encodeFieldedInput D.completedPresentation input.val) =
        encodeAlphabetWord (encodeFieldedInput D.normalizedCompletedPresentation
          (D.normalizeCompletedInput input).val)
      simp only [encodeFieldedInput_eq_publicRecord, normalizeCompletedInput_publicRecord])

def residueRowDivisorProgram (F : ExactFieldPresentation) (period : ℕ)
    (divisor : Fin period → F.K) :
    Program (List ℕ) F.K ResidueRowBits (NormalizationValueBits F) := by
  let first := (selectFramedListGetD natBitEncoding 0).comp
    ((constant ResidueRowBits natBitEncoding 0).fanout
      (Program.identity ResidueRowBits))
  let table := constant ResidueRowBits (listBitEncoding (NormalizationValueBits F))
    (List.ofFn divisor)
  exact (selectFramedListGetD (NormalizationValueBits F) 1).comp (first.fanout table)

private theorem residueRowDivisorProgram_run_singleton (F : ExactFieldPresentation) {period : ℕ}
    (divisor : Fin period → F.K) (label : Fin period) :
    (residueRowDivisorProgram F period divisor).run [label.val] = divisor label := by
  simp [residueRowDivisorProgram]

def residueRowsDivisorProgram (F : ExactFieldPresentation) (period : ℕ)
    (divisor : Fin period → F.K) :
    Program MarkRows F.K ResidueRowsBits (NormalizationValueBits F) :=
  (bitizedFieldListProductProgram F.toValueCodecPresentation).comp
    (mapFramedList (residueRowDivisorProgram F period divisor))

private theorem residueRowsDivisorProgram_run_ofFn (F : ExactFieldPresentation) {period n : ℕ}
    (divisor : Fin period → F.K) (labels : Fin n → Fin period) :
    (residueRowsDivisorProgram F period divisor).run (List.ofFn fun v => [(labels v).val]) =
       ∏ v : Fin n, divisor (labels v) := by
  simp only [residueRowsDivisorProgram, Program.comp_run, bitizedFieldListProductProgram_run]
  change ((List.ofFn fun v => [(labels v).val]).map
    (residueRowDivisorProgram F period divisor).run).prod = _
  simp only [List.map_ofFn, Function.comp_def, residueRowDivisorProgram_run_singleton, List.prod_ofFn]

/-- Read every literal label and take the exact fixed-field product of
its table divisors. The framed rows pay for all factors. -/
def completedNormalizationFactorProgram :
    Program D.CompletedInput field.K (singleResidueBits D.completedPalette)
      (NormalizationValueBits field) := by
  let record := (fieldedCanonicalRecordProgram D.completedPresentation).restrictInput
    (predicate := D.completedPalette.SingleLaw)
  let rows := (projectSecond publicInputBits
    (prodBitEncoding ResidueRowsBits ResidueRowsBits)).comp record
  let left := (residueRowsDivisorProgram field D.period D.leftResidueDivisor).comp
    ((projectFirst ResidueRowsBits ResidueRowsBits).comp rows)
  let right := (residueRowsDivisorProgram field D.period D.rightResidueDivisor).comp
    ((projectSecond ResidueRowsBits ResidueRowsBits).comp rows)
  exact (bitizedFieldMultiplicationProgram field.toValueCodecPresentation).comp (left.fanout right)

/-- Running `D.completedNormalizationFactorProgram` on `input` returns
    `D.completedNormalizationFactor input`. -/
@[simp] theorem completedNormalizationFactorProgram_run (input : D.CompletedInput) :
    D.completedNormalizationFactorProgram.run input = D.completedNormalizationFactor input := by
  let record := (fieldedCanonicalRecordProgram D.completedPresentation).run input.val
  change (residueRowsDivisorProgram field D.period D.leftResidueDivisor).run record.2.1 *
    (residueRowsDivisorProgram field D.period D.rightResidueDivisor).run record.2.2 = _
  dsimp only [record]
  rw [fieldedCanonicalRecordProgram_run, D.completed_publicRecord]
  simp only [residueRowsDivisorProgram_run_ofFn, completedNormalizationFactor]

/-- Query the normalized palette and multiply by the nonzero divisor
product computed from the original word. -/
def completedToNormalizedFiniteQuery :
    StructuredFiniteQuery
      (singleResidueBits D.completedPalette) (singleResidueBits D.normalizedCompletedPalette)
      (NormalizationValueBits field) (NormalizationValueBits field)
      (singleResidueValue D.completedPalette) (singleResidueValue D.normalizedCompletedPalette) := by
  let I := singleResidueBits D.completedPalette
  let V := NormalizationValueBits field
  let factor := D.completedNormalizationFactorProgram.comp (projectFirst I V)
  let answer := projectSecond I V
  let reduction : ProgramRecovery I (singleResidueBits D.normalizedCompletedPalette) V V
      (singleResidueValue D.completedPalette) (singleResidueValue D.normalizedCompletedPalette) :=
    { transformProgram := D.normalizeCompletedInputProgram
      recoverProgram := (bitizedFieldMultiplicationProgram field.toValueCodecPresentation).comp
        (factor.fanout answer)
      correct := by
        intro input
        let value : field.K :=
          singleResidueValue D.normalizedCompletedPalette (D.normalizeCompletedInput input)
        change D.completedNormalizationFactorProgram.run input * value =
          singleResidueValue D.completedPalette input
        rw [D.completedNormalizationFactorProgram_run]
        exact (D.completedValue_eq_normalizationFactor_mul_normalized input).symm }
  exact reduction.toStructuredFiniteQuery 0

end TwinPhaseCompletionData

end SymPlGH.TwoSorted
