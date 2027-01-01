module

public import SymPlGH.Problem.TwoSorted.TwoSortedTwinBoundaryPhase
public import SymPlGH.Problem.TwoSorted.TwoSortedSingletonMacroAdapter
public import SymPlGH.Problem.TwoSorted.TwoSortedIncidenceWriter
public import SymPlGH.Complexity.Structured.NaturalDivision
public import SymPlGH.Complexity.Structured.UnaryBoundedConversion

/-!
# Completed twin residues

A completed vertex label is a residue modulo the common order of the
twin phases. Its grade is its residue modulo the gcd of that order and
the coupon exponent. The field table is the exact sum of the phases
raised to the label, with one contribution per original colour.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open SymPlGH
open SymPlGH.Complexity.Structured

/-- Fixed phased block and completed moment tables for both shores. -/
structure TwinPhaseCompletionData (field : ExactFieldPresentation)
    (leftColours rightColours leftClasses rightClasses : ℕ) where
  leftClass : Fin leftColours → Fin leftClasses
  rightClass : Fin rightColours → Fin rightClasses
  core : Fin leftClasses → Fin rightClasses → field.K
  leftPhase : Fin leftColours → field.K
  rightPhase : Fin rightColours → field.K
  period : ℕ
  period_pos : 0 < period
  leftPhase_pow : ∀ a, leftPhase a ^ period = 1
  rightPhase_pow : ∀ b, rightPhase b ^ period = 1
  couponExponent : ℕ

namespace TwinPhaseCompletionData

variable {field : ExactFieldPresentation} {l r c d : ℕ}
    (D : TwinPhaseCompletionData field l r c d)

/-- The original problem has the expanded phased block. -/
def originalPresentation : Presentation l r :=
  phasedPresentation field D.leftClass D.rightClass D.core D.leftPhase D.rightPhase [] []

/-- Store the unnormalized moments, so zero moments and isolates are
represented by their exact field values. -/
def completedPresentation : Presentation c d where
  field := field
  block := D.core
  leftFields := List.ofFn fun j : Fin D.period => fun i => classMoment D.leftClass D.leftPhase i j.val
  rightFields := List.ofFn fun j : Fin D.period => fun i => classMoment D.rightClass D.rightPhase i j.val

/-- The completed presentation has one left field per residue. -/
@[simp] theorem completed_leftFields_length :
    D.completedPresentation.leftFields.length = D.period := List.length_ofFn

/-- The completed presentation has one right field per residue. -/
@[simp] theorem completed_rightFields_length :
    D.completedPresentation.rightFields.length = D.period := List.length_ofFn

/-- The grade order: the gcd of the coupon exponent and the period. -/
def gradeOrder : ℕ := D.couponExponent.gcd D.period

/-- The grade order is positive. -/
theorem gradeOrder_pos : 0 < D.gradeOrder :=
  Nat.gcd_pos_of_pos_right D.couponExponent D.period_pos

/-- The grade order divides the period. -/
theorem gradeOrder_dvd_period : D.gradeOrder ∣ D.period :=
  Nat.gcd_dvd_right D.couponExponent D.period

/-- The residue palette of the completed presentation, of grade order on both shores. -/
def completedPalette : ResiduePalette D.completedPresentation where
  leftOrder := D.gradeOrder
  rightOrder := D.gradeOrder
  leftPositive := D.gradeOrder_pos
  rightPositive := D.gradeOrder_pos
  left_grade mark := mark.val % D.gradeOrder
  right_grade mark := mark.val % D.gradeOrder
  leftGrade_lt _ := Nat.mod_lt _ D.gradeOrder_pos
  rightGrade_lt _ := Nat.mod_lt _ D.gradeOrder_pos

/-- One literal label per vertex along with the erased degree-grade proof. -/
abbrev CompletedInput := SingleResidueInput D.completedPalette

/-- The residue of a left vertex of a completed input, read from its literal label. -/
def leftResidue (input : D.CompletedInput) (v : Fin input.val.graph.val.leftVertices) :
    Fin D.period :=
  Fin.cast D.completed_leftFields_length (input.literalLeftLabel v)

/-- The residue of a right vertex of a completed input, read from its literal label. -/
def rightResidue (input : D.CompletedInput) (v : Fin input.val.graph.val.rightVertices) :
    Fin D.period :=
  Fin.cast D.completed_rightFields_length (input.literalRightLabel v)

/-- The left residue of a vertex of a completed input has the vertex grade. -/
theorem leftResidue_grade (input : D.CompletedInput) (v : Fin input.val.graph.val.leftVertices) :
    (D.leftResidue input v).val % D.gradeOrder = input.val.graph.val.leftDegree v % D.gradeOrder := by
  obtain ⟨mark, hmarks, hgrade⟩ := input.property.1 v
  rw [input.leftMarks_eq_literalSingleton v] at hmarks
  have h := List.singleton_inj.mp hmarks
  change (input.literalLeftLabel v).val % D.gradeOrder = _
  rw [h]
  exact hgrade

/-- The right residue of a vertex of a completed input has the vertex grade. -/
theorem rightResidue_grade (input : D.CompletedInput) (v : Fin input.val.graph.val.rightVertices) :
    (D.rightResidue input v).val % D.gradeOrder = input.val.graph.val.rightDegree v % D.gradeOrder := by
  obtain ⟨mark, hmarks, hgrade⟩ := input.property.2 v
  rw [input.rightMarks_eq_literalSingleton v] at hmarks
  have h := List.singleton_inj.mp hmarks
  change (input.literalRightLabel v).val % D.gradeOrder = _
  rw [h]
  exact hgrade

/-- The public record of a completed input marks each vertex by its residue field. -/
theorem completed_publicRecord (input : D.CompletedInput) :
    input.val.publicRecord =
      (input.val.graph,
        (List.ofFn fun v => [(D.leftResidue input v).val],
         List.ofFn fun v => [(D.rightResidue input v).val])) := by
  have hleft :
      (fun v => (input.val.leftMarks v).map Fin.val) =
        fun v => [(D.leftResidue input v).val] := by
    funext v
    rw [input.leftMarks_eq_literalSingleton v]
    rfl
  have hright :
      (fun v => (input.val.rightMarks v).map Fin.val) =
        fun v => [(D.rightResidue input v).val] := by
    funext v
    rw [input.rightMarks_eq_literalSingleton v]
    rfl
  simp only [FieldedInput.publicRecord, hleft, hright]

/-- The actual public fielded value reads the declared residue at every
site, even when the degree is zero. -/
theorem completedValue_eq_moments (input : D.CompletedInput) :
    singleResidueValue D.completedPalette input =
      input.val.graph.val.weightedBaseValue (Classical.choose input.val.graph.property) D.core
        (fun v i => classMoment D.leftClass D.leftPhase i (D.leftResidue input v).val)
        (fun v j => classMoment D.rightClass D.rightPhase j (D.rightResidue input v).val) := by
  unfold singleResidueValue
  rw [fieldedValue_eq_weightedBaseValue]
  congr 1
  · funext v i
    rw [input.leftMarks_eq_literalSingleton v]
    simp only [List.map_singleton, completedPresentation, List.get_ofFn]
    change [classMoment D.leftClass D.leftPhase i (D.leftResidue input v).val].prod = _
    simp only [List.prod_cons, List.prod_nil, mul_one]
  · funext v j
    rw [input.rightMarks_eq_literalSingleton v]
    simp only [List.map_singleton, completedPresentation, List.get_ofFn]
    change [classMoment D.rightClass D.rightPhase j (D.rightResidue input v).val].prod = _
    simp only [List.prod_cons, List.prod_nil, mul_one]

def degreeLeftMark (degree : ℕ) : Fin D.completedPresentation.leftFields.length :=
  Fin.cast D.completed_leftFields_length.symm ⟨degree % D.period, Nat.mod_lt _ D.period_pos⟩

def degreeRightMark (degree : ℕ) : Fin D.completedPresentation.rightFields.length :=
  Fin.cast D.completed_rightFields_length.symm ⟨degree % D.period, Nat.mod_lt _ D.period_pos⟩

/-- Complete at the original degrees, taking their canonical residues. -/
def degreeInput (input : PlaneInput) : D.CompletedInput :=
  ⟨{ graph := input
     leftMarks := fun v => [D.degreeLeftMark (input.val.leftDegree v)]
     rightMarks := fun v => [D.degreeRightMark (input.val.rightDegree v)] }, by
    constructor
    · intro v
      refine ⟨D.degreeLeftMark (input.val.leftDegree v), rfl, ?_⟩
      exact Nat.mod_mod_of_dvd (input.val.leftDegree v) D.gradeOrder_dvd_period
    · intro v
      refine ⟨D.degreeRightMark (input.val.rightDegree v), rfl, ?_⟩
      exact Nat.mod_mod_of_dvd (input.val.rightDegree v) D.gradeOrder_dvd_period⟩

/-- The degree input has the original graph. -/
@[simp] theorem degreeInput_graph (input : PlaneInput) :
    (D.degreeInput input).val.graph = input := rfl

/-- In the degree input, the left residue of a vertex is its degree modulo the period. -/
@[simp] theorem degreeInput_leftResidue (input : PlaneInput) (v : Fin input.val.leftVertices) :
    (D.leftResidue (D.degreeInput input) v).val = input.val.leftDegree v % D.period := rfl

/-- In the degree input, the right residue of a vertex is its degree modulo the period. -/
@[simp] theorem degreeInput_rightResidue (input : PlaneInput) (v : Fin input.val.rightVertices) :
    (D.rightResidue (D.degreeInput input) v).val = input.val.rightDegree v % D.period := rfl

abbrev NatBits_twoSortedTwinPhaseCompletion := natBitEncoding
abbrev RowBits_twoSortedTwinPhaseCompletion := listBitEncoding NatBits_twoSortedTwinPhaseCompletion
private abbrev RowsBits := listBitEncoding RowBits_twoSortedTwinPhaseCompletion

/-- Count the incidence list, reduce the count modulo the fixed
period, and print one mark. -/
def degreeMomentRowProgram (period : ℕ) :
    Program (List ℕ) (List ℕ) RowBits_twoSortedTwinPhaseCompletion RowBits_twoSortedTwinPhaseCompletion := by
  let length := unaryToBinary.comp (framedListLengthUnary NatBits_twoSortedTwinPhaseCompletion)
  let remainder := (projectSecond NatBits_twoSortedTwinPhaseCompletion NatBits_twoSortedTwinPhaseCompletion).comp
    (naturalDivMod.comp (length.fanout (constant RowBits_twoSortedTwinPhaseCompletion NatBits_twoSortedTwinPhaseCompletion period)))
  exact (singletonFramedList NatBits_twoSortedTwinPhaseCompletion).comp remainder

private theorem degreeMomentRowProgram_run (period : ℕ) (row : List ℕ) :
    (degreeMomentRowProgram period).run row = [row.length % period] := by
  simp [degreeMomentRowProgram]

def degreeMomentRecordProgram (period : ℕ) :
    Program PlaneInput (PlaneInput × (MarkRows × MarkRows))
      publicInputBits canonicalRecordBits :=
  let rows := mapFramedList (degreeMomentRowProgram period)
  ((rows.parallel rows).mapSecond publicInputBits).comp incidenceGaugeRecordProgram

theorem degreeMomentRecordProgram_run (input : PlaneInput) :
    (degreeMomentRecordProgram D.period).run input = (D.degreeInput input).val.publicRecord := by
  change
    (input,
      (input.val.leftIncidenceRows.map (degreeMomentRowProgram D.period).run,
       input.val.rightIncidenceRows.map (degreeMomentRowProgram D.period).run)) = _
  rw [GraphCode.leftIncidenceRows_eq_ofFn, GraphCode.rightIncidenceRows_eq_ofFn]
  simp only [List.map_ofFn, Function.comp_def, degreeMomentRowProgram_run, List.length_replicate]
  rfl

def degreeMomentCertifiedProgram :
    Program PlaneInput (CertifiedFieldedRecord D.completedPresentation)
      publicInputBits (BitEncoding.restrict canonicalRecordBits
        (FieldedRecordValid D.completedPresentation)) :=
  (degreeMomentRecordProgram D.period).certifyOutput (fun input => by
    rw [D.degreeMomentRecordProgram_run]
    exact (D.degreeInput input).val.publicRecord_valid)

theorem degreeMomentCertifiedProgram_eq (input : PlaneInput) :
    ((D.degreeMomentCertifiedProgram).run input).toFieldedInput = (D.degreeInput input).val := by
  apply FieldedInput.publicRecord_injective D.completedPresentation
  rw [CertifiedFieldedRecord.toFieldedInput_publicRecord]
  exact D.degreeMomentRecordProgram_run input

/-- The standard TM2 writer uses the source-paid incidence rows and
retains one row for every declared vertex, including isolates. -/
def degreeInputProgram :
    Program PlaneInput D.CompletedInput publicInputBits (singleResidueBits D.completedPalette) :=
  ((certifiedRecordToFieldedProgram D.completedPresentation).comp
    D.degreeMomentCertifiedProgram).certifyOutput (fun input => by
      change D.completedPalette.SingleLaw ((D.degreeMomentCertifiedProgram.run input).toFieldedInput)
      rw [D.degreeMomentCertifiedProgram_eq input]
      exact (D.degreeInput input).property)

/-- The program computes the degree input. -/
@[simp] theorem degreeInputProgram_run (input : PlaneInput) :
    D.degreeInputProgram.run input = D.degreeInput input := by
  exact Subtype.ext (D.degreeMomentCertifiedProgram_eq input)

end TwinPhaseCompletionData
end SymPlGH.TwoSorted
