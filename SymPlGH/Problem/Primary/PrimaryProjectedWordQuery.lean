module

public import SymPlGH.Problem.Primary.PrimarySupportTagParentValue
public import SymPlGH.Problem.SplitInsertionParityProgram
public import SymPlGH.Problem.TwoSorted.TwoSortedUniformThicken
public import SymPlGH.Problem.Public.PublicFiniteQueryDescent
public import SymPlGH.Problem.TwoSorted.TwoSortedCompletedNormalization
public import SymPlGH.Problem.TwoSorted.TwoSortedDegreeMomentFactorProgram

/-!
# The fixed residue-word query for a projected primary block

Each child degree has an original word whose grade pays for
the uniform bundle on every edge. The child moment is a fixed
multiple of the projected original word. Some of those multiples
can be zero, without imposing any division on the recovery program.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement (ExactFieldPresentation)
open PlanarHom.Complexity
open SymPlGH SymPlGH.Bridge SymPlGH.Complexity.Structured SymPlGH.Reduction.Exact
open scoped Classical BigOperators

variable {F : ExactFieldPresentation} {l r q p a b : ℕ}
    (D : TwinPhaseCompletionData F l r q q) (S : TwinPhaseCompletionData F a b p p)
    (copies : ℕ)

local notation "P" => D.normalizedCompletedPresentation
local notation "R" => D.normalizedCompletedPalette

/-- Sum the discarded colour independently at one original site. -/
def projectedSourceWord (side : Bool) (retain : Fin q → Fin p) (x : Fin p)
    (word : List (ShoreMark P side)) : F.K :=
  ∑ i, if retain i = x then TwoPrimaryMarkLift.sourceWordValue P side word i else 0

/-- One original word at each child residue, with its exact
grade and its payment towards the physical child moment. -/
structure PrimaryProjectedWordPayment (side : Bool) (retain : Fin q → Fin p)
    (moment : Fin S.period → Fin p → F.K) where
  labels : Fin S.period → List (ShoreMark P side)
  factor : Fin S.period → F.K
  grade : ∀ d, EffectiveProduct.markGrade R side (labels d) ≡ copies * d.val [MOD D.gradeOrder]
  read : ∀ d x, moment d x = factor d * projectedSourceWord D side retain x (labels d)

variable {left right : Fin q → Fin p}
    (L : PrimaryProjectedWordPayment D S copies false left
      (fun d i => classMoment S.leftClass S.leftPhase i d.val))
    (U : PrimaryProjectedWordPayment D S copies true right
      (fun d j => classMoment S.rightClass S.rightPhase j d.val))

set_option backward.isDefEq.respectTransparency false in
/-- Thicken the original multigraph in its given plane ordering and
read the original words at their certified degrees. -/
def primaryProjectedWordInput (period : D.gradeOrder ∣ S.period) (input : PlaneInput) : ResidueInput R := by
  refine ⟨{
    graph := input.uniformThicken copies
    leftMarks := fun v => L.labels (S.degreeResidue (input.val.leftDegree v))
    rightMarks := fun v => U.labels (S.degreeResidue (input.val.rightDegree v))
  },?_⟩
  constructor
  · intro v
    change Fin input.val.leftVertices at v
    let degree := input.val.leftDegree v
    change EffectiveProduct.markGrade R false (L.labels (S.degreeResidue degree)) % D.gradeOrder =
      (input.val.uniformThicken copies).leftDegree v % D.gradeOrder
    rw [GraphCode.leftDegree_uniformThicken]
    exact (L.grade (S.degreeResidue degree)).trans
      (((Nat.mod_modEq degree S.period).of_dvd period).mul_left copies)
  · intro v
    change Fin input.val.rightVertices at v
    let degree := input.val.rightDegree v
    change EffectiveProduct.markGrade R true (U.labels (S.degreeResidue degree)) % D.gradeOrder =
      (input.val.uniformThicken copies).rightDegree v % D.gradeOrder
    rw [GraphCode.rightDegree_uniformThicken]
    exact (U.grade (S.degreeResidue degree)).trans
      (((Nat.mod_modEq degree S.period).of_dvd period).mul_left copies)

abbrev PrimaryProjectedWordQuery.WordBits := listBitEncoding natBitEncoding
open PrimaryProjectedWordQuery
private abbrev V := valueBitEncoding F.toValueCodecPresentation

def momentResidueTable : ShoreInsertionTable 0 :=
  ⟨S.period,S.period_pos,fun _ => true,fun _ => Fin.elim0⟩

def primaryProjectedWordRecordProgram :
    Program PlaneInput (PlaneInput × (MarkRows × MarkRows)) publicInputBits canonicalRecordBits :=
  let roster := momentResidueTable S
  let words := splitResidueValuesProgram roster roster WordBits
    (fun d => (L.labels d).map Fin.val) (fun d => (U.labels d).map Fin.val)
  (PlaneInput.uniformThickenProgram copies).fanout words

set_option backward.isDefEq.respectTransparency false in
theorem primaryProjectedWordRecordProgram_run (period : D.gradeOrder ∣ S.period)
    (input : PlaneInput) :
    (primaryProjectedWordRecordProgram D S copies L U).run input =
      (primaryProjectedWordInput D S copies L U period input).val.publicRecord := by
  simp only [primaryProjectedWordRecordProgram,Program.fanout_run,PlaneInput.uniformThickenProgram_run,
    splitResidueValuesProgram_run]
  rfl

/-- The transform is an exact standard-TM2 program. -/
def primaryProjectedWordInputProgram (period : D.gradeOrder ∣ S.period) :
    Program PlaneInput (ResidueInput R) publicInputBits (residueInputBits R) := by
  let record := (primaryProjectedWordRecordProgram D S copies L U).certifyOutput
    (predicate := FieldedRecordValid P) (fun input => by
      rw [primaryProjectedWordRecordProgram_run D S copies L U period input]
      exact (primaryProjectedWordInput D S copies L U period input).val.publicRecord_valid)
  let marked := (certifiedRecordToFieldedProgram P).comp record
  have exactInput (input : PlaneInput) :
      marked.run input = (primaryProjectedWordInput D S copies L U period input).val := by
    apply FieldedInput.publicRecord_injective P
    change (CertifiedFieldedRecord.toFieldedInput (record.run input)).publicRecord = _
    rw [CertifiedFieldedRecord.toFieldedInput_publicRecord]
    exact primaryProjectedWordRecordProgram_run D S copies L U period input
  exact (marked.transport _ exactInput).certifyOutput
    (fun input => (primaryProjectedWordInput D S copies L U period input).property)

/-- Running `primaryProjectedWordInputProgram` on `input` returns `primaryProjectedWordInput D S
    copies L U period input`. -/
@[simp] theorem primaryProjectedWordInputProgram_run (period : D.gradeOrder ∣ S.period) (input : PlaneInput) :
    (primaryProjectedWordInputProgram D S copies L U period).run input =
      primaryProjectedWordInput D S copies L U period input := rfl

end SymPlGH.TwoSorted
