module

public import SymPlGH.Problem.TwoPrimary.TwoPrimaryReverseWord
public import SymPlGH.Problem.TwoSorted.TwoSortedWordLabelWriter

/-!
# Projecting the source input on the same graph

Project each source label in its own shore and keep the order of
the word. The degree law reduces from the original modulus to its
two-part on each shore.
-/

@[expose] public section

namespace SymPlGH.TwoSorted.TwoPrimaryMarkLift

open PlanarCounting.Statement
open SymPlGH SymPlGH.Bridge SymPlGH.Complexity.Structured
open scoped Classical

noncomputable section

variable {q m n : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  (D : TwoPrimaryMarkLift (m := m) (n := n) P R)

/-- A word of original marks as a word of marks of the induced palette. -/
def projectedWord (side : Bool) (word : List (ShoreMark P side)) :
    List (ShoreMark D.inducedPalette side) :=
  word.map (D.sourceLabel side).symm

/-- Projected words map back to the original words. -/
theorem projectedWord_original (side : Bool) (word : List (ShoreMark P side)) :
    (D.projectedWord side word).map (D.sourceLabel side) = word := by
  simp [projectedWord,List.map_map,Function.comp_def]

/-- Projection keeps grades modulo the projected order. -/
theorem projectedWord_grade (side : Bool) (word : List (ShoreMark P side)) :
    EffectiveProduct.markGrade R side word ≡
      EffectiveProduct.markGrade D.inducedGrading side (D.projectedWord side word) [MOD D.projectedOrder side] := by
  have law := D.sourceWord_grade side (D.projectedWord side word)
  rw [D.projectedWord_original] at law
  exact law

/-- The product of the numbered mark tables of the projected word is the projected word value. -/
theorem projectedWord_read (side : Bool) (word : List (ShoreMark P side)) (x : Fin n) :
    ( (D.projectedWord side word).map (fun i => numberedMarkTable D.inducedPalette side i x) ).prod =
      D.projectedWordValue side word x := by
  have read := D.sourceWord_value side (D.projectedWord side word) x
  rw [D.projectedWord_original] at read
  exact read.symm

/-- Project only the literal labels; every edge and vertex retains its index. -/
def projectFieldedInput (input : FieldedInput P) : FieldedInput D.inducedPalette where
  graph := input.graph
  leftMarks v := D.projectedWord false (input.leftMarks v)
  rightMarks v := D.projectedWord true (input.rightMarks v)

/-- Projected inputs satisfy the induced law. -/
theorem projectFieldedInput_legal (input : ResidueInput R) :
    D.inducedGrading.Law (D.projectFieldedInput input.val) := by
  constructor
  · intro v
    have law : EffectiveProduct.markGrade R false (input.val.leftMarks v) ≡
        input.val.graph.val.leftDegree v [MOD R.shoreOrder false] := input.property.1 v
    exact (D.projectedWord_grade false (input.val.leftMarks v)).symm.trans
      (law.of_dvd (D.period.projectedOrder_dvd_source (R.shoreOrder false)))
  · intro v
    have law : EffectiveProduct.markGrade R true (input.val.rightMarks v) ≡
        input.val.graph.val.rightDegree v [MOD R.shoreOrder true] := input.property.2 v
    exact (D.projectedWord_grade true (input.val.rightMarks v)).symm.trans
      (law.of_dvd (D.period.projectedOrder_dvd_source (R.shoreOrder true)))

/-- The projection of a residue input to the induced grading, on the same graph. -/
def projectInput (input : ResidueInput R) : ResidueInput D.inducedGrading :=
  ⟨D.projectFieldedInput input.val,D.projectFieldedInput_legal input⟩

abbrev GraphBits_twoPrimaryReverseInput := bitizedEncoding encodePlaneInput encodePlaneInput_injective

def printProjectedRows {a b : ℕ} (label : Fin a → Fin b) :
    Program (List (List (Fin a))) MarkRows (listBitEncoding (listBitEncoding (finBitEncoding a)))
      (listBitEncoding (listBitEncoding natBitEncoding)) :=
  mapFramedList (mapFramedList (ofFiniteDomain (finBitEncoding a) natBitEncoding (Fin.val ∘ label)))

theorem printProjectedRows_run {a b : ℕ} (label : Fin a → Fin b) (rows : List (List (Fin a))) :
    (printProjectedRows label).run rows = rows.map (fun row => (row.map label).map Fin.val) := by
  simp [printProjectedRows,ofFiniteDomain_run,List.map_map]

set_option backward.isDefEq.respectTransparency false in
/-- The opposite palette may have a different number of colours.
The public graph bits are transported verbatim. -/
def projectFieldedInputProgram :
    Program (FieldedInput P) (FieldedInput D.inducedPalette)
      (fieldedInputBits P) (fieldedInputBits D.inducedPalette) := by
  let left := printProjectedRows (D.sourceLabel false).symm
  let right := printProjectedRows (D.sourceLabel true).symm
  let row := ((left.parallel right).mapSecond GraphBits_twoPrimaryReverseInput).comp (typedWordRecordProgram P)
  have read (input : FieldedInput P) :
      row.run input = (D.projectFieldedInput input).publicRecord := by
    simp only [row,left,right,Program.comp_run,Program.mapSecond_run,typedWordRecordProgram_run,
      typedWordRecord,Program.parallel_run,printProjectedRows_run,List.map_ofFn]
    rfl
  let certified := row.certifyOutput (predicate := FieldedRecordValid D.inducedPalette)
    (fun input => read input ▸ (D.projectFieldedInput input).publicRecord_valid)
  exact ((certifiedRecordToFieldedProgram D.inducedPalette).comp certified).transport D.projectFieldedInput
    (fun input => by
      apply FieldedInput.publicRecord_injective D.inducedPalette
      change (CertifiedFieldedRecord.toFieldedInput (certified.run input)).publicRecord = _
      rw [CertifiedFieldedRecord.toFieldedInput_publicRecord]
      exact read input)

/-- The polynomial-time program sending `input` to `D.projectInput input`. -/
def projectInputProgram :
    Program (ResidueInput R) (ResidueInput D.inducedGrading)
      (residueInputBits R) (residueInputBits D.inducedGrading) :=
  (D.projectFieldedInputProgram.restrictInput (predicate := R.Law)).certifyOutput
    (predicate := D.inducedGrading.Law) D.projectFieldedInput_legal

/-- Running `D.projectInputProgram` on `input` returns `D.projectInput input`. -/
@[simp] theorem projectInputProgram_run (input : ResidueInput R) :
    D.projectInputProgram.run input = D.projectInput input := rfl

end
end SymPlGH.TwoSorted.TwoPrimaryMarkLift
