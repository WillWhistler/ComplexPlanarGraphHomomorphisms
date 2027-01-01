module

public import SymPlGH.Problem.TwoSortedFramed.TwoSortedFramedBoundaryProducts
public import SymPlGH.Complexity.Structured.ThreadedListFold
public import SymPlGH.Complexity.Structured.Finite
public import SymPlGH.Complexity.Structured.Constant

/-!
# Compressing framed mark words

The declared framed grade and pointwise product are encoded together
by one existing table label. The fixed label set supplies a finite
transition table for the fold of a variable-length mark word.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold
open scoped Classical

section WordFold

variable {α K : Type} [Field K] {fields : List (α → K)} {order : ℕ}
  {grade : Fin fields.length → ℕ}

/-- Every local field word has a single label with its exact table
and summed grade. -/
abbrev WordLabelClosed (fields : List (α → K)) (order : ℕ)
    (grade : Fin fields.length → ℕ) :=
  ∀ word : List (Fin fields.length), ∃ label : Fin fields.length,
    grade label = (word.map grade).sum % order ∧
      fields.get label = gradedProductTable fields word

variable (closed : WordLabelClosed fields order grade)

def combinedLabel (first next : Fin fields.length) : Fin fields.length :=
  Classical.choose (closed [first,next])

private theorem combinedLabel_spec (first next : Fin fields.length) :
    grade (combinedLabel closed first next) = (grade first + grade next) % order ∧
      fields.get (combinedLabel closed first next) = fields.get first * fields.get next := by
  simpa [combinedLabel, gradedProductTable] using Classical.choose_spec (closed [first,next])

private theorem labelFold_spec (bounds : ∀ label, grade label < order)
    (initial : Fin fields.length) (word : List (Fin fields.length)) :
    grade (word.foldl (combinedLabel closed) initial) =
        (grade initial + (word.map grade).sum) % order ∧
      fields.get (word.foldl (combinedLabel closed) initial) =
        fields.get initial * gradedProductTable fields word := by
  induction word generalizing initial with
  | nil => simp [gradedProductTable, Nat.mod_eq_of_lt (bounds initial)]
  | cons first rest ih =>
    obtain ⟨combinedGrade,combinedTable⟩ := combinedLabel_spec closed initial first
    obtain ⟨restGrade,restTable⟩ := ih (combinedLabel closed initial first)
    constructor
    · rw [List.foldl_cons,restGrade,combinedGrade,List.map_cons,List.sum_cons,
        Nat.mod_add_mod,Nat.add_assoc]
    · rw [List.foldl_cons,restTable,combinedTable]
      simp [gradedProductTable, mul_assoc]

/-- Fold a field word using the finite table of graded products. -/
def closedWordLabelProgram :
    Program (List (Fin fields.length)) (Fin fields.length)
      (listBitEncoding (finBitEncoding fields.length)) (finBitEncoding fields.length) := by
  let B := finBitEncoding fields.length
  let step := ofFiniteDomain (prodBitEncoding B B) B
    (fun pair => combinedLabel closed pair.1 pair.2)
  let cap := (Finset.univ : Finset (Fin fields.length)).sup B.size
  have bounded : IntermediateStateSizeBound B B step.run (monomialMajorant cap 0) := by
    intro initial entries consumed remaining _
    simp only [monomialMajorant_eval, pow_zero, mul_one]
    exact Finset.le_sup (Finset.mem_univ (stateAfter step.run initial consumed))
  let base := constant (listBitEncoding B) B (Classical.choose (closed []))
  exact (threadedListFold B B step cap 0 bounded).comp (base.fanout (Program.identity (listBitEncoding B)))

/-- The fold reads both the original product and its total grade. -/
theorem closedWordLabelProgram_spec (bounds : ∀ label, grade label < order)
    (word : List (Fin fields.length)) :
    grade ((closedWordLabelProgram closed).run word) = (word.map grade).sum % order ∧
      fields.get ((closedWordLabelProgram closed).run word) = gradedProductTable fields word := by
  let unit := Classical.choose (closed [])
  have unitGrade : grade unit = 0 := by
    change grade (Classical.choose (closed [])) = 0
    simpa using (Classical.choose_spec (closed [])).1
  have unitTable : fields.get unit = 1 := by
    change fields.get (Classical.choose (closed [])) = 1
    simpa [gradedProductTable] using (Classical.choose_spec (closed [])).2
  change grade (word.foldl (combinedLabel closed) unit) = (word.map grade).sum % order ∧
    fields.get (word.foldl (combinedLabel closed) unit) = gradedProductTable fields word
  simpa only [unitGrade, unitTable, zero_add, one_mul] using labelFold_spec closed bounds unit word

end WordFold

namespace FramedProductData

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} (D : FramedProductData P R)

/-- Compress every left framed word to one label, including the
empty word at private degree-zero sites. -/
def leftFramedWordLabelProgram :
    Program (List (Fin D.presentation.leftFields.length)) (Fin D.presentation.leftFields.length)
      (listBitEncoding (finBitEncoding D.presentation.leftFields.length))
      (finBitEncoding D.presentation.leftFields.length) :=
  closedWordLabelProgram D.exists_leftLabel_of_framedWord

/-- Compress every right framed word to one table. -/
def rightFramedWordLabelProgram :
    Program (List (Fin D.presentation.rightFields.length)) (Fin D.presentation.rightFields.length)
      (listBitEncoding (finBitEncoding D.presentation.rightFields.length))
      (finBitEncoding D.presentation.rightFields.length) :=
  closedWordLabelProgram D.exists_rightLabel_of_framedWord

/-- The left label program returns a label with the grade and table of the left mark word. -/
theorem leftFramedWordLabelProgram_spec (word : List (Fin D.presentation.leftFields.length)) :
    D.residuePalette.left_grade (D.leftFramedWordLabelProgram.run word) =
      (word.map D.residuePalette.left_grade).sum % D.leftFramedOrder ∧
    D.presentation.leftFields.get (D.leftFramedWordLabelProgram.run word) =
      gradedProductTable D.presentation.leftFields word :=
  closedWordLabelProgram_spec D.exists_leftLabel_of_framedWord D.residuePalette.leftGrade_lt word

/-- The right label program returns a label with the grade and table of the right mark word. -/
theorem rightFramedWordLabelProgram_spec (word : List (Fin D.presentation.rightFields.length)) :
    D.residuePalette.right_grade (D.rightFramedWordLabelProgram.run word) =
      (word.map D.residuePalette.right_grade).sum % D.rightFramedOrder ∧
    D.presentation.rightFields.get (D.rightFramedWordLabelProgram.run word) =
      gradedProductTable D.presentation.rightFields word :=
  closedWordLabelProgram_spec D.exists_rightLabel_of_framedWord D.residuePalette.rightGrade_lt word

end FramedProductData

end SymPlGH.TwoSorted
