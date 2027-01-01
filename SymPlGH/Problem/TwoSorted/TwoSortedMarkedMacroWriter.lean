module

public import SymPlGH.Problem.TwoSorted.TwoSortedMarkedMacroRecord
public import SymPlGH.Problem.TwoSorted.TwoSortedRootedMacroWriter
public import SymPlGH.Problem.TwoSorted.TwoSortedFieldedPublicWriter
public import SymPlGH.Complexity.Structured.FixedFiniteValueTable
public import SymPlGH.Complexity.Structured.FramedListAppend

/-!
# Costed writer for fixed marked macro tables

Every literal label selects one fixed edge row and one fixed set of
private mark rows. The original vertices receive the root words.
The same labels determine their positions in both printed shores.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.Complexity.Structured
open scoped Classical

namespace LabelledMacroPlaneInput

variable {l r leftLabels rightLabels same opposite : ℕ}
  {P : Presentation l r} {R : ResiduePalette P}
  (input : LabelledMacroPlaneInput leftLabels rightLabels)
  (left : Fin leftLabels → MarkedRootedMacro R false same opposite)
  (right : Fin rightLabels → MarkedRootedMacro R true same opposite)

/-- The macro label of a left vertex. -/
def leftLabel (v : Fin input.val.1.val.leftVertices) : Fin leftLabels :=
  input.val.2.1.get (Fin.cast input.property.1.symm v)

/-- The macro label of a right vertex. -/
def rightLabel (v : Fin input.val.1.val.rightVertices) : Fin rightLabels :=
  input.val.2.2.get (Fin.cast input.property.2.symm v)

/-- Every vertex macro is legal at the degree of its vertex. -/
def MarkedResidueLaw : Prop :=
  (∀ v, (left (input.leftLabel v)).LegalAt (input.val.1.val.leftDegree v)) ∧
    ∀ v, (right (input.rightLabel v)).LegalAt (input.val.1.val.rightDegree v)

/-- The marked macro assembly of a labelled input satisfying the residue law. -/
def markedAssembly (law : input.MarkedResidueLaw left right) :
    MarkedMacroAssembly R input.val.1 same opposite where
  left := left ∘ input.leftLabel
  right := right ∘ input.rightLabel
  leftLegal := law.1
  rightLegal := law.2

private theorem ofFn_getCast {A B : Type*} (labels : List A) {n : ℕ}
    (length : labels.length = n) (f : A → B) :
    List.ofFn (fun i : Fin n => f (labels.get (Fin.cast length.symm i))) = labels.map f := by
  subst n
  exact List.ofFn_getElem_eq_map labels f

abbrev RowBits_twoSortedMarkedMacroWriter := listBitEncoding natBitEncoding
abbrev RowsBits_twoSortedMarkedMacroWriter := listBitEncoding RowBits_twoSortedMarkedMacroWriter

def chooseRows {n : ℕ} {A : Type} (bits : BitEncoding A)
    (table : Fin n → A) (empty : A) : Program (Fin n) A (finBitEncoding n) bits :=
  (fixedFiniteValueTableProgram (finBitEncoding n) bits
    (List.ofFn fun i : Fin n => i) table empty).transport table (fun key =>
      fixedFiniteValueTableProgram_mem _ _ _ _ _ key (List.mem_ofFn.mpr ⟨key,rfl⟩))

private theorem chooseRows_run {n : ℕ} {A : Type} (bits : BitEncoding A)
    (table : Fin n → A) (empty : A) (key : Fin n) :
    (chooseRows bits table empty).run key = table key := rfl

def rootRowsProgram {n : ℕ} (table : Fin n → List ℕ) :
    Program (List (Fin n)) MarkRows (listBitEncoding (finBitEncoding n)) RowsBits_twoSortedMarkedMacroWriter :=
  mapFramedList (chooseRows RowBits_twoSortedMarkedMacroWriter table [])

def privateRowsProgram {n : ℕ} (table : Fin n → MarkRows) :
    Program (List (Fin n)) MarkRows (listBitEncoding (finBitEncoding n)) RowsBits_twoSortedMarkedMacroWriter :=
  (flattenFramedList RowBits_twoSortedMarkedMacroWriter).comp (mapFramedList (chooseRows RowsBits_twoSortedMarkedMacroWriter table []))

private theorem rootRowsProgram_run {n : ℕ} (table : Fin n → List ℕ) (labels : List (Fin n)) :
    (rootRowsProgram table).run labels = labels.map table := by
  simp [rootRowsProgram,chooseRows_run]

private theorem privateRowsProgram_run {n : ℕ} (table : Fin n → MarkRows) (labels : List (Fin n)) :
    (privateRowsProgram table).run labels = (labels.map table).flatten := by
  simp [privateRowsProgram]
  exact congrArg List.flatten (congrArg (fun f => labels.map f) (funext fun i => chooseRows_run RowsBits_twoSortedMarkedMacroWriter table [] i))

abbrev LabelPairBits (leftLabels rightLabels : ℕ) :=
  prodBitEncoding (listBitEncoding (finBitEncoding leftLabels))
    (listBitEncoding (finBitEncoding rightLabels))

def templateMarksProgram :
    Program (List (Fin leftLabels) × List (Fin rightLabels)) (MarkRows × MarkRows)
      (LabelPairBits leftLabels rightLabels) (prodBitEncoding RowsBits_twoSortedMarkedMacroWriter RowsBits_twoSortedMarkedMacroWriter) := by
  let lefts := projectFirst (listBitEncoding (finBitEncoding leftLabels))
    (listBitEncoding (finBitEncoding rightLabels))
  let rights := projectSecond (listBitEncoding (finBitEncoding leftLabels))
    (listBitEncoding (finBitEncoding rightLabels))
  let append := appendFramedList RowBits_twoSortedMarkedMacroWriter
  let leftRoot := (rootRowsProgram fun i => (left i).rootMarks.map Fin.val).comp lefts
  let leftSame := (privateRowsProgram fun i => List.ofFn fun j => ((left i).sameMarks j).map Fin.val).comp lefts
  let leftOpp := (privateRowsProgram fun i => List.ofFn fun j => ((right i).oppositeMarks j).map Fin.val).comp rights
  let rightRoot := (rootRowsProgram fun i => (right i).rootMarks.map Fin.val).comp rights
  let rightOpp := (privateRowsProgram fun i => List.ofFn fun j => ((left i).oppositeMarks j).map Fin.val).comp lefts
  let rightSame := (privateRowsProgram fun i => List.ofFn fun j => ((right i).sameMarks j).map Fin.val).comp rights
  exact (append.comp ((append.comp (leftRoot.fanout leftSame)).fanout leftOpp)).fanout
    (append.comp ((append.comp (rightRoot.fanout rightOpp)).fanout rightSame))

theorem templateMarksProgram_run (law : input.MarkedResidueLaw left right) :
    (templateMarksProgram left right).run input.val.2 = (input.markedAssembly left right law).input.publicRecord.2 := by
  have leftRows {A : Type} (f : Fin leftLabels → A) :
      (List.ofFn fun v => f (input.leftLabel v)) = input.val.2.1.map f := ofFn_getCast _ input.property.1 f
  have rightRows {A : Type} (f : Fin rightLabels → A) :
      (List.ofFn fun v => f (input.rightLabel v)) = input.val.2.2.map f := ofFn_getCast _ input.property.2 f
  apply Prod.ext
  · rw [(input.markedAssembly left right law).publicRecord_left]
    simp [templateMarksProgram,rootRowsProgram_run,privateRowsProgram_run,markedAssembly,Function.comp_def]
    rw [leftRows (fun i => (left i).rootMarks.map Fin.val),
      leftRows (fun i => List.ofFn fun j => ((left i).sameMarks j).map Fin.val),
      rightRows (fun i => List.ofFn fun j => ((right i).oppositeMarks j).map Fin.val)]
  · rw [(input.markedAssembly left right law).publicRecord_right]
    simp [templateMarksProgram,rootRowsProgram_run,privateRowsProgram_run,markedAssembly,Function.comp_def]
    rw [rightRows (fun i => (right i).rootMarks.map Fin.val),
      leftRows (fun i => List.ofFn fun j => ((left i).oppositeMarks j).map Fin.val),
      rightRows (fun i => List.ofFn fun j => ((right i).sameMarks j).map Fin.val)]

/-- The labelled inputs satisfying the residue law. -/
abbrev MarkedResidueInputs :=
  {input : LabelledMacroPlaneInput leftLabels rightLabels // input.MarkedResidueLaw left right}

/-- The bit encoding of the labelled inputs satisfying the residue law. -/
abbrev markedResidueInputBits :=
  (labelledMacroPlaneInputBits leftLabels rightLabels).restrict (fun input => input.MarkedResidueLaw left right)

/-- Print the legal marked macro graph using fixed finite row tables
and the checked variable incidence writer. -/
def markedQueryProgram :
    Program (MarkedResidueInputs left right) (ResidueInput R)
      (markedResidueInputBits left right) (residueInputBits R) := by
  let graph := LabelledMacroPlaneInput.variableQueryProgram
    (fun i => (left i).code) (fun i => (right i).code)
    (fun i => (left i).plane) (fun i => (right i).plane)
  let labels := (projectSecond publicInputBits (LabelPairBits leftLabels rightLabels)).restrictInput
    (predicate := fun row => row.2.1.length = row.1.val.leftVertices ∧ row.2.2.length = row.1.val.rightVertices)
  let marks := (templateMarksProgram left right).comp labels
  let record := (graph.fanout marks).restrictInput (predicate := fun input => input.MarkedResidueLaw left right)
  let assembly (input : MarkedResidueInputs left right) := input.val.markedAssembly left right input.property
  have exactRecord (input : MarkedResidueInputs left right) : record.run input = (assembly input).input.publicRecord := by
    apply Prod.ext
    · rfl
    · exact templateMarksProgram_run input.val left right input.property
  let checked := record.certifyOutput (fun input => exactRecord input ▸ (assembly input).input.publicRecord_valid)
  let decoded := (certifiedRecordToFieldedProgram P).comp checked
  let raw := decoded.transport (fun input => (assembly input).input) (fun input => by
    apply FieldedInput.publicRecord_injective P
    change (CertifiedFieldedRecord.toFieldedInput (checked.run input)).publicRecord = _
    rw [CertifiedFieldedRecord.toFieldedInput_publicRecord]
    exact exactRecord input)
  exact raw.certifyOutput (fun input => (assembly input).input_legal)

/-- The marked query program returns the query of the marked assembly. -/
@[simp] theorem markedQueryProgram_run (input : MarkedResidueInputs left right) :
    (markedQueryProgram left right).run input = (input.val.markedAssembly left right input.property).query := rfl

end LabelledMacroPlaneInput

end SymPlGH.TwoSorted
