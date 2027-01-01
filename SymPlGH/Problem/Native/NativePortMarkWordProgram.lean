module

public import SymPlGH.Problem.TwoSorted.TwoSortedFieldedPublicWriter
public import SymPlGH.Problem.Marked.MarkedAppendPortWord
public import SymPlGH.Problem.Native.NativeRailTemplateExact
public import SymPlGH.Complexity.Structured.IndexedRetainedWordRow
public import SymPlGH.Complexity.Structured.Natural

/-!
# Append a mark word at a local numbered vertex

The bound on each supplied label is the original field bound of
the specified shore. The writer visits every physical row and
appends the supplied word only at the given numeric address.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.Complexity.Structured
open SymPlGH.TwoSorted.NativeRailPiece
open scoped Classical

variable {l r : ℕ} {P : Presentation l r}

/-- The index of a shore mark. -/
def shoreMarkIndex (side : Bool) : ShoreMark P side → ℕ :=
  match side with
  | false => Fin.val
  | true => Fin.val

/-- The number of marks of a shore. -/
def shoreMarkCount (P : Presentation l r) (side : Bool) : ℕ :=
  if side then P.rightFields.length else P.leftFields.length

/-- Shore mark indices are below the number of marks. -/
theorem shoreMarkIndex_lt (side : Bool) (mark : ShoreMark P side) :
    shoreMarkIndex side mark < shoreMarkCount P side := by
  cases side
  · exact mark.isLt
  · exact mark.isLt

/-- The literal original palette labels on one shore. -/
abbrev NumberedShoreWord (P : Presentation l r) (side : Bool) :=
  {row : List ℕ // ∀ i ∈ row, i < shoreMarkCount P side}

namespace NumberedShoreWord

/-- The numbered word of a mark word. -/
def ofMarks (side : Bool) (word : List (ShoreMark P side)) : NumberedShoreWord P side :=
  ⟨word.map (shoreMarkIndex side),by
    intro i hi
    obtain ⟨mark,_,rfl⟩ := List.mem_map.mp hi
    exact shoreMarkIndex_lt side mark⟩

/-- The marks of a numbered word. -/
def labels (side : Bool) (word : NumberedShoreWord P side) : List (ShoreMark P side) :=
  match side with
  | false => word.val.pmap (fun i h => (⟨i,h⟩ : Fin P.leftFields.length)) word.property
  | true => word.val.pmap (fun i h => (⟨i,h⟩ : Fin P.rightFields.length)) word.property

private theorem restore_fin_labels {k : ℕ} (word : List (Fin k)) (valid : ∀ i ∈ word.map Fin.val, i < k) :
    (word.map Fin.val).pmap (fun i h => (⟨i,h⟩ : Fin k)) valid = word := by
  induction word with
  | nil => rfl
  | cons i word ih =>
    change i :: _ = i :: word
    apply congrArg (i :: ·)
    exact ih (fun n hn => valid n (List.mem_cons_of_mem i.val hn))

/-- Reading the labels of the mark word built from a list of marks gives that list back. -/
@[simp] theorem labels_ofMarks (side : Bool) (word : List (ShoreMark P side)) :
    labels side (ofMarks side word) = word := by
  cases side
  · exact restore_fin_labels word _
  · exact restore_fin_labels word _

/-- The indices of the labels of a word are the word. -/
@[simp] theorem labels_indices (side : Bool) (word : NumberedShoreWord P side) :
    (labels side word).map (shoreMarkIndex side) = word.val := by
  cases side <;> rcases word with ⟨word,valid⟩ <;>
    induction word with
    | nil => rfl
    | cons i word ih =>
      change i :: _ = i :: word
      exact congrArg (i :: ·) (ih (fun j hj => valid j (List.mem_cons_of_mem i hj)))

end NumberedShoreWord

/-- Update a single row in the selected shore's literal numbering.
All edges and the unused shore's rows are the original ones. -/
def FieldedInput.appendMarkWordAt (input : FieldedInput P) (side : Bool)
    (address : ℕ) (extra : List (ShoreMark P side)) : FieldedInput P :=
  match side with
  | false =>
    { graph := input.graph
      leftMarks := fun v => input.leftMarks v ++ if v.val = address then (show List (Fin P.leftFields.length) from extra) else []
      rightMarks := input.rightMarks }
  | true =>
    { graph := input.graph
      leftMarks := input.leftMarks
      rightMarks := fun v => input.rightMarks v ++ if v.val = address then (show List (Fin P.rightFields.length) from extra) else [] }

abbrev N_nativePortMarkWordProgram := natBitEncoding
abbrev NativePortMarkWordProgram.Word := listBitEncoding N_nativePortMarkWordProgram
open NativePortMarkWordProgram
abbrev NativePortMarkWordProgram.Words := listBitEncoding Word
abbrev Socket_nativePortMarkWordProgram := templateSocketBits
abbrev NativePortMarkWordProgram.MarkPair := prodBitEncoding Words Words
abbrev NativePortMarkWordProgram.Args := prodBitEncoding Socket_nativePortMarkWordProgram Word

/-- The extra word is valid for the shore carried by the address. -/
abbrev MarkAppendRequest (P : Presentation l r) :=
  {record : FieldedInput P × (TemplateSocket × List ℕ) //
    ∀ i ∈ record.2.2, i < shoreMarkCount P record.2.1.1}

/-- The bit encoding of `MarkAppendRequest P`. -/
abbrev markAppendRequestBits (P : Presentation l r) : BitEncoding (MarkAppendRequest P) :=
  BitEncoding.restrict (prodBitEncoding (fieldedInputBits P) Args)
    (fun record => ∀ i ∈ record.2.2, i < shoreMarkCount P record.2.1.1)

namespace MarkAppendRequest

/-- The input with the mark word appended. -/
def output (request : MarkAppendRequest P) : FieldedInput P :=
  let address := request.val.2.1
  let word : NumberedShoreWord P address.1 := ⟨request.val.2.2,request.property⟩
  request.val.1.appendMarkWordAt address.1 address.2 (word.labels address.1)

end MarkAppendRequest

def rowAppendProgram :
    Program ((ℕ × List ℕ) × (ℕ × List ℕ)) (List ℕ) (prodBitEncoding (prodBitEncoding N_nativePortMarkWordProgram Word)
      (prodBitEncoding N_nativePortMarkWordProgram Word)) Word :=
  let Pair := prodBitEncoding N_nativePortMarkWordProgram Word
  let request := projectFirst Pair Pair
  let current := projectSecond Pair Pair
  let address := (projectFirst N_nativePortMarkWordProgram Word).comp request
  let index := (projectFirst N_nativePortMarkWordProgram Word).comp current
  let old := (projectSecond N_nativePortMarkWordProgram Word).comp current
  let more := (projectSecond N_nativePortMarkWordProgram Word).comp request
  let extended := (appendFramedList N_nativePortMarkWordProgram).comp (old.fanout more)
  (selectByBool Word).comp ((SymPlGH.Complexity.Structured.equal.comp (index.fanout address)).fanout (extended.fanout old))

private theorem rowAppendProgram_run (address : ℕ) (extra : List ℕ) (j : ℕ) (old : List ℕ) :
    rowAppendProgram.run ((address,extra),(j,old)) = old ++ if j = address then extra else [] := by
  by_cases hit : j = address <;> simp [rowAppendProgram,hit]

def markAppendRecordProgram :
    Program ((PlaneInput × (MarkRows × MarkRows)) × (TemplateSocket × List ℕ))
      (PlaneInput × (MarkRows × MarkRows)) (prodBitEncoding canonicalRecordBits Args) canonicalRecordBits := by
  let original := projectFirst canonicalRecordBits Args
  let request := projectSecond canonicalRecordBits Args
  let graph := (projectFirst publicInputBits MarkPair).comp original
  let oldMarkPair := (projectSecond publicInputBits MarkPair).comp original
  let left := (projectFirst Words Words).comp oldMarkPair
  let right := (projectSecond Words Words).comp oldMarkPair
  let socket := (projectFirst Socket_nativePortMarkWordProgram Word).comp request
  let rightShore := (projectFirst boolBitEncoding N_nativePortMarkWordProgram).comp socket
  let address := (projectSecond boolBitEncoding N_nativePortMarkWordProgram).comp socket
  let params := address.fanout ((projectSecond Socket_nativePortMarkWordProgram Word).comp request)
  let update := indexedRetainedWordRow rowAppendProgram
  let leftNew := update.comp (params.fanout left)
  let rightNew := update.comp (params.fanout right)
  let marks := (selectByBool MarkPair).comp
    (rightShore.fanout ((left.fanout rightNew).fanout (leftNew.fanout right)))
  exact graph.fanout marks

private theorem mapRows_markWord
    {c k : ℕ} (marks : Fin c → List (Fin k)) (addr : ℕ) (extra : List (Fin k)) :
    (List.ofFn (fun j => (marks j ++ if j.val = addr then extra else []).map Fin.val)) =
      (List.ofFn fun j => (marks j).map Fin.val).mapIdx
        (fun j row => row ++ if j = addr then extra.map Fin.val else []) := by
  rw [List.mapIdx_eq_ofFn]
  apply List.ext_getElem (by simp)
  intro j left right
  simp only [List.getElem_ofFn,List.map_append]
  by_cases hit : j = addr <;> simp [hit]

theorem markAppendRecordProgram_run (request : MarkAppendRequest P) :
    markAppendRecordProgram.run (request.val.1.publicRecord,request.val.2) =
      request.output.publicRecord := by
  rcases request with ⟨⟨input,⟨side,address⟩,word⟩,valid⟩
  simp only [markAppendRecordProgram,Program.comp_run,Program.fanout_run,
    projectFirst_run,projectSecond_run,selectByBool_run,indexedRetainedWordRow_run,rowAppendProgram_run]
  cases side
  · change (input.graph,((input.publicRecord.2.1.mapIdx
        (fun j row => row ++ if j = address then word else [])),input.publicRecord.2.2)) = _
    let marked : NumberedShoreWord P false := ⟨word,valid⟩
    have encoded : (marked.labels false).map Fin.val = word :=
      NumberedShoreWord.labels_indices false marked
    have read := mapRows_markWord input.leftMarks address (marked.labels false)
    rw [encoded] at read
    exact Prod.ext rfl (Prod.ext read.symm rfl)
  · change (input.graph,(input.publicRecord.2.1,
        input.publicRecord.2.2.mapIdx (fun j row => row ++ if j = address then word else []))) = _
    let marked : NumberedShoreWord P true := ⟨word,valid⟩
    have encoded : (marked.labels true).map Fin.val = word :=
      NumberedShoreWord.labels_indices true marked
    have read := mapRows_markWord input.rightMarks address (marked.labels true)
    rw [encoded] at read
    exact Prod.ext rfl (Prod.ext rfl read.symm)

/-- Read and write the official fielded word after appending the
runtime mark word at its one selected numeric address. -/
def fieldedAppendMarkWordProgram (P : Presentation l r) :
    Program (MarkAppendRequest P) (FieldedInput P) (markAppendRequestBits P) (fieldedInputBits P) := by
  let original := projectFirst (fieldedInputBits P) Args
  let update := markAppendRecordProgram.comp
    (((fieldedCanonicalRecordProgram P).comp original).fanout (projectSecond (fieldedInputBits P) Args))
  let record : Program (MarkAppendRequest P) _ (markAppendRequestBits P) canonicalRecordBits :=
    update.restrictInput (predicate := fun row => ∀ i ∈ row.2.2, i < shoreMarkCount P row.2.1.1)
  let exactRecord := record.transport (fun req => req.output.publicRecord) (by
    intro req
    change markAppendRecordProgram.run ((fieldedCanonicalRecordProgram P).run req.val.1,req.val.2) =
      req.output.publicRecord
    rw [fieldedCanonicalRecordProgram_run]
    exact markAppendRecordProgram_run req)
  let certified := exactRecord.certifyOutput (fun req => req.output.publicRecord_valid)
  exact ((certifiedRecordToFieldedProgram P).comp certified).transport MarkAppendRequest.output (by
    intro req
    apply FieldedInput.publicRecord_injective P
    rw [Program.comp_run,certifiedRecordToFieldedProgram_run,CertifiedFieldedRecord.toFieldedInput_publicRecord]
    rfl)

/-- The append mark word program computes the output of a mark append request. -/
@[simp] theorem fieldedAppendMarkWordProgram_run (P : Presentation l r) (request : MarkAppendRequest P) :
    (fieldedAppendMarkWordProgram P).run request = request.output := rfl

end SymPlGH.TwoSorted
