module

public import SymPlGH.Complexity.Structured.FramedListFirstIndex
public import SymPlGH.Complexity.Structured.FramedListPrefixRange
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.RetainedFramedFilter

/-!
# Dense dart tables with an original-index crosswalk

A cut retains a sublist of the original dart numbers, in original
order. This row maps dense positions to original indices. Selection
and first occurrence read tables through the crosswalk in either
direction. Every scan is paid for by a physically encoded list.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Complexity SymPlGH.Complexity.Structured

abbrev NumericDartCrosswalk.NatWord := natBitEncoding
open NumericDartCrosswalk
abbrev NumericDartCrosswalk.Row := listBitEncoding NatWord
abbrev NumericDartCrosswalk.Rows := prodBitEncoding Row Row

/-- Dense-to-original numbers for the darts outside the erased roster. -/
def dartCrosswalk (count : ℕ) (erase : List ℕ) : List ℕ :=
  (List.range count).filter (fun dart => decide (dart ∉ erase))

/-- A dart lies in the crosswalk exactly when it is below the count and not erased. -/
@[simp] theorem mem_dartCrosswalk {count dart : ℕ} {erase : List ℕ} :
    dart ∈ dartCrosswalk count erase ↔ dart < count ∧ dart ∉ erase := by
  simp [dartCrosswalk]

/-- The dart crosswalk has no repetitions. -/
theorem dartCrosswalk_nodup (count : ℕ) (erase : List ℕ) :
    (dartCrosswalk count erase).Nodup :=
  List.nodup_range.filter _

/-- Original flags outside the erased numeric roster, with dense
names given by the positions in the printed crosswalk. -/
def dartCrosswalkNumber (count : ℕ) (erase : List ℕ) :
    {dart : Fin count // dart.val ∉ erase} ≃ Fin (dartCrosswalk count erase).length where
  toFun dart := ⟨(dartCrosswalk count erase).idxOf dart.val.val,
    List.idxOf_lt_length_of_mem (mem_dartCrosswalk.mpr ⟨dart.val.isLt,dart.prop⟩)⟩
  invFun i :=
    let mem := mem_dartCrosswalk.mp (List.get_mem _ i)
    ⟨⟨(dartCrosswalk count erase).get i,mem.1⟩,mem.2⟩
  left_inv dart := by
    apply Subtype.ext
    apply Fin.ext
    exact List.idxOf_get _
  right_inv i := Fin.ext (List.get_idxOf (dartCrosswalk_nodup count erase) i)

/-- The crosswalk number of a dart is its index in the crosswalk. -/
@[simp] theorem dartCrosswalkNumber_val (count : ℕ) (erase : List ℕ)
    (dart : {dart : Fin count // dart.val ∉ erase}) :
    (dartCrosswalkNumber count erase dart).val = (dartCrosswalk count erase).idxOf dart.val.val :=
  rfl

/-- The crosswalk entry at an index is the original dart. -/
@[simp] theorem dartCrosswalkNumber_symm_val (count : ℕ) (erase : List ℕ)
    (i : Fin (dartCrosswalk count erase).length) :
    ((dartCrosswalkNumber count erase).symm i).val.val = (dartCrosswalk count erase).get i :=
  rfl

noncomputable def retainedDartTest :
    Program ((List ℕ × List ℕ) × ℕ) Bool (prodBitEncoding Rows NatWord) boolBitEncoding := by
  let rows := projectFirst Rows NatWord
  let erased := (projectSecond Row Row).comp rows
  let dart := projectSecond Rows NatWord
  let first := (firstIndexFramedList NatWord).comp (dart.fanout erased)
  let size := (lengthFramedList NatWord).comp erased
  exact equal.comp (first.fanout size)

private theorem retainedDartTest_run (rotation erase : List ℕ) (dart : ℕ) :
    retainedDartTest.run ((rotation,erase),dart) = decide (dart ∉ erase) := by
  simp only [retainedDartTest,Program.comp_run,Program.fanout_run,projectFirst_run,projectSecond_run,
    firstIndexFramedList_run,lengthFramedList_run,equal_run,List.idxOf_eq_length_iff]

/-- Enumerate the indices physically present in the original row, then
keep just those outside the erased list. -/
noncomputable def dartCrosswalkProgram : Program (List ℕ × List ℕ) (List ℕ) Rows Row := by
  let row := projectFirst Row Row
  let size := (lengthFramedList NatWord).comp row
  let addresses := (framedPrefixRange NatWord).comp (size.fanout row)
  exact retainedFramedFilter Rows NatWord addresses retainedDartTest

/-- Running `dartCrosswalkProgram` on `(rotation,erase)` returns `dartCrosswalk rotation.length
    erase`. -/
@[simp] theorem dartCrosswalkProgram_run (rotation erase : List ℕ) :
    dartCrosswalkProgram.run (rotation,erase) = dartCrosswalk rotation.length erase := by
  simp [dartCrosswalkProgram,retainedDartTest_run,dartCrosswalk]

/-- Gather entries in a full original-index table at the printed
original indices. -/
noncomputable def gatherDartRowProgram : Program (List ℕ × List ℕ) (List ℕ) Rows Row :=
  retainedWordRow ((selectFramedListGetD NatWord 0).comp (swapProduct Row NatWord))

/-- Running `gatherDartRowProgram` on `(row,origins)` returns `origins.map (fun dart =>
    row[dart]?.getD 0)`. -/
@[simp] theorem gatherDartRowProgram_run (row origins : List ℕ) :
    gatherDartRowProgram.run (row,origins) = origins.map (fun dart => row[dart]?.getD 0) := by
  simp [gatherDartRowProgram]

/-- Replace a row of target darts by their dense ranks in the crosswalk. -/
noncomputable def rankDartRowProgram : Program (List ℕ × List ℕ) (List ℕ) Rows Row :=
  retainedWordRow ((firstIndexFramedList NatWord).comp (swapProduct Row NatWord))

/-- Running `rankDartRowProgram` on `(origins,targets)` returns `targets.map origins.idxOf`. -/
@[simp] theorem rankDartRowProgram_run (origins targets : List ℕ) :
    rankDartRowProgram.run (origins,targets) = targets.map origins.idxOf := by
  simp [rankDartRowProgram]

/-- An original-index read that follows a typed successor prints its
conjugate under dense numbering. -/
theorem rankedDartRow_eq {D : Type*} (origins : List ℕ)
    (number : D ≃ Fin origins.length) (original : D → ℕ)
    (readOrigin : ∀ i, origins.get i = original (number.symm i))
    (readRank : ∀ d, (number d).val = origins.idxOf (original d))
    (step : D → D) (row : ℕ → ℕ)
    (readStep : ∀ d, row (original d) = original (step d)) :
    origins.map (fun d => origins.idxOf (row d)) =
      List.ofFn (fun i => (number (step (number.symm i))).val) := by
  rw [← List.ofFn_getElem_eq_map origins]
  congr 1
  funext i
  change origins.idxOf (row (origins.get i)) = _
  rw [readOrigin,readStep,readRank]

end SymPlGH.Source
