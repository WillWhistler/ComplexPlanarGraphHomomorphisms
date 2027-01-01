module

public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.FramedListFilter
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.FramedListFirstIndex
public import SymPlGH.Complexity.Structured.ProductRouting
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.Finite

/-!
# Costed indexed filtering for a mixed reverse cut

An encoded reverse-cut writer must retain precisely the unmarked
source vertices and wires in their physical order. The removed
indices are supplied as a framed numeric list; the program scans
actual source frames, tests each index against that list, and retains
the unmarked entries. No binary count is expanded into an unbounded
list. This is a proof-free numeric primitive; train certification and
edge renumbering remain separate.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev FiniteTrainFamilyShoreMixedNumericCutFilter.N := natBitEncoding
open FiniteTrainFamilyShoreMixedNumericCutFilter
abbrev FiniteTrainFamilyShoreMixedNumericCutFilter.B := boolBitEncoding
abbrev FiniteTrainFamilyShoreMixedNumericCutFilter.LN := listBitEncoding N

/-- Membership in a physically framed list of numeric indices. -/
noncomputable def numericCutIndexContainsProgram :
    Program (List ℕ × ℕ) Bool (prodBitEncoding LN N) B := by
  let marks := projectFirst LN N
  let index := projectSecond LN N
  let position := (firstIndexFramedList N).comp
    (index.fanout marks)
  let length := (lengthFramedList N).comp marks
  exact lessThan.comp (position.fanout length)

/-- The cut index program decides whether an index is marked. -/
@[simp] theorem numericCutIndexContainsProgram_run
    (marks : List ℕ) (index : ℕ) :
    numericCutIndexContainsProgram.run (marks, index) =
      decide (index ∈ marks) := by
  change decide (marks.idxOf index < marks.length) = _
  simp only [List.idxOf_lt_length_iff]

/-- Keep an indexed entry iff its numeric position is not marked. -/
noncomputable def numericCutKeepEntryProgram
    {Entry : Type} (encoding : BitEncoding Entry) :
    Program (List ℕ × (ℕ × Entry)) Bool
      (prodBitEncoding LN (prodBitEncoding N encoding)) B := by
  let I := prodBitEncoding LN (prodBitEncoding N encoding)
  let marks := projectFirst LN (prodBitEncoding N encoding)
  let index := (projectFirst N encoding).comp
    (projectSecond LN (prodBitEncoding N encoding))
  let contains := numericCutIndexContainsProgram.comp
    (marks.fanout index)
  let negate : Program Bool Bool B B :=
    ofFiniteDomain B B Bool.not
  exact negate.comp contains

/-- The keep test keeps unmarked entries. -/
@[simp] theorem numericCutKeepEntryProgram_run
    {Entry : Type} (encoding : BitEncoding Entry)
    (marks : List ℕ) (index : ℕ) (entry : Entry) :
    (numericCutKeepEntryProgram encoding).run
      (marks, (index, entry)) = decide (index ∉ marks) := by
  simp [numericCutKeepEntryProgram]

/-- Filter a complete framed list by its own generated zero-based
positions, using an arbitrary framed list of removed indices. -/
noncomputable def numericCutRemoveMarkedProgram
    {Entry : Type} (encoding : BitEncoding Entry) :
    Program (List ℕ × List Entry) (List Entry)
      (prodBitEncoding LN (listBitEncoding encoding))
      (listBitEncoding encoding) := by
  let indexedEncoding := prodBitEncoding N encoding
  let taggedEncoding := prodBitEncoding B encoding
  let inputEncoding := prodBitEncoding LN (listBitEncoding encoding)
  let marks := projectFirst LN (listBitEncoding encoding)
  let entries := projectSecond LN (listBitEncoding encoding)
  let indexed := (enumerateFramedList encoding).comp entries
  let annotatedClient : Program (List ℕ × (ℕ × Entry))
      (Bool × Entry)
      (prodBitEncoding LN indexedEncoding) taggedEncoding :=
    (numericCutKeepEntryProgram encoding).fanout
      ((projectSecond N encoding).comp
        (projectSecond LN indexedEncoding))
  let annotated := (retainedWordRow annotatedClient).comp
    (marks.fanout indexed)
  let kept := (filterFramedList
    (projectFirst B encoding)).comp annotated
  exact (mapFramedList (projectSecond B encoding)).comp kept

/-- The removal program drops the marked entries. -/
@[simp] theorem numericCutRemoveMarkedProgram_run
    {Entry : Type} (encoding : BitEncoding Entry)
    (marks : List ℕ) (entries : List Entry) :
    (numericCutRemoveMarkedProgram encoding).run (marks, entries) =
      ((entries.mapIdx fun index entry => (index, entry)).filter
        (fun pair => pair.1 ∉ marks)).map Prod.snd := by
  simp only [numericCutRemoveMarkedProgram, Program.comp_run,
    Program.fanout_run, projectFirst_run,
    projectSecond_run, enumerateFramedList_run,
    retainedWordRow_run, filterFramedList_run,
    mapFramedList_run]
  generalize entries.mapIdx (fun index entry => (index, entry)) = indexed
  have hpredicate :
      (fun pair : ℕ × Entry => !decide (pair.1 ∈ marks)) =
        (fun pair => decide (pair.1 ∉ marks)) := by
    funext pair
    by_cases h : pair.1 ∈ marks <;> simp [h]
  induction indexed with
  | nil => simp
  | cons pair rest ih =>
      rcases pair with ⟨index, entry⟩
      by_cases h : index ∈ marks
      · simp [numericCutKeepEntryProgram_run, h, hpredicate, ih]
      · simp only [List.filter_cons, List.map_cons,
          projectFirst_run,
          numericCutKeepEntryProgram_run]
        simp only [h]
        exact congrArg (List.cons entry) ih

end SymPlGH.Bridge
