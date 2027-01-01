module

public import SymPlGH.Complexity.Structured.MalTsevConstraintFoldCorrect
public import SymPlGH.Complexity.Structured.MalTsevConstraintSupportPreservation

/-!
# Shared labels in an occurrence support frame

A tied pair is an equality constraint on two physical occurrences.
The constraint fold inserts all ties in a common Mal'tsev frame,
compressing between insertions. The original occurrence order is
retained in the output rows.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Core SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

variable {d n : ℕ}

abbrev RecordSharedLabelFrame.rowsBits (d : ℕ) := listBitEncoding (listBitEncoding (finBitEncoding d))
open RecordSharedLabelFrame
abbrev RecordSharedLabelFrame.frameBits (d : ℕ) := prodBitEncoding (listBitEncoding unitBitEncoding) (rowsBits d)
local notation "Pair" => prodBitEncoding natBitEncoding natBitEncoding
local notation "Indices" => listBitEncoding natBitEncoding
local notation "Equalities" => listBitEncoding Pair

def tiedLabelEntry (d : ℕ) (pair : ℕ × ℕ) : List ℕ × List (List (Fin d)) :=
  ([pair.1, pair.2], (List.finRange d).map fun a => [a, a])

def tiedLabelEntryProgram (d : ℕ) : Program (ℕ × ℕ) (List ℕ × List (List (Fin d))) Pair
    (prodBitEncoding Indices (rowsBits d)) :=
  let singleton := singletonFramedList natBitEncoding
  let first := singleton.comp (projectFirst natBitEncoding natBitEncoding)
  let second := singleton.comp (projectSecond natBitEncoding natBitEncoding)
  let indices := (appendFramedList natBitEncoding).comp (first.fanout second)
  indices.fanout (constant Pair (rowsBits d) (tiedLabelEntry d (0, 0)).2)

private theorem tiedLabelEntryProgram_run (pair : ℕ × ℕ) :
    (tiedLabelEntryProgram d).run pair = tiedLabelEntry d pair := rfl

/-- Enforce the recorded equalities without enumerating the
assignments that satisfy them. -/
def recordSharedLabelFrameProgram (d : ℕ) (fallback : Fin d) (op : Fin d → Fin d → Fin d → Fin d) :
    Program ((List Unit × List (List (Fin d))) × List (ℕ × ℕ))
      (List Unit × List (List (Fin d))) (prodBitEncoding (frameBits d) Equalities) (frameBits d) :=
  (malTsevConstraintFoldProgram d 2 fallback op).comp
    ((mapFramedList (tiedLabelEntryProgram d)).mapSecond (frameBits d))

/-- Running `recordSharedLabelFrameProgram` on `(initial, ties)` returns
    `(malTsevConstraintFoldProgram d 2 fallback op).run (initial, ties.map (tiedLabelEntry d))`. -/
theorem recordSharedLabelFrameProgram_run (fallback : Fin d) (op : Fin d → Fin d → Fin d → Fin d)
    (initial : List Unit × List (List (Fin d))) (ties : List (ℕ × ℕ)) :
    (recordSharedLabelFrameProgram d fallback op).run (initial, ties) =
      (malTsevConstraintFoldProgram d 2 fallback op).run (initial, ties.map (tiedLabelEntry d)) := by
  simp only [recordSharedLabelFrameProgram, Program.comp_run, Program.mapSecond_run,
    mapFramedList_run]
  rw [show (tiedLabelEntryProgram d).run = tiedLabelEntry d from funext tiedLabelEntryProgram_run]

/-- Every listed pair of physical occurrences reads the same label. -/
def RespectsSharedLabels (fallback : Fin d) (ties : List (ℕ × ℕ)) (tuple : Fin n → Fin d) : Prop :=
  ∀ pair ∈ ties, ((List.ofFn tuple)[pair.1]?).getD fallback = ((List.ofFn tuple)[pair.2]?).getD fallback

private theorem tiedLabelEntry_satisfied (fallback : Fin d) (pair : ℕ × ℕ) (tuple : Fin n → Fin d) :
    MalTsevConstraintSatisfied fallback (tiedLabelEntry d pair) tuple ↔
      ((List.ofFn tuple)[pair.1]?).getD fallback = ((List.ofFn tuple)[pair.2]?).getD fallback := by
  unfold MalTsevConstraintSatisfied malTsevProjectedKey tiedLabelEntry
  simp only [List.map_cons, List.map_nil, List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨x, h⟩
    exact (List.cons.inj h).1.symm.trans (List.cons.inj (List.cons.inj h).2).1
  · intro same
    rw [same]
    exact ⟨_, rfl⟩

private theorem tiedLabelEntry_spec (fallback : Fin d) (op : Fin d → Fin d → Fin d → Fin d)
    (pair : ℕ × ℕ) (inside : pair.1 < n ∧ pair.2 < n) :
    MalTsevConstraintEntrySpec n fallback op 2 (tiedLabelEntry d pair) := by
  rcases inside with ⟨first, second⟩
  have read (tuple : Fin n → Fin d) :
      MalTsevConstraintSatisfied fallback (tiedLabelEntry d pair) tuple ↔
        tuple ⟨pair.1, first⟩ = tuple ⟨pair.2, second⟩ := by
    rw [tiedLabelEntry_satisfied]
    have firstInside : pair.1 < (List.ofFn tuple).length := by simpa using first
    have secondInside : pair.2 < (List.ofFn tuple).length := by simpa using second
    simp only [List.getElem?_eq_getElem firstInside, List.getElem?_eq_getElem secondInside,
      Option.getD_some, List.getElem_ofFn]
  refine ⟨rfl, ?_, ?_⟩
  · intro index member
    simp only [tiedLabelEntry, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> assumption
  · intro x y z hx hy hz
    rw [read] at hx hy hz ⊢
    rw [hx, hy, hz]

/-- The construction keeps a full frame of the tied support. Its
initial frame may come from independent occurrences of a tree. -/
theorem recordSharedLabelFrameProgram_isFrame
    (fallback : Fin d) (op : Fin d → Fin d → Fin d → Fin d) (malTsev : IsMalTsev op)
    (relation : (Fin n → Fin d) → Prop) (preserves : PreservesRelation op relation)
    (markers : List Unit) (size : markers.length = n)
    (rows : List (List (Fin d))) (rowSize : ∀ row ∈ rows, row.length = n)
    (frame : MalTsevFrame relation (fun tuple => List.ofFn tuple ∈ rows))
    (ties : List (ℕ × ℕ)) (inside : ∀ pair ∈ ties, pair.1 < n ∧ pair.2 < n) :
    MalTsevFrame (fun tuple => relation tuple ∧ RespectsSharedLabels fallback ties tuple)
      (fun tuple => List.ofFn tuple ∈ ((recordSharedLabelFrameProgram d fallback op).run ((markers, rows), ties)).2) := by
  simp only [recordSharedLabelFrameProgram_run]
  by_cases positive : 0 < n
  swap
  · have empty : ties = [] := by
      cases ties with
      | nil => rfl
      | cons pair rest =>
          have impossible := (inside pair List.mem_cons_self).1
          omega
    subst ties
    simpa [RespectsSharedLabels, stateAfter] using frame
  have assembly := malTsevConstraintFoldProgram_isFrame fallback op malTsev 2 relation preserves
    markers size positive rows rowSize frame (ties.map (tiedLabelEntry d)) (by
      intro entry member
      obtain ⟨pair, present, rfl⟩ := List.mem_map.mp member
      exact tiedLabelEntry_spec fallback op pair (inside pair present))
  have same : MalTsevConstraintConjunction fallback relation (ties.map (tiedLabelEntry d)) =
      fun tuple => relation tuple ∧ RespectsSharedLabels fallback ties tuple := by
    funext tuple
    apply propext
    simp only [MalTsevConstraintConjunction, RespectsSharedLabels, List.forall_mem_map, tiedLabelEntry_satisfied]
  rwa [same] at assembly

/-- The shared label frame keeps the marker list. -/
theorem recordSharedLabelFrameProgram_markers
    (fallback : Fin d) (op : Fin d → Fin d → Fin d → Fin d)
    (markers : List Unit) (rows : List (List (Fin d))) (ties : List (ℕ × ℕ)) :
    ((recordSharedLabelFrameProgram d fallback op).run ((markers, rows), ties)).1 = markers := by
  rw [recordSharedLabelFrameProgram_run, malTsevConstraintFoldProgram_markers]

/-- Every row of the shared label frame has length the number of markers. -/
theorem recordSharedLabelFrameProgram_rowLength
    (fallback : Fin d) (op : Fin d → Fin d → Fin d → Fin d)
    (markers : List Unit) (size : markers.length = n)
    (rows : List (List (Fin d))) (rowSize : ∀ row ∈ rows, row.length = n)
    (ties : List (ℕ × ℕ)) (row : List (Fin d))
    (member : row ∈ ((recordSharedLabelFrameProgram d fallback op).run ((markers, rows), ties)).2) :
    row.length = n := by
  rw [recordSharedLabelFrameProgram_run] at member
  exact malTsevConstraintFoldProgram_row_length fallback op 2 markers size rows rowSize _ row member

end SymPlGH.Record
