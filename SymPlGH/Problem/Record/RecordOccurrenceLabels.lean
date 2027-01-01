module

public import SymPlGH.Problem.Record.RecordLogicalPrefixFrame
public import SymPlGH.Complexity.Structured.FramedListEnumerate

/-!
# One assignment for all physical occurrences of a label

The word of representative indices has one index per occurrence.
Its initial segment lists one representative per logical variable
in the requested order, so the tied support projects to a prefix.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Core SymPlGH.Complexity.Structured

variable {d n m : ℕ}

/-- The occurrence word lists representative indices in the
logical prefix, and starts with the representatives themselves. -/
structure ValidOccurrenceLabels (logical occurrence : ℕ) (labels : List ℕ) : Prop where
  count : labels.length = occurrence
  range : ∀ label ∈ labels, label < logical
  representativePrefix : labels.take logical = List.range logical

namespace ValidOccurrenceLabels

variable {labels : List ℕ} (valid : ValidOccurrenceLabels n m labels)

include valid in
/-- Valid occurrence labels have at most as many logical slots as physical slots. -/
theorem logical_le : n ≤ m := by
  have size := congrArg List.length valid.representativePrefix
  rw [List.length_take, List.length_range, valid.count] at size
  exact size ▸ Nat.min_le_right n m

/-- The label of the `i`-th physical occurrence. -/
def labelAt (i : Fin m) : Fin n :=
  ⟨labels[i.val]'(valid.count.symm ▸ i.isLt),
    valid.range _ (List.getElem_mem (valid.count.symm ▸ i.isLt))⟩

/-- The label at a representative occurrence is its logical variable. -/
theorem labelAt_representative (i : Fin n) : valid.labelAt (Fin.castLE valid.logical_le i) = i := by
  apply Fin.ext
  have read (key : ℕ) : (labels.take n)[key]? = (List.range n)[key]? := by rw [valid.representativePrefix]
  have insidePrefix : i.val < (labels.take n).length := by rw [valid.representativePrefix, List.length_range]; exact i.isLt
  have insideRange : i.val < (List.range n).length := by rw [List.length_range]; exact i.isLt
  have same := read i.val
  rw [List.getElem?_eq_getElem insidePrefix, List.getElem?_eq_getElem insideRange,
    List.getElem_take, List.getElem_range, Option.some.injEq] at same
  exact same

include valid in
/-- Every indexed label pair of valid occurrence labels lies below the physical count. -/
theorem ties_in_range (pair : ℕ × ℕ) (member : pair ∈ labels.mapIdx (fun i j => (i, j))) :
    pair.1 < m ∧ pair.2 < m := by
  obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp member
  exact ⟨valid.count ▸ hi, (valid.range _ (List.getElem_mem hi)).trans_le valid.logical_le⟩

private theorem get_label (full : Fin m → Fin d) (fallback : Fin d) (j : Fin m) :
    ((List.ofFn full)[j.val]?).getD fallback = full j := by
  have inside : j.val < (List.ofFn full).length := by simp
  simp only [List.getElem?_eq_getElem inside, List.getElem_ofFn, Option.getD_some]

/-- The equality constraints identify every occurrence with its
declared representative and leave the representative values free. -/
theorem respectsSharedLabels_iff (fallback : Fin d) (full : Fin m → Fin d) :
    RespectsSharedLabels fallback (labels.mapIdx (fun i j => (i, j))) full ↔
      ∀ j : Fin m, full j = full (Fin.castLE valid.logical_le (valid.labelAt j)) := by
  constructor
  · intro equal j
    have inside : j.val < labels.length := valid.count.symm ▸ j.isLt
    have h := equal (j.val, labels[j.val]) (List.mem_mapIdx.mpr ⟨j.val, inside, rfl⟩)
    exact (get_label full fallback j).symm.trans
      (h.trans (get_label full fallback (Fin.castLE valid.logical_le (valid.labelAt j))))
  · intro reads pair member
    obtain ⟨i, inside, rfl⟩ := List.mem_mapIdx.mp member
    let j : Fin m := ⟨i, valid.count ▸ inside⟩
    exact (get_label full fallback j).trans
      ((reads j).trans (get_label full fallback (Fin.castLE valid.logical_le (valid.labelAt j))).symm)

/-- The tied occurrence support projected onto the logical prefix
is exactly evaluation at the uniquely repeated assignment. -/
theorem tiedPrefix_iff (fallback : Fin d) (relation : (Fin m → Fin d) → Prop) (pre : Fin n → Fin d) :
    OrderedPrefixRelation valid.logical_le
      (fun full => relation full ∧ RespectsSharedLabels fallback (labels.mapIdx (fun i j => (i, j))) full) pre ↔
      relation (pre ∘ valid.labelAt) := by
  constructor
  · rintro ⟨full, ⟨live, equal⟩, readsPrefix⟩
    have same : full = pre ∘ valid.labelAt := by
      funext j
      exact ((valid.respectsSharedLabels_iff fallback full).mp equal j).trans (readsPrefix _)
    exact same ▸ live
  · intro live
    have readsPrefix (i : Fin n) : (pre ∘ valid.labelAt) (Fin.castLE valid.logical_le i) = pre i :=
      congrArg pre (valid.labelAt_representative i)
    refine ⟨pre ∘ valid.labelAt, ⟨live, ?_⟩, readsPrefix⟩
    apply (valid.respectsSharedLabels_iff fallback _).mpr
    intro j
    exact (readsPrefix (valid.labelAt j)).symm

end ValidOccurrenceLabels

local notation "C" => finBitEncoding d
local notation "Word" => listBitEncoding C
local notation "Indices" => listBitEncoding natBitEncoding

/-- Repeat a logical assignment at its physical occurrence order. -/
def replayOccurrenceLabelsProgram (fallback : Fin d) :
    Program (List (Fin d) × List ℕ) (List (Fin d)) (prodBitEncoding Word Indices) Word :=
  retainedWordRow ((selectFramedListGetD C fallback).comp (swapProduct Word natBitEncoding))

end SymPlGH.Record
