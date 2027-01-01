module

public import SymPlGH.Complexity.Structured.IndexedRetainedWordRow
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.ProductRouting
public import SymPlGH.Bridge.PermutationTableWordProgramCorrect

/-!
# Source-paid table for a selected coordinate transposition

The physical arity markers supply one output position each. A retained
binary index selects the coordinate exchanged with position zero. The
entry client tests two binary equalities and writes the transposition
table without looping on the decoded index.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev CaiChenSelectedSwapTableProgram.Markers := listBitEncoding unitBitEncoding
open CaiChenSelectedSwapTableProgram
abbrev IndexEntry :=
  prodBitEncoding natBitEncoding unitBitEncoding
abbrev CaiChenSelectedSwapTableProgram.EntryInput :=
  prodBitEncoding natBitEncoding IndexEntry

/-- Total numeric entry of the first/selected transposition table. -/
def selectedSwapTableValue (chosen index : ℕ) : ℕ :=
  if index = chosen then 0
  else if index = 0 then chosen else index

/-- Costed binary equality and selection for one physical table cell. -/
noncomputable def selectedSwapTableEntryProgram :
    Program (ℕ × (ℕ × Unit)) ℕ
      EntryInput natBitEncoding := by
  let chosen : Program _ _ EntryInput natBitEncoding :=
    projectFirst natBitEncoding IndexEntry
  let indexed : Program _ _ EntryInput IndexEntry :=
    projectSecond natBitEncoding IndexEntry
  let index : Program _ _ EntryInput natBitEncoding :=
    (projectFirst natBitEncoding unitBitEncoding).comp indexed
  let zero : Program _ _ EntryInput natBitEncoding :=
    constant EntryInput natBitEncoding 0
  let isZero : Program _ _ EntryInput boolBitEncoding :=
    equal.comp (index.fanout zero)
  let isChosen : Program _ _ EntryInput boolBitEncoding :=
    equal.comp (index.fanout chosen)
  let whenOther : Program _ _ EntryInput natBitEncoding :=
    (selectByBool natBitEncoding).comp
      (isZero.fanout (chosen.fanout index))
  exact (selectByBool natBitEncoding).comp
    (isChosen.fanout (zero.fanout whenOther))

/-- `selectedSwapTableEntryProgram` computes `selectedSwapTableValue`. -/
@[simp] theorem selectedSwapTableEntryProgram_run
    (chosen index : ℕ) (marker : Unit) :
    selectedSwapTableEntryProgram.run
      (chosen, (index, marker)) =
        selectedSwapTableValue chosen index := by
  simp [selectedSwapTableEntryProgram,
    selectedSwapTableValue]

/-- A standard-TM2 printer from the complete physical arity row and
selected binary index to the full numeric transposition table. -/
noncomputable def selectedSwapTableProgram :
    Program (List Unit × ℕ) (List ℕ)
      (prodBitEncoding Markers natBitEncoding)
      (listBitEncoding natBitEncoding) :=
  (indexedRetainedWordRow
    selectedSwapTableEntryProgram).comp
      (swapProduct Markers natBitEncoding)

/-- The selected swap table lists the table value at each position. -/
@[simp] theorem selectedSwapTableProgram_run
    (markers : List Unit) (chosen : ℕ) :
    selectedSwapTableProgram.run (markers, chosen) =
      markers.mapIdx fun index _ =>
        selectedSwapTableValue chosen index := by
  simp [selectedSwapTableProgram]

/-- On a valid selected coordinate, the physical output is the exact
finite transposition table consumed by the costed word printer. -/
theorem selectedSwapTableProgram_eq_naturalTable
    (n : ℕ) (markers : List Unit)
    (hlen : markers.length = n + 1)
    (chosen : Fin (n + 1)) :
    selectedSwapTableProgram.run (markers, chosen.val) =
      SymPlGH.Bridge.naturalTable
        (Equiv.swap ⟨0, Nat.zero_lt_succ n⟩ chosen) := by
  rw [selectedSwapTableProgram_run, List.mapIdx_eq_ofFn]
  unfold SymPlGH.Bridge.naturalTable
  simp only [hlen]
  congr 1
  funext index
  change selectedSwapTableValue chosen.val index.val =
    (Equiv.swap ⟨0, Nat.zero_lt_succ n⟩ chosen index).val
  by_cases hchosen : index = chosen
  · subst index
    simp [selectedSwapTableValue]
  · by_cases hzero : index = ⟨0, Nat.zero_lt_succ n⟩
    · subst index
      simp [selectedSwapTableValue]
    · have hchosenVal : index.val ≠ chosen.val := by
        intro heq
        exact hchosen (Fin.ext heq)
      have hzeroVal : index.val ≠ 0 := by
        intro heq
        exact hzero (Fin.ext heq)
      have hzeroNumeral : index ≠ (0 : Fin (n + 1)) := by
        intro heq
        exact hzero (by simpa using heq)
      simp [selectedSwapTableValue, hchosenVal, hzeroVal,
        Equiv.swap_apply_def, hchosen, hzeroNumeral]

end SymPlGH.Problem.CaiChen
