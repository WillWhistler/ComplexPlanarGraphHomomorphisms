module

public import SymPlGH.Problem.CaiChen.CaiChenSelectedSwapTableProgram
public import SymPlGH.Problem.CaiChenAdjacent.CaiChenAdjacentFrontSchedule

/-!
# A source-paid adjacent word for a selected coordinate

The physical marker/index input prints the finite transposition table,
then the costed table-word machine emits its adjacent swap indices.
Its typed interpretation exchanges positions zero and `chosen`.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev Markers_caiChenSelectedSwapWordProgram := listBitEncoding unitBitEncoding

/-- The standard-TM2 adjacent-word printer with a source-paid full
coordinate marker list. -/
noncomputable def selectedSwapWordProgram :
    Program (List Unit × ℕ) (List ℕ)
      (prodBitEncoding Markers_caiChenSelectedSwapWordProgram natBitEncoding)
      (listBitEncoding natBitEncoding) :=
  adjacentWordFromFramedTable.comp selectedSwapTableProgram

/-- The typed adjacent pairs represented by the printed finite-table
word on a carrier of size `n+1`. -/
def selectedSwapWordPositions (n : ℕ)
    (chosen : Fin (n + 1)) :
    List (Fin (n + 1) × Fin (n + 1)) :=
  (adjacentWordOfTable n
    (Equiv.swap ⟨0, Nat.zero_lt_succ n⟩ chosen)).map
      fun index => (index.castSucc, index.succ)

/-- The physical printer emits exactly the left numeric positions of
the typed word, under the marker-length and selected-index proofs. -/
theorem selectedSwapWordProgram_run_valid
    (n : ℕ) (markers : List Unit)
    (hlen : markers.length = n + 1)
    (chosen : Fin (n + 1)) :
    selectedSwapWordProgram.run (markers, chosen.val) =
      (selectedSwapWordPositions n chosen).map
        fun pair => pair.1.val := by
  rw [selectedSwapWordProgram]
  change adjacentWordFromFramedTable.run
    (selectedSwapTableProgram.run (markers, chosen.val)) = _
  rw [selectedSwapTableProgram_eq_naturalTable n markers hlen chosen]
  rw [SymPlGH.Bridge.adjacentWordFromFramedTable_correct]
  simp only [selectedSwapWordPositions, List.map_map]
  rfl

/-- Every physically printed typed pair is adjacent. -/
theorem selectedSwapWordPositions_valid
    (n : ℕ) (chosen : Fin (n + 1)) :
    AdjacentSwapSequenceValid
      (selectedSwapWordPositions n chosen) := by
  intro pair hpair
  obtain ⟨index, _, rfl⟩ := List.mem_map.mp hpair
  rfl

/-- The complete printed adjacent word is the intended
transposition. -/
theorem selectedSwapWordPositions_product
    (n : ℕ) (chosen : Fin (n + 1)) :
    ((selectedSwapWordPositions n chosen).map fun pair =>
      Equiv.swap pair.1 pair.2).prod =
        Equiv.swap ⟨0, Nat.zero_lt_succ n⟩ chosen := by
  simp only [selectedSwapWordPositions, List.map_map]
  change (((adjacentWordOfTable n
    (Equiv.swap ⟨0, Nat.zero_lt_succ n⟩ chosen)).map
      fun index => Equiv.swap index.castSucc index.succ).prod) =
        Equiv.swap ⟨0, Nat.zero_lt_succ n⟩ chosen
  exact (adjacentWordOfTable_correct n
    (Equiv.swap ⟨0, Nat.zero_lt_succ n⟩ chosen)).1

/-- The original-order tuple recovered from the printer's typed word
is the simple first/selected transposition. -/
theorem selectedSwapWordPositions_inverse_eq_swap
    {d n : ℕ} (chosen : Fin (n + 1))
    (tuple : Fin (n + 1) → Fin d) :
    inverseTypedSwapSequence
      (selectedSwapWordPositions n chosen) tuple =
        swapTuple ⟨0, Nat.zero_lt_succ n⟩ chosen tuple := by
  rw [inverseTypedSwapSequence_eq_reverseProduct]
  rw [typedSwapProduct_reverse,
    selectedSwapWordPositions_product]
  simp [swapTuple]

/-- Typed interpretation of the physical word for any positive
arity. -/
def selectedSwapWordPositionsPositive
    {arity : ℕ} (hpositive : 0 < arity)
    (chosen : Fin arity) :
    List (Fin arity × Fin arity) := by
  cases arity with
  | zero => exact False.elim (Nat.not_lt_zero _ hpositive)
  | succ size => exact selectedSwapWordPositions size chosen

/-- At positive arity, the selected swap word program prints the adjacent word moving the chosen
    coordinate. -/
theorem selectedSwapWordProgram_run_positive
    {arity : ℕ} (hpositive : 0 < arity)
    (markers : List Unit) (hlen : markers.length = arity)
    (chosen : Fin arity) :
    selectedSwapWordProgram.run (markers, chosen.val) =
      (selectedSwapWordPositionsPositive hpositive chosen).map
        fun pair => pair.1.val := by
  cases arity with
  | zero => exact False.elim (Nat.not_lt_zero _ hpositive)
  | succ size =>
      exact selectedSwapWordProgram_run_valid
        size markers hlen chosen

/-- The selected swap word is a valid adjacent swap sequence. -/
theorem selectedSwapWordPositionsPositive_valid
    {arity : ℕ} (hpositive : 0 < arity)
    (chosen : Fin arity) :
    AdjacentSwapSequenceValid
      (selectedSwapWordPositionsPositive hpositive chosen) := by
  cases arity with
  | zero => exact False.elim (Nat.not_lt_zero _ hpositive)
  | succ size =>
      exact selectedSwapWordPositions_valid size chosen

/-- The inverse of the selected swap word positions is the swap. -/
theorem selectedSwapWordPositionsPositive_inverse_eq_swap
    {d arity : ℕ} (hpositive : 0 < arity)
    (chosen : Fin arity)
    (tuple : Fin arity → Fin d) :
    inverseTypedSwapSequence
      (selectedSwapWordPositionsPositive hpositive chosen) tuple =
      swapTuple ⟨0, hpositive⟩ chosen tuple := by
  cases arity with
  | zero => exact False.elim (Nat.not_lt_zero _ hpositive)
  | succ size =>
      exact selectedSwapWordPositions_inverse_eq_swap chosen tuple

end SymPlGH.Problem.CaiChen
