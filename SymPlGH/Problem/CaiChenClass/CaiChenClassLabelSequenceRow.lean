module

public import SymPlGH.Problem.CaiChenClass.CaiChenClassLabelSwapOracle
public import SymPlGH.Complexity.Structured.ThreadedListFold
public import SymPlGH.Complexity.Structured.FramedList
public import SymPlGH.Encoding.FinListUniformSize

/-!
# Costed row transport through a list of numeric swaps

Every physical swap preserves row length, including on out-of-range
numeric positions. The standard TM2 threaded fold therefore has a
uniform all-input linear state bound. Reversing the supplied swap row
before folding gives the inverse coordinate transport used by a
composite class-label oracle.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

abbrev Row_caiChenClassLabelSequenceRow (d : ℕ) :=
  listBitEncoding (finBitEncoding d)
abbrev Pair_caiChenClassLabelSequenceRow :=
  prodBitEncoding natBitEncoding natBitEncoding
abbrev CaiChenClassLabelSequenceRow.Pairs := listBitEncoding Pair_caiChenClassLabelSequenceRow
open CaiChenClassLabelSequenceRow
abbrev Input_caiChenClassLabelSequenceRow (d : ℕ) :=
  inputEncoding (Row_caiChenClassLabelSequenceRow d) Pair_caiChenClassLabelSequenceRow

/-- The total numeric swap preserves the exact physical row length. -/
@[simp] theorem numericSwapList_length
    {α : Type} (default : α)
    (row : List α) (left right : ℕ) :
    (SymPlGH.Problem.numericSwapList default row
      left right).length = row.length := by
  simp [SymPlGH.Problem.numericSwapList]

/-- The row produced by a physical sequence of numeric swaps. -/
def numericSwapSequenceRow
    {α : Type} (default : α)
    (row : List α) (positions : List (ℕ × ℕ)) :
    List α :=
  positions.foldl
    (fun current pair =>
      SymPlGH.Problem.numericSwapList default current
        pair.1 pair.2) row

/-- Swapping along a concatenation of position lists swaps along the first list and then along the
    second. -/
@[simp] theorem numericSwapSequenceRow_append
    {α : Type} (default : α)
    (row : List α)
    (first second : List (ℕ × ℕ)) :
    numericSwapSequenceRow default row (first ++ second) =
      numericSwapSequenceRow default
        (numericSwapSequenceRow default row first) second := by
  simp [numericSwapSequenceRow, List.foldl_append]

/-- Swapping keeps the row length. -/
@[simp] theorem numericSwapSequenceRow_length
    {α : Type} (default : α)
    (row : List α) (positions : List (ℕ × ℕ)) :
    (numericSwapSequenceRow default row positions).length =
      row.length := by
  induction positions generalizing row with
  | nil => rfl
  | cons pair rest ih =>
      simpa only [numericSwapSequenceRow, List.foldl_cons,
        numericSwapList_length] using
        (ih (SymPlGH.Problem.numericSwapList default row
          pair.1 pair.2))

/-- Every prefix state of the physical swap client has the original
row length. -/
theorem numericSwapSequence_stateAfter_length
    (d : ℕ) (default : Fin d)
    (row : List (Fin d)) (positions : List (ℕ × ℕ)) :
    (stateAfter
      (SymPlGH.Problem.numericSwapFramedListProgram
        (finBitEncoding d) default).run row positions).length =
      row.length := by
  induction positions generalizing row with
  | nil => rfl
  | cons pair rest ih =>
      change (stateAfter
        (SymPlGH.Problem.numericSwapFramedListProgram
          (finBitEncoding d) default).run
        (SymPlGH.Problem.numericSwapList default row
          pair.1 pair.2) rest).length = row.length
      rw [ih]
      exact numericSwapList_length default row pair.1 pair.2

/-- The fixed-domain row size stays linear in the initial physical
input throughout the swap fold. -/
theorem numericSwapSequenceRow_prefixBound
    (d : ℕ) (default : Fin d) :
    IntermediateStateSizeBound
      (Row_caiChenClassLabelSequenceRow d) Pair_caiChenClassLabelSequenceRow
      (SymPlGH.Problem.numericSwapFramedListProgram
        (finBitEncoding d) default).run
      (monomialMajorant
        (4 * (finBitEncodingUniformBound d + 2)) 1) := by
  intro initial entries consumed remaining hsplit
  let final := stateAfter
    (SymPlGH.Problem.numericSwapFramedListProgram
      (finBitEncoding d) default).run initial consumed
  let bits := (Input_caiChenClassLabelSequenceRow d).size (initial, entries)
  have hlength := numericSwapSequence_stateAfter_length
    d default initial consumed
  have hsource : initial.length ≤ bits := by
    have hrow := length_le_listBitEncodingSize
      (finBitEncoding d) initial
    have hsize : (Row_caiChenClassLabelSequenceRow d).size initial ≤ bits := by
      simp only [bits, prodBitEncoding_size]
      omega
    exact hrow.trans hsize
  have hfinal := finListBitEncoding_size_le_uniformBound
    d final
  have hmul := Nat.mul_le_mul_right
    (finBitEncodingUniformBound d + 1) hsource
  change (Row_caiChenClassLabelSequenceRow d).size final ≤
    (monomialMajorant
      (4 * (finBitEncodingUniformBound d + 2)) 1).eval bits
  rw [hlength] at hfinal
  simp only [monomialMajorant_eval, pow_one]
  nlinarith

/-- Standard-TM2 fold over physically supplied numeric swap pairs. -/
noncomputable def numericSwapSequenceRowProgram
    (d : ℕ) (default : Fin d) :
    Program
      (List (Fin d) × List (ℕ × ℕ))
      (List (Fin d))
      (Input_caiChenClassLabelSequenceRow d) (Row_caiChenClassLabelSequenceRow d) :=
  threadedListFold (Row_caiChenClassLabelSequenceRow d) Pair_caiChenClassLabelSequenceRow
    (SymPlGH.Problem.numericSwapFramedListProgram
      (finBitEncoding d) default)
    (4 * (finBitEncodingUniformBound d + 2)) 1
    (numericSwapSequenceRow_prefixBound d default)

/-- `numericSwapSequenceRowProgram` computes `numericSwapSequenceRow`. -/
@[simp] theorem numericSwapSequenceRowProgram_run
    (d : ℕ) (default : Fin d)
    (row : List (Fin d)) (positions : List (ℕ × ℕ)) :
    (numericSwapSequenceRowProgram d default).run
        (row, positions) =
      numericSwapSequenceRow default row positions := by
  rfl

/-- Reverse the physical swap row before the costed fold. Each swap
is an involution, so this is the inverse of a forward sequence on
valid typed positions. -/
noncomputable def numericInverseSwapSequenceRowProgram
    (d : ℕ) (default : Fin d) :
    Program
      (List (Fin d) × List (ℕ × ℕ))
      (List (Fin d))
      (Input_caiChenClassLabelSequenceRow d) (Row_caiChenClassLabelSequenceRow d) := by
  let row : Program _ _ (Input_caiChenClassLabelSequenceRow d) (Row_caiChenClassLabelSequenceRow d) :=
    projectFirst (Row_caiChenClassLabelSequenceRow d) Pairs
  let positions : Program _ _ (Input_caiChenClassLabelSequenceRow d) Pairs :=
    projectSecond (Row_caiChenClassLabelSequenceRow d) Pairs
  exact (numericSwapSequenceRowProgram d default).comp
    (row.fanout
      ((reverseFramedList Pair_caiChenClassLabelSequenceRow).comp positions))

/-- The inverse swap sequence row program swaps the row along the reversed list of swap positions. -/
@[simp] theorem numericInverseSwapSequenceRowProgram_run
    (d : ℕ) (default : Fin d)
    (row : List (Fin d)) (positions : List (ℕ × ℕ)) :
    (numericInverseSwapSequenceRowProgram d default).run
        (row, positions) =
      numericSwapSequenceRow default row positions.reverse := by
  rfl

end SymPlGH.Problem.CaiChen
