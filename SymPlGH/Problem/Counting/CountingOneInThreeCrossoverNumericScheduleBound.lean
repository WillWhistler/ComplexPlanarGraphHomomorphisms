module

public import SymPlGH.Problem.Counting.CountingOneInThreeCrossoverNumericScheduleProgram

/-!
# Uniform numeric support for a physical crossover schedule

Every join merely exchanges old rotation successors; the fixed cell
contributes successors below the old rotation length plus 72. Thus
malformed site indices cannot manufacture large table values. These
facts are used to derive an input-paid cap for the standard-TM2 fold.
-/

@[expose] public section

namespace SymPlGH.Problem.Potts.CrossoverNumericScheduleBound

open SymPlGH
open SymPlGH.Problem.Potts
open SymPlGH.Source
open SymPlGH.Complexity.TM2ThreadedListFold
open CrossoverNumericScheduleProgram

abbrev N_countingOneInThreeCrossoverNumericScheduleBound := natBitEncoding
abbrev Row_countingOneInThreeCrossoverNumericScheduleBound := listBitEncoding N_countingOneInThreeCrossoverNumericScheduleBound
abbrev Rows_countingOneInThreeCrossoverNumericScheduleBound := prodBitEncoding Row_countingOneInThreeCrossoverNumericScheduleBound Row_countingOneInThreeCrossoverNumericScheduleBound

/-- Both tables have length at most `limit`, and every entry of both tables is at most `limit`. -/
def TableBound (tables : List ℕ × List ℕ) (limit : ℕ) : Prop :=
  tables.1.length ≤ limit ∧ tables.2.length ≤ limit ∧
    (∀ value ∈ tables.1, value ≤ limit) ∧
    (∀ value ∈ tables.2, value ≤ limit)

private theorem getD_le_of_bound
    (row : List ℕ) (limit index : ℕ)
    (hrow : ∀ value ∈ row, value ≤ limit) :
    row[index]?.getD 0 ≤ limit := by
  cases hget : row[index]? with
  | none => simp
  | some value =>
      have hmem : value ∈ row := List.mem_of_getElem? hget
      simpa [hget] using hrow value hmem

/-- Exchanging two numeric rotation successors preserves both row
lengths and every existing numeric upper bound, including out-of-range
corner indices. -/
theorem joinVertexNumericTables_bound
    (tables : List ℕ × List ℕ) (limit first second : ℕ)
    (hbound : TableBound tables limit) :
    TableBound (joinVertexNumericTables first second tables) limit := by
  rcases hbound with ⟨hrotationLength, hpairingLength,
    hrotation, hpairing⟩
  let firstSuccessor := tables.1[first]?.getD 0
  let secondSuccessor := tables.1[second]?.getD 0
  have hfirst : firstSuccessor ≤ limit :=
    getD_le_of_bound tables.1 limit first hrotation
  have hsecond : secondSuccessor ≤ limit :=
    getD_le_of_bound tables.1 limit second hrotation
  refine ⟨?_, hpairingLength, ?_, hpairing⟩
  · simp [joinVertexNumericTables]
    exact hrotationLength
  · intro value hvalue
    change value ∈
      (tables.1.set first secondSuccessor).set second
        firstSuccessor at hvalue
    rcases List.mem_or_eq_of_mem_set hvalue with hfirstSet | rfl
    · rcases List.mem_or_eq_of_mem_set hfirstSet with hold | rfl
      · exact hrotation value hold
      · exact hsecond
    · exact hfirst

/-- The complete binary framing of two bounded rows is quadratic in
the common numeric bound. -/
theorem TableBound.size_le
    (tables : List ℕ × List ℕ) (limit : ℕ)
    (hbound : TableBound tables limit) :
    Rows_countingOneInThreeCrossoverNumericScheduleBound.size tables ≤ 8 * (limit + 1) ^ 2 := by
  rcases hbound with ⟨hrotLen, hpairLen, hrot, hpair⟩
  have hbits (value : ℕ) (hvalue : value ≤ limit) :
      N_countingOneInThreeCrossoverNumericScheduleBound.size value ≤ limit := by
    rw [natBitEncoding_size_eq_natSize]
    exact (Nat.size_le_size hvalue).trans
      (Nat.size_le.mpr Nat.lt_two_pow_self)
  have hrotSize := listBitEncoding_size_le N_countingOneInThreeCrossoverNumericScheduleBound tables.1 limit
    (fun value hmem => hbits value (hrot value hmem))
  have hpairSize := listBitEncoding_size_le N_countingOneInThreeCrossoverNumericScheduleBound tables.2 limit
    (fun value hmem => hbits value (hpair value hmem))
  simp only [Rows_countingOneInThreeCrossoverNumericScheduleBound, prodBitEncoding_size]
  nlinarith

/-- A raw finite combinatorial map supplies its own common numeric
bound: every successor is a dart of its table. -/
theorem rawPottsTables_bound (code : MapCode) :
    TableBound (rawPottsTables code) code.dartCount := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [rawPottsTables]
  · simp [rawPottsTables]
  · intro value hvalue
    obtain ⟨dart, rfl⟩ := List.mem_ofFn.mp hvalue
    exact (code.rotation dart).isLt.le
  · intro value hvalue
    obtain ⟨dart, rfl⟩ := List.mem_ofFn.mp hvalue
    exact (code.pairing dart).isLt.le

end SymPlGH.Problem.Potts.CrossoverNumericScheduleBound
