module

public import SymPlGH.Complexity.Structured.RationalMatrixSwapRowsProgram
public import SymPlGH.Complexity.Structured.RawRational
public import SymPlGH.Complexity.Structured.IntegerArithmetic
public import SymPlGH.Complexity.Structured.FramedListFirstIndex
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.Constant

/-!
# Source-paid first nonzero rational entry

The canonical numerator is exposed from the input rational word;
its signed magnitude is zero exactly when the rational is zero.
The framed-list scanner returns the first nonzero position, or the
physical row length when none exists.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

/-- A standard TM2 tests a canonical rational for nonzero value. -/
noncomputable def rationalNonzeroProgram :
    Program ℚ Bool ratBitEncoding boolBitEncoding := by
  let numerator :=
    (projectFirst intBitEncoding natBitEncoding).comp
      rationalPartsProgram
  let magnitude :=
    (projectSecond boolBitEncoding natBitEncoding).comp
      (integerSignedMagnitudeProgram.comp numerator)
  let zero := constant ratBitEncoding natBitEncoding 0
  let isZero := equal.comp (magnitude.fanout zero)
  let negate := ofFiniteDomain boolBitEncoding
    boolBitEncoding Bool.not
  exact negate.comp isZero

/-- The program decides whether a rational is nonzero. -/
@[simp] theorem rationalNonzeroProgram_run (value : ℚ) :
    rationalNonzeroProgram.run value = decide (value ≠ 0) := by
  simp [rationalNonzeroProgram,
    integerSignedMagnitude_magnitude]

/-- The sentinel for an all-zero row is its actual framed length. -/
noncomputable def rationalFirstNonzeroProgram :
    Program (List ℚ) ℕ
      (listBitEncoding ratBitEncoding) natBitEncoding := by
  let indicators := mapFramedList rationalNonzeroProgram
  let target := constant (listBitEncoding ratBitEncoding)
    boolBitEncoding true
  exact (firstIndexFramedList boolBitEncoding).comp
    (target.fanout indicators)

/-- The program returns the index of the first nonzero entry of a row, or its length if there is
    none. -/
@[simp] theorem rationalFirstNonzeroProgram_run
    (row : List ℚ) :
    rationalFirstNonzeroProgram.run row =
      (row.map fun value => decide (value ≠ 0)).idxOf true := by
  simp [rationalFirstNonzeroProgram]
  congr 1
  apply List.map_congr_left
  intro value hvalue
  simp [rationalNonzeroProgram_run]

/-- The first-nonzero search returns the row length exactly when every entry is zero. -/
theorem rationalFirstNonzeroProgram_eq_length_iff
    (row : List ℚ) :
    rationalFirstNonzeroProgram.run row = row.length ↔
      ∀ value ∈ row, value = 0 := by
  rw [rationalFirstNonzeroProgram_run]
  have hlength :
      (row.map fun value => decide (value ≠ 0)).length =
        row.length := by simp
  rw [← hlength, List.idxOf_eq_length_iff]
  simp [List.mem_map]

/-- A returned physical position below the row length contains a
nonzero rational entry. -/
theorem rationalFirstNonzeroProgram_get_nonzero
    (row : List ℚ)
    (hfound : rationalFirstNonzeroProgram.run row < row.length) :
    row[rationalFirstNonzeroProgram.run row]?.getD 0 ≠ 0 := by
  rw [rationalFirstNonzeroProgram_run] at hfound ⊢
  let i := (row.map fun value => decide (value ≠ 0)).idxOf true
  have hi : i < row.length := hfound
  have himap : i < (row.map fun value => decide (value ≠ 0)).length := by
    simpa [i] using hi
  have htrue :
      (row.map fun value => decide (value ≠ 0))[i]'himap = true :=
    List.idxOf_get himap
  have hdecide : decide (row[i]'hi ≠ 0) = true := by
    simpa only [List.getElem_map] using htrue
  have hne : row[i]'hi ≠ 0 := of_decide_eq_true hdecide
  change row[i]?.getD 0 ≠ 0
  rw [List.getElem?_eq_getElem hi]
  exact hne

end SymPlGH.Complexity.Structured
