module

public import SymPlGH.Complexity.Structured.FramedListOptionalLookup
public import SymPlGH.Complexity.Structured.Option
public import SymPlGH.Complexity.Structured.Finite

/-!
# Source-paid query of an encoded Mal'tsev witness table

The table is represented by parallel physical key and tuple rows. This
machine returns a candidate tuple together with a validity bit. The bit
checks that the key exists, a value row is present, and the row has the
declared tuple length. The empty row is a harmless default on malformed
inputs; consumers must inspect the validity bit.

This is one table lookup of the membership machine, not the
complete left-to-right membership scan.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

abbrev MalTsevWitnessQueryProgram.D (d : ℕ) := finBitEncoding d
open MalTsevWitnessQueryProgram
abbrev MalTsevWitnessQueryProgram.Row (d : ℕ) := listBitEncoding (D d)
abbrev MalTsevWitnessQueryProgram.Key (d : ℕ) := prodBitEncoding natBitEncoding (D d)
abbrev MalTsevWitnessQueryProgram.Keys (d : ℕ) := listBitEncoding (Key d)
abbrev MalTsevWitnessQueryProgram.Rows (d : ℕ) := listBitEncoding (Row d)
abbrev MalTsevWitnessQueryProgram.Table (d : ℕ) := prodBitEncoding (Keys d) (Rows d)
abbrev MalTsevWitnessQueryProgram.Lookup (d : ℕ) := prodBitEncoding (Key d) (Table d)
abbrev MalTsevWitnessQueryProgram.Input (d : ℕ) := prodBitEncoding natBitEncoding (Lookup d)

/-- A checked first-occurrence witness lookup. The first component is
true exactly when the requested key and a full-length value row exist. -/
noncomputable def malTsevWitnessQueryProgram (d : ℕ) :
    Program
      (ℕ × ((ℕ × Fin d) ×
        (List (ℕ × Fin d) × List (List (Fin d)))))
      (Bool × List (Fin d)) (Input d)
      (prodBitEncoding boolBitEncoding (Row d)) := by
  let expected : Program _ ℕ (Input d) natBitEncoding :=
    projectFirst natBitEncoding (Lookup d)
  let lookup : Program _ ((ℕ × Fin d) ×
      (List (ℕ × Fin d) × List (List (Fin d))))
      (Input d) (Lookup d) :=
    projectSecond natBitEncoding (Lookup d)
  let key : Program _ (ℕ × Fin d) (Input d) (Key d) :=
    (projectFirst (Key d) (Table d)).comp lookup
  let table : Program _ (List (ℕ × Fin d) ×
      List (List (Fin d))) (Input d) (Table d) :=
    (projectSecond (Key d) (Table d)).comp lookup
  let keys : Program _ (List (ℕ × Fin d)) (Input d) (Keys d) :=
    (projectFirst (Keys d) (Rows d)).comp table
  let rows : Program _ (List (List (Fin d))) (Input d) (Rows d) :=
    (projectSecond (Keys d) (Rows d)).comp table
  let index : Program _ ℕ (Input d) natBitEncoding :=
    (firstIndexFramedList (Key d)).comp (key.fanout keys)
  let keyLength : Program _ ℕ (Input d) natBitEncoding :=
    (lengthFramedList (Key d)).comp keys
  let rowsLength : Program _ ℕ (Input d) natBitEncoding :=
    (lengthFramedList (Row d)).comp rows
  let hasKey : Program _ Bool (Input d) boolBitEncoding :=
    lessThan.comp (index.fanout keyLength)
  let hasRow : Program _ Bool (Input d) boolBitEncoding :=
    lessThan.comp (index.fanout rowsLength)
  let candidate : Program _ (List (Fin d)) (Input d) (Row d) :=
    (optionGetD (Row d) []).comp
      ((firstOptionalValueForExistingKey (Key d) (Row d)).comp
        lookup)
  let rowLength : Program _ ℕ (Input d) natBitEncoding :=
    (lengthFramedList (D d)).comp candidate
  let fullLength : Program _ Bool (Input d) boolBitEncoding :=
    equal.comp (rowLength.fanout expected)
  let all : Program (Bool × (Bool × Bool)) Bool
      (prodBitEncoding boolBitEncoding
        (prodBitEncoding boolBitEncoding boolBitEncoding))
      boolBitEncoding :=
    ofFiniteDomain _ boolBitEncoding
      (fun bits => bits.1 && bits.2.1 && bits.2.2)
  let valid : Program _ Bool (Input d) boolBitEncoding :=
    all.comp (hasKey.fanout (hasRow.fanout fullLength))
  exact valid.fanout candidate

/-- The query returns the row stored at the key, if present, with a bit checking that the key
    occurs and the row has the declared length. -/
@[simp] theorem malTsevWitnessQueryProgram_run
    (d n i : ℕ) (value : Fin d)
    (keys : List (ℕ × Fin d))
    (rows : List (List (Fin d))) :
    (malTsevWitnessQueryProgram d).run
      (n, ((i, value), (keys, rows))) =
        (decide (keys.idxOf (i, value) < keys.length ∧
          keys.idxOf (i, value) < rows.length ∧
          ((if keys.idxOf (i, value) < keys.length then
              rows[keys.idxOf (i, value)]?.getD []
            else []).length = n)),
          if keys.idxOf (i, value) < keys.length then
            rows[keys.idxOf (i, value)]?.getD []
          else []) := by
  by_cases h : keys.idxOf (i, value) < keys.length
  · simp [malTsevWitnessQueryProgram,
      firstOptionalValueForExistingKey_run, h, Bool.and_assoc]
  · simp [malTsevWitnessQueryProgram,
      firstOptionalValueForExistingKey_run, h]

/-- The validity bit certifies a present key and a full-length
physically stored witness row, even for malformed parallel tables. -/
theorem malTsevWitnessQueryProgram_valid_iff
    (d n i : ℕ) (value : Fin d)
    (keys : List (ℕ × Fin d))
    (rows : List (List (Fin d))) :
    ((malTsevWitnessQueryProgram d).run
      (n, ((i, value), (keys, rows)))).1 = true ↔
        (i, value) ∈ keys ∧
          ∃ row, rows[keys.idxOf (i, value)]? = some row ∧
            row.length = n := by
  rw [malTsevWitnessQueryProgram_run]
  by_cases hkey : (i, value) ∈ keys
  · have hindex := List.idxOf_lt_length_iff.mpr hkey
    cases hrow : rows[keys.idxOf (i, value)]? with
    | none =>
        have hmissing : rows.length ≤ keys.idxOf (i, value) :=
          List.getElem?_eq_none_iff.mp hrow
        simp [hkey, hindex, hmissing]
    | some row =>
        have hlen : keys.idxOf (i, value) < rows.length :=
          (List.getElem?_eq_some_iff).mp hrow |>.1
        simp [hkey, hindex, hlen]
  · have hindex := List.idxOf_eq_length_iff.mpr hkey
    simp [hkey]

/-- A successful lookup returns the exact stored witness, not merely a
length-compatible default row. -/
theorem malTsevWitnessQueryProgram_value_of_valid
    (d n i : ℕ) (value : Fin d)
    (keys : List (ℕ × Fin d))
    (rows : List (List (Fin d)))
    (hvalid : ((malTsevWitnessQueryProgram d).run
      (n, ((i, value), (keys, rows)))).1 = true) :
    ∃ row,
      rows[keys.idxOf (i, value)]? = some row ∧
      row.length = n ∧
      ((malTsevWitnessQueryProgram d).run
        (n, ((i, value), (keys, rows)))).2 = row := by
  obtain ⟨hkey, row, hrow, hlength⟩ :=
    (malTsevWitnessQueryProgram_valid_iff
      d n i value keys rows).mp hvalid
  refine ⟨row, hrow, hlength, ?_⟩
  simp [malTsevWitnessQueryProgram_run,
    List.idxOf_lt_length_iff.mpr hkey, hrow]

end SymPlGH.Complexity.Structured
