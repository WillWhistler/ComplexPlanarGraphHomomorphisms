module

public import SymPlGH.Complexity.Structured.MalTsevPrefixPinFoldClient
public import Mathlib.Tactic

/-!
# A standard-TM2 fold over physically printed prefix pins

The compressed client keeps at most n*d rows of arity n after
every nonempty prefix, even on malformed index streams. This
gives a uniform input-paid polynomial state bound, which is the
required hypothesis of the threaded framed-list host.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH.Complexity.TM2ThreadedListFold

abbrev MalTsevPrefixPinFoldProgram.F (d : ℕ) := finBitEncoding d
open MalTsevPrefixPinFoldProgram
abbrev MalTsevPrefixPinFoldProgram.Row (d : ℕ) := listBitEncoding (F d)
abbrev MalTsevPrefixPinFoldProgram.Rows (d : ℕ) := listBitEncoding (Row d)
abbrev MalTsevPrefixPinFoldProgram.Markers := listBitEncoding unitBitEncoding
abbrev MalTsevPrefixPinFoldProgram.State (d : ℕ) :=
  prodBitEncoding Markers (Rows d)
abbrev MalTsevPrefixPinFoldProgram.Entry (d : ℕ) :=
  prodBitEncoding natBitEncoding (F d)

/-- A uniform cubic bit envelope for any list of at most `n*d`
complete rows of length `n`, paid by the marker encoding. -/
theorem malTsevCompressedRows_state_size_le
    (d : ℕ)
    (markers : List Unit)
    (rows : List (List (Fin d)))
    (budget : ℕ)
    (hmarkers : Markers.size markers ≤ budget)
    (hcount : rows.length ≤ markers.length * d)
    (hlength : ∀ row ∈ rows,
      row.length = markers.length) :
    (State d).size (markers, rows) ≤
      (32 * (d + 1) *
        (finBitEncodingUniformBound d + 2)) *
          (budget + 1) ^ 3 := by
  let B := finBitEncodingUniformBound d
  let n := markers.length
  have hn : n ≤ budget := by
    exact (length_le_listBitEncodingSize
      unitBitEncoding markers).trans hmarkers
  have hrowSize : ∀ row ∈ rows,
      (Row d).size row ≤
        2 * (n * (B + 1) + 1) := by
    intro row hrow
    have h := finListBitEncoding_size_le_uniformBound
      d row
    rw [hlength row hrow] at h
    exact h
  have hrowsSize := listBitEncoding_size_le
    (Row d) rows
      (2 * (n * (B + 1) + 1)) hrowSize
  have hstate :
      (State d).size (markers, rows) =
        2 * Markers.size markers + 1 +
          (Rows d).size rows := by
    simp [State, prodBitEncoding_size]
  rw [hstate]
  have hboundCount :
      rows.length ≤ budget * d := by
    nlinarith
  have hboundRows :
      (Rows d).size rows ≤
        2 * (budget * d *
          (2 * (budget * (B + 1) + 1) + 1)
          + 1) := by
    calc
      _ ≤ 2 * (rows.length *
          (2 * (n * (B + 1) + 1) + 1) + 1) :=
        hrowsSize
      _ ≤ 2 * (budget * d *
          (2 * (budget * (B + 1) + 1) + 1)
          + 1) := by
        gcongr
  have hpoly :
      2 * budget + 1 +
          2 * (budget * d *
            (2 * (budget * (B + 1) + 1) + 1)
            + 1) ≤
        (32 * (d + 1) * (B + 2)) *
          (budget + 1) ^ 3 := by
    have hidentity :
        (32 * (d + 1) * (B + 2)) *
            (budget + 1) ^ 3 =
          (2 * budget + 1 +
            2 * (budget * d *
              (2 * (budget * (B + 1) + 1) + 1)
              + 1)) +
          (budget ^ 3 *
              (32 * B * d + 32 * B + 64 * d + 64) +
            budget ^ 2 *
              (92 * B * d + 96 * B + 188 * d + 192) +
            budget *
              (96 * B * d + 96 * B + 186 * d + 190) +
            (32 * B * d + 32 * B + 64 * d + 61)) := by
      ring
    rw [hidentity]
    omega
  calc
    2 * Markers.size markers + 1 +
        (Rows d).size rows ≤
      2 * budget + 1 +
        2 * (budget * d *
          (2 * (budget * (B + 1) + 1) + 1) +
          1) := by omega
    _ ≤ _ := hpoly

/-- The threaded host's all-input, every-prefix state envelope.
The constant depends only on the fixed finite domain. -/
theorem malTsevPrefixPinFoldClient_prefixBound
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :
    IntermediateStateSizeBound
      (State d) (Entry d)
      (malTsevPrefixPinFoldClient d default
        operation).run
      (SymPlGH.Complexity.monomialMajorant
        (32 * (d + 1) *
          (finBitEncodingUniformBound d + 2)) 3) := by
  intro initial entries consumed remaining _
  let final := stateAfter
    (malTsevPrefixPinFoldClient d default
      operation).run initial consumed
  let budget :=
    (inputEncoding (State d) (Entry d)).size
      (initial, entries)
  have hinitial : (State d).size initial ≤ budget := by
    simp only [budget, prodBitEncoding_size]
    omega
  have hmarkers : Markers.size initial.1 ≤ budget := by
    have hstate : (State d).size initial =
        2 * Markers.size initial.1 + 1 +
          (Rows d).size initial.2 := by
      simp [State, prodBitEncoding_size]
    omega
  have hbound : 0 <
      32 * (d + 1) *
        (finBitEncodingUniformBound d + 2) := by
    positivity
  by_cases hconsumed : consumed = []
  · subst consumed
    change (State d).size initial ≤
      (SymPlGH.Complexity.monomialMajorant
        (32 * (d + 1) *
          (finBitEncodingUniformBound d + 2)) 3).eval
            budget
    rw [SymPlGH.Complexity.monomialMajorant_eval]
    have hcube : budget ≤ (budget + 1) ^ 3 := by
      nlinarith [sq_nonneg (budget : ℤ)]
    calc
      _ ≤ budget := hinitial
      _ ≤ (budget + 1) ^ 3 := hcube
      _ ≤ 32 * (d + 1) *
          (finBitEncodingUniformBound d + 2) *
            (budget + 1) ^ 3 := by
        have hC : 1 ≤ 32 * (d + 1) *
            (finBitEncodingUniformBound d + 2) :=
          hbound
        conv_lhs => rw [← one_mul ((budget + 1) ^ 3)]
        exact Nat.mul_le_mul_right _ hC
  · have hmarkerEq : final.1 = initial.1 :=
      malTsevPrefixPin_stateAfter_markers d default
        operation initial consumed
    have hcount : final.2.length ≤
        initial.1.length * d :=
      malTsevPrefixPin_stateAfter_rowCount d default
        operation initial consumed hconsumed
    have hlength : ∀ row ∈ final.2,
        row.length = initial.1.length := by
      intro row hrow
      exact malTsevPrefixPin_stateAfter_rowLength
        d default operation initial consumed
          hconsumed row hrow
    have hsize :=
      malTsevCompressedRows_state_size_le d initial.1
        final.2 budget hmarkers hcount hlength
    rw [← hmarkerEq] at hsize
    simpa only
      [SymPlGH.Complexity.monomialMajorant_eval]
        using hsize

/-- Polynomial-time fold over a physically supplied list of pin
entries. The semantic prefix theorem restricts that list to
canonical consecutive coordinate indices. -/
noncomputable def malTsevPrefixPinFoldProgram
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :
    Program
      ((List Unit × List (List (Fin d))) ×
        List (ℕ × Fin d))
      (List Unit × List (List (Fin d)))
      (inputEncoding (State d) (Entry d))
      (State d) :=
  threadedListFold (State d) (Entry d)
    (malTsevPrefixPinFoldClient d default operation)
    (32 * (d + 1) *
      (finBitEncodingUniformBound d + 2)) 3
    (malTsevPrefixPinFoldClient_prefixBound
      d default operation)

/-- The fold program computes the state after applying all the prefix pins in order. -/
@[simp] theorem malTsevPrefixPinFoldProgram_run
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (initial : List Unit × List (List (Fin d)))
    (entries : List (ℕ × Fin d)) :
    (malTsevPrefixPinFoldProgram d default
      operation).run (initial, entries) =
      stateAfter
        (malTsevPrefixPinFoldClient d default
          operation).run initial entries := by
  rfl

end SymPlGH.Complexity.Structured
