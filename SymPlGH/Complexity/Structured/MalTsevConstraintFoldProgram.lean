module

public import SymPlGH.Complexity.Structured.MalTsevConstraintFoldClient
public import SymPlGH.Complexity.Structured.MalTsevPrefixPinFoldProgram
public import SymPlGH.Encoding.FinListUniformSize
public import Mathlib.Tactic

/-!
# Standard-TM2 fold over fixed-arity constraint insertions

Immediate compression leaves at most `n*d` full rows after every
nonempty prefix. The marker list is unchanged. This supplies the
threaded-list host's all-input cubic state-size envelope, independent
of the number of constraints already consumed. It applies to
malformed entries too; semantic correctness has separate hypotheses.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH.Complexity.TM2ThreadedListFold

abbrev MalTsevConstraintFoldProgram.F (d : ℕ) := finBitEncoding d
open MalTsevConstraintFoldProgram
abbrev MalTsevConstraintFoldProgram.Row (d : ℕ) := listBitEncoding (F d)
abbrev MalTsevConstraintFoldProgram.Rows (d : ℕ) := listBitEncoding (Row d)
abbrev MalTsevConstraintFoldProgram.Markers := listBitEncoding unitBitEncoding
abbrev MalTsevConstraintFoldProgram.Indices := listBitEncoding natBitEncoding
abbrev MalTsevConstraintFoldProgram.State (d : ℕ) :=
  prodBitEncoding Markers (Rows d)
abbrev MalTsevConstraintFoldProgram.Constraint (d : ℕ) :=
  prodBitEncoding Indices (Rows d)

/-- A source-paid, all-input intermediate-state bound for the
fixed-arity constraint fold. The constant depends on the fixed
finite domain, but not on variable or constraint counts. -/
theorem malTsevConstraintFoldClient_prefixBound
    (d constraintArity : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :
    IntermediateStateSizeBound
      (State d) (Constraint d)
      (malTsevConstraintFoldClient d constraintArity
        default operation).run
      (SymPlGH.Complexity.monomialMajorant
        (32 * (d + 1) *
          (finBitEncodingUniformBound d + 2)) 3) := by
  intro initial entries consumed remaining _
  let final := stateAfter
    (malTsevConstraintFoldClient d constraintArity
      default operation).run initial consumed
  let budget :=
    (inputEncoding (State d) (Constraint d)).size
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
      malTsevConstraintFold_stateAfter_markers
        d constraintArity default operation
          initial consumed
    have hcount : final.2.length ≤
        initial.1.length * d :=
      malTsevConstraintFold_stateAfter_rowCount
        d constraintArity default operation
          initial consumed hconsumed
    have hlength : ∀ row ∈ final.2,
        row.length = initial.1.length := by
      intro row hrow
      exact
        malTsevConstraintFold_stateAfter_rowLength
          d constraintArity default operation
            initial consumed hconsumed row hrow
    have hsize :=
      malTsevCompressedRows_state_size_le
        d initial.1 final.2 budget
          hmarkers hcount hlength
    rw [← hmarkerEq] at hsize
    simpa only
      [SymPlGH.Complexity.monomialMajorant_eval]
        using hsize

/-- Polynomial-time fold over a physically supplied fixed-arity
constraint list. The pure `stateAfter` equation is exact on all
encodings; frame correctness is proved separately. -/
noncomputable def malTsevConstraintFoldProgram
    (d constraintArity : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :
    Program
      ((List Unit × List (List (Fin d))) ×
        List (List ℕ × List (List (Fin d))))
      (List Unit × List (List (Fin d)))
      (inputEncoding (State d) (Constraint d))
      (State d) :=
  threadedListFold (State d) (Constraint d)
    (malTsevConstraintFoldClient d constraintArity
      default operation)
    (32 * (d + 1) *
      (finBitEncodingUniformBound d + 2)) 3
    (malTsevConstraintFoldClient_prefixBound
      d constraintArity default operation)

/-- The fold program computes the state after inserting all the constraints in order. -/
@[simp] theorem malTsevConstraintFoldProgram_run
    (d constraintArity : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (initial : List Unit × List (List (Fin d)))
    (entries : List (List ℕ × List (List (Fin d)))) :
    (malTsevConstraintFoldProgram d constraintArity
      default operation).run (initial, entries) =
      stateAfter
        (malTsevConstraintFoldClient d constraintArity
          default operation).run initial entries := by
  rfl

end SymPlGH.Complexity.Structured
