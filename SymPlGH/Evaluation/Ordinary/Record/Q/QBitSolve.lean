module

public import SymPlGH.Algorithm.Pfaffian.NumericIncidenceParitySolve
public import SymPlGH.Algorithm.Pfaffian.NumericIncidenceParityAddRowsCorrect
public import SymPlGH.Algorithm.Pfaffian.NumericIncidenceParityBackSubstituteMachine
public import SymPlGH.Complexity.Structured.OptionMap
public import SymPlGH.Core.Boolean.BooleanAlternatingMatrixPivot
public import SymPlGH.Complexity.Structured.UnaryRange

/-!
# One solution of the affine bit equations, costed

See Lemma 17.27. A system of Boolean equations of a given width, each a coefficient row
and a target bit, is solved by triangular elimination (`qEliminateProgram`) followed by back-substitution with every
free bit zero (`boolSolveRows`); `qBitSolveProgram` is this solver as one costed program, the width read in unary. A
returned vector solves every equation (`qBitSolve_some`); no returned vector means the system has no solution over
`ZMod 2` (`qBitSolve_none`). A row holds at a Boolean vector exactly when it holds at its bits
(`satisfied_iff_rowHolds`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.Algorithm.Pfaffian SymPlGH.Core
open scoped BigOperators

set_option backward.isDefEq.respectTransparency false

abbrev QBitSolve.N := natBitEncoding
open QBitSolve
abbrev QBitSolve.U := unaryNatBitEncoding
abbrev QBitSolve.Bits := listBitEncoding boolBitEncoding
abbrev QBitSolve.Row := prodBitEncoding Bits boolBitEncoding
abbrev Pivot := optionBitEncoding Row
abbrev QBitSolve.Basis := listBitEncoding Pivot

/-- **The costed elimination of a Boolean system**: the width in unary and the rows; it returns the triangular basis,
or `none` when the system is inconsistent. -/
def qEliminateProgram :
    Program (ℕ × List BoolParityRow) (Option BoolParityBasis) (prodBitEncoding U (listBitEncoding Row))
      (optionBitEncoding Basis) := by
  let width := unaryRange.comp (projectFirst U (listBitEncoding Row))
  let rows := projectSecond U (listBitEncoding Row)
  let initial := (optionSomeProgram Basis).comp ((mapFramedList (constant N Pivot none)).comp width)
  exact boolAddRowsOptionProgram.comp (initial.fanout rows)

private theorem emptyBasis_wellShaped (w : ℕ) : boolBasisWellShaped (List.replicate w none) := by
  induction w with
  | zero => trivial
  | succ w ih =>
    change boolBasisWellShaped (none :: List.replicate w none)
    exact ih

/-- The costed elimination computes `boolBasisAddRows` from the empty basis, on rows of the given width. -/
theorem qEliminateProgram_run (w : ℕ) (rows : List BoolParityRow) (hw : ∀ row ∈ rows, row.1.length = w) :
    qEliminateProgram.run (w, rows) = boolBasisAddRows (List.replicate w none) rows := by
  have slots : (List.range w).map (fun _ => (none : Option BoolParityRow)) = List.replicate w none := by
    rw [List.map_const', List.length_range]
  simp only [qEliminateProgram, Program.comp_run, Program.fanout_run, boolAddRowsOptionProgram_run,
    optionSomeProgram_run, mapFramedList_run, projectFirst_run, projectSecond_run, unaryRange_run]
  change List.foldl (fun state row => boolAddRowsOptionStep (state, row))
    (some ((List.range w).map (fun _ => (none : Option BoolParityRow)))) rows = _
  rw [slots, boolAddRowsOptionFold_eq_basisAddRows _ _ (emptyBasis_wellShaped w) (by simpa using hw)]

/-- **The costed solver of a Boolean system**: the width in unary and the rows; it returns one solution or `none`. -/
def qBitSolveProgram :
    Program (ℕ × List BoolParityRow) (Option (List Bool)) (prodBitEncoding U (listBitEncoding Row))
      (optionBitEncoding Bits) :=
  (mapOptionProgram boolBackSubstituteProgram []).comp qEliminateProgram

/-- The costed solver computes `boolSolveRows` on rows of the given width. -/
theorem qBitSolveProgram_run (w : ℕ) (rows : List BoolParityRow) (hw : ∀ row ∈ rows, row.1.length = w) :
    qBitSolveProgram.run (w, rows) = boolSolveRows w rows := by
  rw [qBitSolveProgram, Program.comp_run, qEliminateProgram_run w rows hw, mapOptionProgram_run]
  rfl

/-- The bits of a list of width `w`, as a vector over `ZMod 2`. -/
def bitVec (w : ℕ) (l : List Bool) : Fin w → ZMod 2 := fun j => boolToF2 (l.getD j false)

/-- **The equation of a row** over `ZMod 2`: the row coefficients against `x` give the target bit. -/
def RowHolds (w : ℕ) (row : BoolParityRow) (x : Fin w → ZMod 2) : Prop :=
  ∑ j, bitVec w row.1 j * x j = boolToF2 row.2

private theorem boolToF2_xor (a b : Bool) : boolToF2 (a ^^ b) = boolToF2 a + boolToF2 b := by
  cases a <;> cases b <;> decide

private theorem boolToF2_and (a b : Bool) : boolToF2 (a && b) = boolToF2 a * boolToF2 b := by
  cases a <;> cases b <;> decide

private theorem boolToF2_injective : Function.Injective boolToF2 := by
  intro a b h
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- The dot product of two rows of width `w` over `ZMod 2`. -/
theorem boolDot_eq_sum : ∀ (w : ℕ) (c v : List Bool), c.length = w → v.length = w →
    boolToF2 (boolDot c v) = ∑ j : Fin w, bitVec w c j * bitVec w v j
  | 0, [], [], _, _ => by simp [boolDot, boolToF2]
  | w + 1, a :: c, b :: v, hc, hv => by
    rw [boolDot_cons, boolToF2_xor, boolToF2_and, Fin.sum_univ_succ,
      boolDot_eq_sum w c v (by simpa using hc) (by simpa using hv)]
    simp [bitVec]
  | 0, _ :: _, _, hc, _ => by simp at hc
  | 0, [], _ :: _, _, hv => by simp at hv
  | _ + 1, [], _, hc, _ => by simp at hc
  | _ + 1, _ :: _, [], _, hv => by simp at hv

private theorem ofFn_bitVec_inv (w : ℕ) (x : Fin w → ZMod 2) :
    bitVec w (List.ofFn fun j => decide (x j = 1)) = x := by
  funext j
  simp only [bitVec, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp only [j.isLt, Option.getD_some, dite_true]
  generalize x j = a
  fin_cases a <;> decide

/-- **A row holds at a Boolean vector exactly when it holds at its bits over `ZMod 2`.** -/
theorem satisfied_iff_rowHolds (w : ℕ) (row : BoolParityRow) (hrow : row.1.length = w) (a : Fin w → Bool) :
    BoolParityRow.Satisfied row (List.ofFn a) ↔ RowHolds w row fun j => boolToF2 (a j) := by
  have hv : bitVec w (List.ofFn a) = fun j => boolToF2 (a j) := by
    funext j
    simp [bitVec, List.getD_eq_getElem?_getD]
  have h := boolDot_eq_sum w row.1 (List.ofFn a) hrow (by simp)
  rw [hv] at h
  rw [RowHolds, ← h]
  exact ⟨congrArg boolToF2, fun h => boolToF2_injective h⟩

/-- **A returned vector solves every equation.** -/
theorem qBitSolve_some (w : ℕ) (rows : List BoolParityRow) (hw : ∀ row ∈ rows, row.1.length = w)
    (vals : List Bool) (h : qBitSolveProgram.run (w, rows) = some vals) :
    ∀ row ∈ rows, RowHolds w row (bitVec w vals) := by
  rw [qBitSolveProgram_run w rows hw] at h
  obtain ⟨hlen, hsat⟩ := boolSolveRows_sound w rows hw vals h
  intro row hrow
  have := congrArg boolToF2 (hsat row hrow)
  rw [boolDot_eq_sum w _ _ (hw row hrow) hlen] at this
  exact this

/-- **No returned vector, no solution.** -/
theorem qBitSolve_none (w : ℕ) (rows : List BoolParityRow) (hw : ∀ row ∈ rows, row.1.length = w)
    (h : qBitSolveProgram.run (w, rows) = none) (x : Fin w → ZMod 2) : ¬ ∀ row ∈ rows, RowHolds w row x := by
  rw [qBitSolveProgram_run w rows hw] at h
  intro hx
  refine boolSolveRows_none_no_solution w rows hw h ⟨List.ofFn fun j => decide (x j = 1), by simp, ?_⟩
  intro row hrow
  apply boolToF2_injective
  rw [boolDot_eq_sum w _ _ (hw row hrow) (by simp), ofFn_bitVec_inv]
  exact hx row hrow

end SymPlGH.Evaluation.Ordinary
