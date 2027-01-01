module

public import SymPlGH.Problem.Counting.CountingTM2CanonicalCellWireProgram
public import SymPlGH.Problem.Counting.CountingVerifierDimensionsProgram
public import SymPlGH.Complexity.Structured.FixedProgramList
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.UnaryRange

/-!
# Source-paid rows of canonical cell-coordinate streams

The palette fixes a finite ordered list of cell categories. A supplied
physical client produces one postfix stream for a binary stack slot and
one such category. A standard-TM2 program applies these clients at all
slots generated from the public source's unary stack width, preserving
row-major order. The client is an explicit input.
-/

@[expose] public section

namespace SymPlGH.Problem.VerifierCanonicalCellRows

open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.TM2CanonicalBitIndex
open SymPlGH.Problem.TM2CanonicalCellWireProgram

abbrev N_countingVerifierCanonicalCellRows := natBitEncoding
abbrev T_countingVerifierCanonicalCellRows := prodBitEncoding N_countingVerifierCanonicalCellRows N_countingVerifierCanonicalCellRows
abbrev L_countingVerifierCanonicalCellRows := listBitEncoding T_countingVerifierCanonicalCellRows
abbrev CountingVerifierCanonicalCellRows.R := listBitEncoding L_countingVerifierCanonicalCellRows
open CountingVerifierCanonicalCellRows
private abbrev S := listBitEncoding R
abbrev CountingVerifierCanonicalCellRows.B := bitstringEncoding

/-- All fixed cell categories in canonical numeric order. This list
depends on the verifier palette, never on the public width. -/
def cellKinds
    (tm : Turing.FinTM2) (palette : Palette tm) :
    List (CellKind tm) :=
  List.ofFn palette.cell.symm

/-- There is one cell kind per cell. -/
@[simp] theorem cellKinds_length
    (tm : Turing.FinTM2) (palette : Palette tm) :
    (cellKinds tm palette).length = palette.cellCount := by
  simp [cellKinds]

/-- Run one fixed client for each cell category at a supplied binary
stack slot. -/
noncomputable def slotCells
    (tm : Turing.FinTM2) (palette : Palette tm)
    (client : CellKind tm →
      Program ℕ (List (ℕ × ℕ)) N_countingVerifierCanonicalCellRows L_countingVerifierCanonicalCellRows) :
    Program ℕ (List (List (ℕ × ℕ))) N_countingVerifierCanonicalCellRows R :=
  listFixedPrograms N_countingVerifierCanonicalCellRows L_countingVerifierCanonicalCellRows
    ((cellKinds tm palette).map client)

/-- The slot cells program runs the client on each cell kind. -/
@[simp] theorem slotCells_run
    (tm : Turing.FinTM2) (palette : Palette tm)
    (client : CellKind tm →
      Program ℕ (List (ℕ × ℕ)) N_countingVerifierCanonicalCellRows L_countingVerifierCanonicalCellRows)
    (slot : ℕ) :
    (slotCells tm palette client).run slot =
      (cellKinds tm palette).map
        (fun cell => (client cell).run slot) := by
  simp [slotCells, List.map_map,
    Function.comp_def]

/-- Apply a fixed cell-category client to every stack slot paid for
by the public source's unary width. The nested framed rows are
physically flattened in their canonical order. -/
noncomputable def sourceCells
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (client : CellKind problem.verifierMachine.tm →
      Program ℕ (List (ℕ × ℕ)) N_countingVerifierCanonicalCellRows L_countingVerifierCanonicalCellRows) :
    Program (List Bool) (List (List (ℕ × ℕ))) B R :=
  (flattenFramedList L_countingVerifierCanonicalCellRows).comp
    ((mapFramedList
      (slotCells problem.verifierMachine.tm palette client)).comp
        (unaryRange.comp
          (VerifierDimensionsProgram.sourcePolynomial
            problem.verifierStackPolynomial)))

/-- The source cells program lists, for each slot below the stack polynomial at the source length,
    the client output of every cell kind at that slot. -/
@[simp] theorem sourceCells_run
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (client : CellKind problem.verifierMachine.tm →
      Program ℕ (List (ℕ × ℕ)) N_countingVerifierCanonicalCellRows L_countingVerifierCanonicalCellRows)
    (source : List Bool) :
    (sourceCells problem palette client).run source =
      ((List.range
        (problem.verifierStackPolynomial.eval source.length)).map
          (fun slot =>
            (cellKinds problem.verifierMachine.tm palette).map
              (fun cell => (client cell).run slot))).flatten := by
  simp [sourceCells]
  congr 1
  apply List.map_congr_left
  intro slot _
  exact slotCells_run problem.verifierMachine.tm
    palette client slot

/-- Concrete row of canonical one-hot input tokens, one token stream
per cell bit, ordered by slot then fixed cell category. -/
noncomputable def sourceCellInputs
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm) :
    Program (List Bool) (List (List (ℕ × ℕ))) B R :=
  sourceCells problem palette
    (inputToken problem.verifierMachine.tm palette)

/-- The source cell inputs program lists, for each stack slot up to the stack polynomial, the cell
    inputs of that slot. -/
theorem sourceCellInputs_run
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (source : List Bool) :
    (sourceCellInputs problem palette).run source =
      ((List.range
        (problem.verifierStackPolynomial.eval source.length)).map
          (fun slot =>
            (cellKinds problem.verifierMachine.tm palette).map
              (fun cell =>
                [(2, palette.labelCount + palette.stateCount +
                  slot * palette.cellCount +
                    (palette.cell cell).val)]))).flatten := by
  simp [sourceCellInputs, sourceCells_run,
    inputToken_run]

/-- Mapping an ordinary numerical range can be viewed as `ofFn`.
This connects the source-paid range host with the typed product
coordinate used by the canonical palette. -/
private theorem range_map_eq_ofFn
    {α : Type*} (count : ℕ) (f : ℕ → α) :
    (List.range count).map f =
      List.ofFn (fun i : Fin count => f i.val) := by
  rw [List.ofFn_eq_map,
    ← List.map_coe_finRange_eq_range,
    List.map_map]
  rfl

end SymPlGH.Problem.VerifierCanonicalCellRows
