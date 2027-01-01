module

public import SymPlGH.Problem.Record.RecordStackStepProgram
public import SymPlGH.Problem.Record.RecordPostorderProgram

/-!
# Polynomial-time completion rosters of fixed-table record trees

The input is the framed postorder instruction stream of a typed tree.
The source-paid fold uses the exact local clients at all three arities.
A valid stream leaves exactly its root roster on the stack.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured
open PlanarCounting.Statement
open scoped Classical

variable (F : ExactFieldPresentation) {Local Leaf Unary Binary : Type}
variable [Fintype Local] [Fintype Leaf] [Fintype Unary] [Fintype Binary]
variable (localBits : BitEncoding Local) (leafBits : BitEncoding Leaf)
variable (unaryBits : BitEncoding Unary) (binaryBits : BitEncoding Binary) {width : ℕ}
variable (tables : FixedRecordTables F.K Local Leaf Unary Binary width)

local notation "Token" => FixedRecordInstruction Local Leaf Unary Binary
local notation "SourceBits" => listBitEncoding (fixedRecordInstructionBits localBits leafBits unaryBits binaryBits)
local notation "Roster" => List (WitnessMessage F.K (List Local) width)
local notation "RosterBits" => listBitEncoding (witnessedMessageBits F (listBitEncoding localBits) width)
local notation "StackBits" => listBitEncoding RosterBits

def symbolSize {Local : Type} [Fintype Local] (bits : BitEncoding Local) : ℕ :=
  (Finset.univ : Finset Local).sup bits.size

private theorem symbolSize_bound {Local : Type} [Fintype Local] (bits : BitEncoding Local) (u : Local) :
    bits.size u ≤ symbolSize bits :=
  Finset.le_sup (f := bits.size) (Finset.mem_univ u)

def fixedTableStackProgram : Program (List Token) (List Roster) SourceBits StackBits :=
  recordPostorderStackProgram F.toValueCodecPresentation localBits leafBits unaryBits binaryBits
    (fixedRecordStackStepProgram F localBits tables leafBits unaryBits binaryBits)
    (recordStackCapConstant F.toValueCodecPresentation tables (symbolSize localBits))

private theorem fixedTableStackProgram_run (tokens : List Token) :
    (fixedTableStackProgram F localBits leafBits unaryBits binaryBits tables).run tokens =
      tokens.foldl (fixedRecordActions F localBits tables).step [] :=
  recordPostorderStackProgram_exact F.toValueCodecPresentation localBits leafBits unaryBits binaryBits tables
    (symbolSize localBits) (symbolSize_bound localBits) (fixedRecordActions F localBits tables)
    (fun tree => (fixedRecordActions_spec F localBits tables tree).1)
    (fun tree => (fixedRecordActions_spec F localBits tables tree).2)
    (fixedRecordStackStepProgram F localBits tables leafBits unaryBits binaryBits)
    (fixedRecordStackStepProgram_run F localBits tables leafBits unaryBits binaryBits) tokens

/-- Read the root roster from a physical instruction word. -/
def fixedTableRecordProgram : Program (List Token) Roster SourceBits RosterBits :=
  (selectFramedListGetD RosterBits []).comp
    ((constant SourceBits natBitEncoding 0).fanout
      (fixedTableStackProgram F localBits leafBits unaryBits binaryBits tables))

/-- The fixed table record program on a postorder evaluates the tree. -/
theorem fixedTableRecordProgram_run_postorder (tree : FixedRecordTree Local Leaf Unary Binary) :
    (fixedTableRecordProgram F localBits leafBits unaryBits binaryBits tables).run tree.postorder =
      (fixedRecordActions F localBits tables).evaluate tree := by
  simp [fixedTableRecordProgram, fixedTableStackProgram_run, PostorderActions.fold_postorder]

/-- The returned root rows are actual completions, span every possible
root message and number at most the fixed message width. -/
theorem fixedTableRecordProgram_spec (tree : FixedRecordTree Local Leaf Unary Binary) :
    let rows := (fixedTableRecordProgram F localBits leafBits unaryBits binaryBits tables).run tree.postorder
    CompletionRoster tree.completionWord (tree.message tables) rows ∧ rows.length ≤ width := by
  rw [fixedTableRecordProgram_run_postorder]
  exact fixedRecordActions_spec F localBits tables tree

end SymPlGH.Record
