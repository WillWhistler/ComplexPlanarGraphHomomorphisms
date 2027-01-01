module

public import SymPlGH.Problem.Record.RecordLeafUnaryProgram
public import SymPlGH.Problem.ProgrammedRecordStack

/-!
# The exact local transition on a record stack

The stack stores one bounded completion roster per subtree. Leaf, unary
and binary tokens dispatch to the fixed table clients and replace zero,
one or two stack entries. Underflow leaves the complete stack unchanged.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured
open PlanarCounting.Statement

variable (F : ExactFieldPresentation) {Local Leaf Unary Binary : Type} [Fintype Local]
variable (localBits : BitEncoding Local) {width : ℕ}
variable (tables : FixedRecordTables F.K Local Leaf Unary Binary width)

local notation "Roster" => List (WitnessMessage F.K (List Local) width)
local notation "RosterBits" => listBitEncoding (witnessedMessageBits F (listBitEncoding localBits) width)
local notation "StackBits" => listBitEncoding RosterBits
def fixedRecordClients : ProgrammedRecordActions Leaf Unary Binary localBits RosterBits where
  leaf tag := preorderLeafRecordProgram F localBits (tables.leaf tag)
  unary tag := preorderUnaryRecordProgram F localBits (tables.unaryMap tag)
  binary tag := preorderBinaryRecordProgram F localBits (tables.binaryMap tag)

/-- The postorder actions of the fixed record clients. -/
def fixedRecordActions : PostorderActions Local Leaf Unary Binary Roster :=
  (fixedRecordClients F localBits tables).actions

/-- Every actual schedule tree evaluates to a bounded roster of actual
individual completions whose messages span the whole completion space. -/
theorem fixedRecordActions_spec (tree : FixedRecordTree Local Leaf Unary Binary) :
    let rows := (fixedRecordActions F localBits tables).evaluate tree
    CompletionRoster tree.completionWord (tree.message tables) rows ∧ rows.length ≤ width := by
  induction tree with
  | leaf tag choices => exact preorderLeafRecordProgram_spec F localBits (tables.leaf tag) choices
  | unary tag choices child ih =>
      exact preorderUnaryRecordProgram_spec F localBits (tables.unaryMap tag) choices
        child.completionWord (child.message tables) _ ih.1
  | binary tag choices left right ihLeft ihRight =>
      exact preorderBinaryRecordProgram_spec F localBits (tables.binaryMap tag) choices
        left.completionWord right.completionWord (left.message tables) (right.message tables) _ _ ihLeft.1 ihRight.1

variable [Fintype Leaf] [Fintype Unary] [Fintype Binary]
variable (leafBits : BitEncoding Leaf) (unaryBits : BitEncoding Unary) (binaryBits : BitEncoding Binary)

local notation "Token" => FixedRecordInstruction Local Leaf Unary Binary
local notation "TokenBits" => fixedRecordInstructionBits localBits leafBits unaryBits binaryBits

/-- Dispatch one physical token using the shared stack and choice words. -/
def fixedRecordStackStepProgram :
    Program (List Roster × Token) (List Roster) (prodBitEncoding StackBits TokenBits) StackBits :=
  (fixedRecordClients F localBits tables).stackStepProgram [] leafBits unaryBits binaryBits

/-- The stack step program applies one fixed record action for the token. -/
theorem fixedRecordStackStepProgram_run (stack : List Roster) (token : Token) :
    (fixedRecordStackStepProgram F localBits tables leafBits unaryBits binaryBits).run (stack, token) =
      (fixedRecordActions F localBits tables).step stack token :=
  (fixedRecordClients F localBits tables).stackStepProgram_run [] leafBits unaryBits binaryBits stack token

end SymPlGH.Record
