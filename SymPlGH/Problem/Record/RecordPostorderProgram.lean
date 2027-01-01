module

public import SymPlGH.Problem.Record.RecordPostorderBounds
public import SymPlGH.Problem.Record.RecordCappedPostorder

/-!
# The source-paid postorder record fold

The physical token word supplies both the transitions and a unary quadratic
cap. A certified local stack transition yields exact execution under that
cap. No growing Gaussian workspace is carried from one subtree to another.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Statement SymPlGH.Complexity
open SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold

variable {d width : ℕ} (P : Presentation d) {Local Leaf Unary Binary : Type}

/-- Bit encoding of the postorder stack. -/
abbrev stackBits {d : ℕ} (P : Presentation d) {Local : Type}
    (localBits : BitEncoding Local) (width : ℕ) :=
  listBitEncoding (fixedRecordRosterBits P localBits width)

variable (localBits : BitEncoding Local) (leafBits : BitEncoding Leaf)
variable (unaryBits : BitEncoding Unary) (binaryBits : BitEncoding Binary)

local notation "Token" => FixedRecordInstruction Local Leaf Unary Binary
local notation "Stack" => List (List (WitnessMessage P.K (List Local) width))
local notation "TokenBits" => fixedRecordInstructionBits localBits leafBits unaryBits binaryBits
local notation "StackBits" => stackBits P localBits width

/-- A standard capped fold starting at the empty stack, with a cap paid
for by the complete source word. -/
def recordPostorderStackProgram (client : Program (Stack × Token) Stack
    (prodBitEncoding StackBits TokenBits) StackBits) (capConstant : ℕ) :
    Program (List Token) Stack (listBitEncoding TokenBits) StackBits :=
  cappedRecordStackProgram TokenBits (fixedRecordRosterBits P localBits width) client capConstant 2

variable [Fintype Local] [Fintype Leaf] [Fintype Unary] [Fintype Binary]
variable (tables : FixedRecordTables P.K Local Leaf Unary Binary width)

/-- One coefficient of the quadratic cap suffices for all token words. -/
def recordStackCapConstant (symbolSize : ℕ) : ℕ :=
  2 * (tables.treeRosterBitBound P symbolSize 1 + 2)

private theorem rosterBound_le_affine (symbolSize n : ℕ) :
    tables.treeRosterBitBound P symbolSize n ≤ tables.treeRosterBitBound P symbolSize 1 * (n + 1) := by
  let R := tables.treeRosterBitBound P symbolSize
  have affine : R n + n * R 0 = n * R 1 + R 0 := by
    unfold R FixedRecordTables.treeRosterBitBound FixedRecordTables.treeMessageBitBound
    ring
  have base : R 0 ≤ R 1 := by
    unfold R FixedRecordTables.treeRosterBitBound FixedRecordTables.treeMessageBitBound
    gcongr <;> omega
  calc
    R n ≤ R n + n * R 0 := Nat.le_add_right _ _
    _ = n * R 1 + R 0 := affine
    _ ≤ n * R 1 + R 1 := Nat.add_le_add_left base _
    _ = R 1 * (n + 1) := by ring

/-- The postorder stack bound is quadratic in the length. -/
theorem postorderStackBitBound_le_quadratic (symbolSize n : ℕ) :
    postorderStackBitBound P tables symbolSize n ≤ recordStackCapConstant P tables symbolSize * (n + 1) ^ 2 := by
  let R := tables.treeRosterBitBound P symbolSize
  have entry : R n + 1 ≤ (R 1 + 1) * (n + 1) := by
    calc
      R n + 1 ≤ R 1 * (n + 1) + (n + 1) := Nat.add_le_add
        (rosterBound_le_affine P tables symbolSize n) (by omega)
      _ = (R 1 + 1) * (n + 1) := by ring
  have total : n * (R n + 1) + 1 ≤ (R 1 + 2) * (n + 1) ^ 2 := by
    calc
      _ ≤ (n + 1) * ((R 1 + 1) * (n + 1)) + (n + 1) ^ 2 :=
        Nat.add_le_add (Nat.mul_le_mul (by omega) entry)
          (Nat.succ_le_of_lt (pow_pos (Nat.succ_pos n) 2))
      _ = _ := by ring
  exact (Nat.mul_le_mul_left 2 total).trans_eq (by unfold recordStackCapConstant; ring)

/-- Certified transitions run exactly from the empty stack on any framed
token list. Each retained subtree roster has the checked coordinate budget. -/
theorem recordPostorderStackProgram_exact
    (symbolSize : ℕ) (symbolBound : ∀ s, localBits.size s ≤ symbolSize)
    (actions : PostorderActions Local Leaf Unary Binary (List (WitnessMessage P.K (List Local) width)))
    (correct : ∀ tree, CompletionRoster tree.completionWord (tree.message tables) (actions.evaluate tree))
    (bounded : ∀ tree, (actions.evaluate tree).length ≤ width)
    (client : Program (Stack × Token) Stack (prodBitEncoding StackBits TokenBits) StackBits)
    (clientRun : ∀ state instruction, client.run (state, instruction) = actions.step state instruction)
    (tokens : List Token) :
    (recordPostorderStackProgram P localBits leafBits unaryBits binaryBits client
      (recordStackCapConstant P tables symbolSize)).run tokens = tokens.foldl actions.step [] := by
  let source := listBitEncoding TokenBits
  let cap := recordStackCapConstant P tables symbolSize * (source.size tokens + 1) ^ 2
  have ordinary (entries : List Token) : stateAfter client.run [] entries = entries.foldl actions.step [] := by
    unfold stateAfter
    congr 1
    funext state instruction
    exact clientRun state instruction
  have prefixSize (consumed remaining : List Token) (split : tokens = consumed ++ remaining) :
      (StackBits).size (stateAfter client.run [] consumed) ≤ cap := by
    have length : consumed.length ≤ source.size tokens := by
      apply le_trans _ (length_le_listBitEncodingSize TokenBits tokens)
      simp [split]
    rw [ordinary]
    apply (postorderStack_size_le P tables localBits symbolSize symbolBound actions correct bounded consumed).trans
    apply (postorderStackBitBound_le_quadratic P tables symbolSize consumed.length).trans
    unfold cap
    gcongr
  rw [recordPostorderStackProgram, cappedRecordStackProgram_run_of_prefixBound _ _ _ _ _ _ prefixSize, ordinary]

end SymPlGH.Record
