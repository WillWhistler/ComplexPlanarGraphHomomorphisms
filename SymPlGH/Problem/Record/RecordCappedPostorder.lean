module

public import SymPlGH.Problem.Record.RecordPostorderSubtrees
public import SymPlGH.Complexity.Structured.CappedThreadFold
public import SymPlGH.Complexity.Structured.PhysicalMonomialBudget
public import SymPlGH.Encoding.ListSizeMonotone

/-!
# Source-paid postorder execution

A bound on the encoded result of each subtree pays for the whole
stack. The additional degree accounts for its number of cells.
The charge uses the complete framed source, including each node's
local data.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

variable {Token State : Type}
variable (tokenBits : BitEncoding Token) (stateBits : BitEncoding State)

local notation "Source" => listBitEncoding tokenBits
local notation "Stack" => listBitEncoding stateBits

/-- Start at the empty stack and pay the fixed polynomial cap
from the source word. -/
def cappedRecordStackProgram (client : Program (List State × Token) (List State)
    (prodBitEncoding Stack tokenBits) Stack) (coefficient exponent : ℕ) :
    Program (List Token) (List State) Source Stack := by
  let cap := physicalMonomialBudget Source coefficient exponent
  let initial := constant Source Stack []
  let request := (cap.fanout initial).fanout (Program.identity Source)
  let fold := cappedThreadFold Stack tokenBits client []
  exact (projectSecond unaryNatBitEncoding Stack).comp (fold.comp request)

/-- When the stack stays within the cap, the capped stack program runs the client fold uncapped. -/
theorem cappedRecordStackProgram_run_of_prefixBound
    (client : Program (List State × Token) (List State) (prodBitEncoding Stack tokenBits) Stack)
    (coefficient exponent : ℕ) (tokens : List Token)
    (prefixBound : ∀ consumed remaining, tokens = consumed ++ remaining →
      (Stack).size (stateAfter client.run [] consumed) ≤ coefficient * ((Source).size tokens + 1) ^ exponent) :
    (cappedRecordStackProgram tokenBits stateBits client coefficient exponent).run tokens =
      stateAfter client.run [] tokens := by
  have exactFold := cappedThreadFold_run_of_prefixBound Stack tokenBits client [] []
    (coefficient * ((Source).size tokens + 1) ^ exponent) tokens prefixBound
  unfold cappedRecordStackProgram
  change ((cappedThreadFold Stack tokenBits client []).run
    (((physicalMonomialBudget Source coefficient exponent).run tokens, []), tokens)).2 = _
  rw [physicalMonomialBudget_run]
  exact congrArg Prod.snd exactFold

private theorem listSize_le_succDegree (states : List State) (sourceSize coefficient exponent : ℕ)
    (length : states.length ≤ sourceSize) (each : ∀ state ∈ states,
      stateBits.size state ≤ coefficient * (sourceSize + 1) ^ exponent) :
    (Stack).size states ≤ 2 * (coefficient + 2) * (sourceSize + 1) ^ (exponent + 1) := by
  let power := (sourceSize + 1) ^ exponent
  have positive : 1 ≤ power := Nat.succ_le_of_lt (pow_pos (Nat.succ_pos _) _)
  have single : coefficient * power + 1 ≤ (coefficient + 1) * power := by
    rw [Nat.add_mul, one_mul]
    exact Nat.add_le_add_left positive _
  have cap : 1 ≤ (sourceSize + 1) ^ (exponent + 1) :=
    Nat.succ_le_of_lt (pow_pos (Nat.succ_pos _) _)
  calc
    (Stack).size states ≤ 2 * (states.length * (coefficient * power + 1) + 1) :=
      listBitEncoding_size_le stateBits states _ each
    _ ≤ 2 * ((sourceSize + 1) * ((coefficient + 1) * power) +
        (sourceSize + 1) ^ (exponent + 1)) :=
      Nat.mul_le_mul_left 2 (Nat.add_le_add (Nat.mul_le_mul (length.trans (Nat.le_succ _)) single) cap)
    _ = _ := by simp only [power, pow_succ]; ring

variable {Local Leaf Unary Binary : Type}
variable (localBits : BitEncoding Local) (leafBits : BitEncoding Leaf)
variable (unaryBits : BitEncoding Unary) (binaryBits : BitEncoding Binary)

local notation "Tree" => FixedRecordTree Local Leaf Unary Binary
local notation "Instruction" => FixedRecordInstruction Local Leaf Unary Binary
local notation "Instructions" => fixedRecordInstructionBits localBits leafBits unaryBits binaryBits
local notation "Total" => listBitEncoding Instructions

/-- Given the size bound for each literal subtree of the source,
every retained prefix stack fits in the source-paid budget. -/
theorem postorderPrefixStack_size_le (actions : PostorderActions Local Leaf Unary Binary State)
    (tree : Tree) (coefficient exponent : ℕ)
    (subtreeBound : ∀ subtree ∈ tree.subtrees, stateBits.size (actions.evaluate subtree) ≤
      coefficient * ((Total).size subtree.postorder + 1) ^ exponent)
    (consumed remaining : List Instruction) (split : tree.postorder = consumed ++ remaining) :
    (Stack).size (consumed.foldl actions.step []) ≤
      2 * (coefficient + 2) * ((Total).size tree.postorder + 1) ^ (exponent + 1) := by
  have prefixRead : tree.postorder.take consumed.length = consumed := by rw [split, List.take_left]
  let trees := consumed.foldl PostorderActions.subtreeActions.step []
  have stack : trees.map actions.evaluate = consumed.foldl actions.step [] :=
    actions.map_subtreeFold consumed []
  rw [← stack]
  apply listSize_le_succDegree
  · rw [List.length_map]
    apply (FixedRecordTree.postorderPrefixStack_length_le consumed).trans
    apply le_trans _ (length_le_listBitEncodingSize Instructions tree.postorder)
    rw [split, List.length_append]
    exact Nat.le_add_right _ _
  · intro state found
    obtain ⟨subtree, present, rfl⟩ := List.mem_map.mp found
    have source : subtree ∈ tree.subtrees := by
      have present' : subtree ∈
          (tree.postorder.take consumed.length).foldl PostorderActions.subtreeActions.step [] := by
        simpa only [prefixRead] using present
      exact (tree.mem_fold_take_postorder [] consumed.length subtree present').resolve_right (by simp)
    have bits := listBitEncoding_size_le_of_sublist Instructions
      (tree.postorder_sublist_of_mem_subtrees subtree source)
    exact (subtreeBound subtree source).trans
      (Nat.mul_le_mul_left coefficient (Nat.pow_le_pow_left (Nat.add_le_add_right bits 1) exponent))

/-- On the postorder of a tree, the capped stack program computes the tree's value stack. -/
theorem cappedRecordStackProgram_run_postorder (actions : PostorderActions Local Leaf Unary Binary State)
    (client : Program (List State × Instruction) (List State) (prodBitEncoding Stack Instructions) Stack)
    (clientRun : ∀ state instruction, client.run (state,instruction) = actions.step state instruction)
    (tree : Tree) (coefficient exponent : ℕ)
    (subtreeBound : ∀ subtree ∈ tree.subtrees, stateBits.size (actions.evaluate subtree) ≤
      coefficient * ((Total).size subtree.postorder + 1) ^ exponent) :
    (cappedRecordStackProgram Instructions stateBits client (2 * (coefficient + 2)) (exponent + 1)).run
      tree.postorder = [actions.evaluate tree] := by
  have ordinary (entries : List Instruction) : stateAfter client.run [] entries = entries.foldl actions.step [] := by
    unfold stateAfter
    congr 1
    funext state instruction
    exact clientRun state instruction
  rw [cappedRecordStackProgram_run_of_prefixBound, ordinary, actions.fold_postorder]
  intro consumed remaining split
  rw [ordinary]
  exact postorderPrefixStack_size_le stateBits localBits leafBits unaryBits binaryBits actions tree
    coefficient exponent subtreeBound consumed remaining split

end SymPlGH.Record
