module

public import SymPlGH.Problem.Record.RecordFixedTree

/-!
# Postorder stacks for fixed-table records

The framed instruction list pays for one transition per original node.
At a binary instruction the right child is on top of the stack. A
totalized underflow leaves the stack unchanged.
-/

@[expose] public section

namespace SymPlGH.Record

open SymPlGH

variable {Local Leaf Unary Binary : Type}

/-- The bit encoding of `FixedRecordInstruction Local Leaf Unary Binary`. -/
def fixedRecordInstructionBits (localBits : BitEncoding Local) (leafBits : BitEncoding Leaf)
    (unaryBits : BitEncoding Unary) (binaryBits : BitEncoding Binary) :
    BitEncoding (FixedRecordInstruction Local Leaf Unary Binary) :=
  let choices := listBitEncoding localBits
  sumBitEncoding (prodBitEncoding leafBits choices)
    (sumBitEncoding (prodBitEncoding unaryBits choices) (prodBitEncoding binaryBits choices))

/-- The three actions of a postorder stack evaluator. -/
structure PostorderActions (Local Leaf Unary Binary State : Type) where
  leaf : Leaf → List Local → State
  unary : Unary → List Local → State → State
  binary : Binary → List Local → State → State → State

namespace PostorderActions

variable {State : Type} (actions : PostorderActions Local Leaf Unary Binary State)

/-- One step of the postorder stack machine: a leaf pushes its state, and a unary or binary node
    combines the top states. -/
def step (stack : List State) : FixedRecordInstruction Local Leaf Unary Binary → List State
  | .inl (tag, choices) => actions.leaf tag choices :: stack
  | .inr (.inl (tag, choices)) =>
      match stack with
      | child :: rest => actions.unary tag choices child :: rest
      | [] => []
  | .inr (.inr (tag, choices)) =>
      match stack with
      | right :: left :: rest => actions.binary tag choices left right :: rest
      | _ => stack

/-- The state of a record tree computed recursively by the postorder actions. -/
def evaluate : FixedRecordTree Local Leaf Unary Binary → State
  | .leaf tag choices => actions.leaf tag choices
  | .unary tag choices child => actions.unary tag choices (evaluate child)
  | .binary tag choices left right => actions.binary tag choices (evaluate left) (evaluate right)

/-- The postorder stream pushes exactly this tree's evaluated result. -/
theorem fold_postorder (tree : FixedRecordTree Local Leaf Unary Binary) (stack : List State) :
    tree.postorder.foldl actions.step stack = actions.evaluate tree :: stack := by
  induction tree generalizing stack with
  | leaf tag choices => rfl
  | unary tag choices child ih => simp [FixedRecordTree.postorder, List.foldl_append, ih, step, evaluate]
  | binary tag choices left right ihLeft ihRight =>
      simp [FixedRecordTree.postorder, List.foldl_append, ihLeft, ihRight, step, evaluate]

/-- A semantic stack of the actual subtrees reconstructed from the stream. -/
def subtreeActions : PostorderActions Local Leaf Unary Binary (FixedRecordTree Local Leaf Unary Binary) :=
  ⟨FixedRecordTree.leaf, FixedRecordTree.unary, FixedRecordTree.binary⟩

/-- Evaluating after a subtree step is a step on the evaluated stack. -/
theorem map_subtreeStep (stack : List (FixedRecordTree Local Leaf Unary Binary))
    (instruction : FixedRecordInstruction Local Leaf Unary Binary) :
    ((subtreeActions.step stack instruction).map actions.evaluate) =
      actions.step (stack.map actions.evaluate) instruction := by
  rcases instruction with ⟨tag, choices⟩ | ⟨tag, choices⟩ | ⟨tag, choices⟩
  · rfl
  · cases stack <;> rfl
  · cases stack with
    | nil => rfl
    | cons right rest => cases rest <;> rfl

/-- Every processed prefix has a stack of precisely the subtrees it has
assembled so far. All evaluations use that same stack. -/
theorem map_subtreeFold (tokens : List (FixedRecordInstruction Local Leaf Unary Binary))
    (initial : List (FixedRecordTree Local Leaf Unary Binary)) :
    (tokens.foldl subtreeActions.step initial).map actions.evaluate =
      tokens.foldl actions.step (initial.map actions.evaluate) := by
  induction tokens generalizing initial with
  | nil => rfl
  | cons head rest ih =>
      rw [List.foldl_cons, List.foldl_cons, ih, map_subtreeStep]

private def subtreeNodeSum (stack : List (FixedRecordTree Local Leaf Unary Binary)) : ℕ :=
  (stack.map FixedRecordTree.nodeCount).sum

private theorem subtreeNodeSum_step (stack : List (FixedRecordTree Local Leaf Unary Binary))
    (instruction : FixedRecordInstruction Local Leaf Unary Binary) :
    subtreeNodeSum (subtreeActions.step stack instruction) ≤ subtreeNodeSum stack + 1 := by
  rcases instruction with ⟨tag, choices⟩ | ⟨tag, choices⟩ | ⟨tag, choices⟩
  · simp [subtreeNodeSum, subtreeActions, step, FixedRecordTree.nodeCount, Nat.add_comm]
  · cases stack <;> simp [subtreeNodeSum, subtreeActions, step, FixedRecordTree.nodeCount,
      Nat.add_comm, Nat.add_left_comm]
  · cases stack with
    | nil => simp [subtreeNodeSum, step]
    | cons right rest =>
        cases rest <;> simp [subtreeNodeSum, subtreeActions, step, FixedRecordTree.nodeCount,
          Nat.add_comm, Nat.add_left_comm]

/-- The total size of all subtrees on the stack is bounded by the initial
size plus the number of physically processed instructions. -/
theorem subtreeFold_nodeCount_le (tokens : List (FixedRecordInstruction Local Leaf Unary Binary))
    (initial : List (FixedRecordTree Local Leaf Unary Binary)) :
    ((tokens.foldl subtreeActions.step initial).map FixedRecordTree.nodeCount).sum ≤
      (initial.map FixedRecordTree.nodeCount).sum + tokens.length := by
  change subtreeNodeSum (tokens.foldl subtreeActions.step initial) ≤ subtreeNodeSum initial + tokens.length
  induction tokens generalizing initial with
  | nil => simp
  | cons head rest ih =>
      simp only [List.foldl_cons, List.length_cons]
      have stepBound := subtreeNodeSum_step initial head
      exact (ih _).trans (by omega)

end PostorderActions

end SymPlGH.Record
