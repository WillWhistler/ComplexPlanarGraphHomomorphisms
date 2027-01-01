module

public import SymPlGH.Problem.Record.RecordPostorderSemantics

/-!
# The subtrees retained by a physical postorder prefix

The stack at any prefix contains only subtrees of the source tree
and cells already present on entry. The local instruction data is
retained in each subtree's own framed word.
-/

@[expose] public section

namespace SymPlGH.Record

variable {Local Leaf Unary Binary : Type}

namespace FixedRecordTree

local notation "Tree" => FixedRecordTree Local Leaf Unary Binary

/-- The subtrees of a record tree, the tree itself first. -/
def subtrees : Tree → List Tree
  | tree@(.leaf ..) => [tree]
  | tree@(.unary _ _ child) => tree :: child.subtrees
  | tree@(.binary _ _ left right) => tree :: (left.subtrees ++ right.subtrees)

/-- Every tree is among its own subtrees. -/
@[simp] theorem mem_own_subtrees (tree : Tree) : tree ∈ tree.subtrees := by
  cases tree <;> simp [subtrees]

/-- The postorder of a subtree is a sublist of the postorder of the tree. -/
theorem postorder_sublist_of_mem_subtrees (tree other : Tree) (mem : other ∈ tree.subtrees) :
    other.postorder.Sublist tree.postorder := by
  induction tree with
  | leaf tag choices =>
      have same : other = .leaf tag choices := by simpa [subtrees] using mem
      subst other
      exact List.Sublist.refl _
  | unary tag choices child ih =>
      rcases List.mem_cons.mp mem with same | inChild
      · subst other
        exact List.Sublist.refl _
      · exact (ih inChild).trans (List.sublist_append_left _ _)
  | binary tag choices left right ihLeft ihRight =>
      rcases List.mem_cons.mp mem with same | inChildren
      · subst other
        exact List.Sublist.refl _
      · apply List.Sublist.trans _ (List.sublist_append_left _ _)
        rcases List.mem_append.mp inChildren with inLeft | inRight
        · exact (ihLeft inLeft).trans (List.sublist_append_left _ _)
        · exact (ihRight inRight).trans (List.sublist_append_right _ _)

local notation "reconstruct" => @PostorderActions.subtreeActions Local Leaf Unary Binary

private theorem evaluate_reconstructed (tree : Tree) : (reconstruct).evaluate tree = tree := by
  induction tree <;> simp_all [PostorderActions.evaluate, PostorderActions.subtreeActions]

private theorem fold_reconstruct_postorder (tree : Tree) (stack : List Tree) :
    tree.postorder.foldl (reconstruct).step stack = tree :: stack := by
  rw [PostorderActions.fold_postorder, evaluate_reconstructed]

/-- Any tree retained partway through a well-shaped source comes from
one of its literal subtrees or the existing stack. -/
theorem mem_fold_take_postorder (tree : Tree) (stack : List Tree) (prefixLength : ℕ)
    (other : Tree) (mem : other ∈ (tree.postorder.take prefixLength).foldl (reconstruct).step stack) :
    other ∈ tree.subtrees ∨ other ∈ stack := by
  by_cases done : tree.postorder.length ≤ prefixLength
  · rw [List.take_of_length_le done, fold_reconstruct_postorder] at mem
    rcases List.mem_cons.mp mem with same | inStack
    · subst other
      exact Or.inl tree.mem_own_subtrees
    · exact Or.inr inStack
  · induction tree generalizing stack prefixLength with
    | leaf tag choices =>
        cases prefixLength with
        | zero => exact Or.inr mem
        | succ n => exact (done (by simp [postorder])).elim
    | unary tag choices child ih =>
        have before : prefixLength ≤ child.postorder.length := by
          simp only [postorder, List.length_append, List.length_singleton] at done
          omega
        rw [postorder, List.take_append_of_le_length before] at mem
        by_cases childDone : child.postorder.length ≤ prefixLength
        · rw [List.take_of_length_le childDone, fold_reconstruct_postorder] at mem
          rcases List.mem_cons.mp mem with same | inStack
          · subst other
            exact Or.inl (List.mem_cons_of_mem _ child.mem_own_subtrees)
          · exact Or.inr inStack
        · exact (ih stack prefixLength mem childDone).imp (List.mem_cons_of_mem _) id
    | binary tag choices left right ihLeft ihRight =>
        have before : prefixLength ≤ (left.postorder ++ right.postorder).length := by
          simp only [postorder, List.length_append, List.length_singleton] at done ⊢
          omega
        rw [postorder, List.take_append_of_le_length before, List.take_append, List.foldl_append] at mem
        by_cases leftDone : left.postorder.length ≤ prefixLength
        · rw [List.take_of_length_le leftDone, fold_reconstruct_postorder] at mem
          by_cases rightDone : right.postorder.length ≤ prefixLength - left.postorder.length
          · rw [List.take_of_length_le rightDone, fold_reconstruct_postorder] at mem
            rcases List.mem_cons.mp mem with same | inLeftStack
            · subst other
              exact Or.inl (List.mem_cons_of_mem _ (List.mem_append_right _ right.mem_own_subtrees))
            · rcases List.mem_cons.mp inLeftStack with same | inStack
              · subst other
                exact Or.inl (List.mem_cons_of_mem _ (List.mem_append_left _ left.mem_own_subtrees))
              · exact Or.inr inStack
          · rcases ihRight (left :: stack) (prefixLength - left.postorder.length) mem rightDone with
                inRight | inLeftStack
            · exact Or.inl (List.mem_cons_of_mem _ (List.mem_append_right _ inRight))
            · rcases List.mem_cons.mp inLeftStack with same | inStack
              · subst other
                exact Or.inl (List.mem_cons_of_mem _ (List.mem_append_left _ left.mem_own_subtrees))
              · exact Or.inr inStack
        · have zero : prefixLength - left.postorder.length = 0 := by omega
          simp only [zero, List.take_zero, List.foldl_nil] at mem
          exact (ihLeft stack prefixLength mem leftDone).imp
            (fun inLeft => List.mem_cons_of_mem _ (List.mem_append_left _ inLeft)) id

/-- The stack cannot have more cells than the number of processed
instructions, including a prefix that stops inside a child. -/
theorem postorderPrefixStack_length_le
    (tokens : List (FixedRecordInstruction Local Leaf Unary Binary)) :
    (tokens.foldl (reconstruct).step []).length ≤ tokens.length := by
  have stackSize (stack : List Tree) : stack.length ≤ (stack.map nodeCount).sum := by
    induction stack with
    | nil => simp
    | cons tree rest ih =>
        have positive : 0 < tree.nodeCount := by cases tree <;> simp [nodeCount]
        simp only [List.length_cons, List.map_cons,List.sum_cons]
        omega
  exact (stackSize _).trans (by simpa using
    @PostorderActions.subtreeFold_nodeCount_le Local Leaf Unary Binary tokens [])

end FixedRecordTree

end SymPlGH.Record
