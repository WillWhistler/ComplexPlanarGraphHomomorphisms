module

public import SymPlGH.Problem.Record.RecordFixedTreeHeight
public import SymPlGH.Problem.Record.RecordPostorderSemantics

/-!
# Source-paid size of postorder completion stacks

The stack contains only rosters of completed subtrees. Their total size
in nodes is bounded by the processed instruction count, and every retained
row has the original subtree's bit bound.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Statement SymPlGH.Complexity.Structured

variable {d width : ℕ} (P : Presentation d)
variable {Local Leaf Unary Binary : Type} [Fintype Local] [Fintype Leaf] [Fintype Unary] [Fintype Binary]
variable (tables : FixedRecordTables P.K Local Leaf Unary Binary width)

/-- The bit encoding of `List (WitnessMessage P.K (List Local) width)`. -/
abbrev fixedRecordRosterBits {d : ℕ} (P : Presentation d) {Local : Type}
    (localBits : BitEncoding Local) (width : ℕ) :
    BitEncoding (List (WitnessMessage P.K (List Local) width)) :=
  listBitEncoding (prodBitEncoding (listBitEncoding localBits)
    (homogeneousFinitePiEncoding P.bitEncoding width))

omit [Fintype Local] [Fintype Leaf] [Fintype Unary] [Fintype Binary] in
private theorem nodeSum_bounds (stack : List (FixedRecordTree Local Leaf Unary Binary)) :
    stack.length ≤ (stack.map FixedRecordTree.nodeCount).sum ∧
      ∀ tree ∈ stack, tree.nodeCount ≤ (stack.map FixedRecordTree.nodeCount).sum := by
  induction stack with
  | nil => simp
  | cons head tail ih =>
      have positive : 0 < head.nodeCount := by cases head <;> simp [FixedRecordTree.nodeCount]
      rcases ih with ⟨count, members⟩
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      refine ⟨by omega, ?_⟩
      intro tree member
      rcases List.mem_cons.mp member with rfl | tailMem
      · omega
      · have bound := members tree tailMem
        omega

/-- A quadratic source budget for a stack of exact bounded rosters. -/
def postorderStackBitBound (symbolSize tokens : ℕ) : ℕ :=
  2 * (tokens * (tables.treeRosterBitBound P symbolSize tokens + 1) + 1)

/-- Every prefix started with an empty stack fits the source-paid budget,
provided each action evaluates its subtree to an original spanning roster. -/
theorem postorderStack_size_le
    (localBits : BitEncoding Local) (symbolSize : ℕ) (symbolBound : ∀ s, localBits.size s ≤ symbolSize)
    (actions : PostorderActions Local Leaf Unary Binary (List (WitnessMessage P.K (List Local) width)))
    (correct : ∀ tree, CompletionRoster tree.completionWord (tree.message tables) (actions.evaluate tree))
    (bounded : ∀ tree, (actions.evaluate tree).length ≤ width)
    (tokens : List (FixedRecordInstruction Local Leaf Unary Binary)) :
    (listBitEncoding (fixedRecordRosterBits P localBits width)).size (tokens.foldl actions.step []) ≤
      postorderStackBitBound P tables symbolSize tokens.length := by
  let stack := tokens.foldl PostorderActions.subtreeActions.step []
  let encoding := fixedRecordRosterBits P localBits width
  have stackEq : stack.map actions.evaluate = tokens.foldl actions.step [] :=
    PostorderActions.map_subtreeFold actions tokens []
  have nodeBound : (stack.map FixedRecordTree.nodeCount).sum ≤ tokens.length := by
    simpa only [List.map_nil, List.sum_nil, Nat.zero_add, stack] using
      PostorderActions.subtreeFold_nodeCount_le tokens []
  obtain ⟨stackLength, nodeSizes⟩ := nodeSum_bounds stack
  have single (rows : List (WitnessMessage P.K (List Local) width))
      (mem : rows ∈ stack.map actions.evaluate) :
      encoding.size rows ≤ tables.treeRosterBitBound P symbolSize tokens.length := by
    obtain ⟨tree, htree, rfl⟩ := List.mem_map.mp mem
    have treeBound := tables.treeRoster_size_le P tree localBits symbolSize symbolBound
      (actions.evaluate tree) (correct tree) (bounded tree)
    rw [FixedRecordTree.postorder_length] at treeBound
    have nodes : tree.nodeCount ≤ tokens.length := (nodeSizes tree htree).trans nodeBound
    apply treeBound.trans
    unfold FixedRecordTables.treeRosterBitBound FixedRecordTables.treeMessageBitBound
    gcongr
  rw [← stackEq]
  apply (listBitEncoding_size_le encoding _ _ single).trans
  unfold postorderStackBitBound
  rw [List.length_map]
  gcongr
  exact stackLength.trans nodeBound

end SymPlGH.Record
