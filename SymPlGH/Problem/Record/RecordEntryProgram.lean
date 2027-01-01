module

public import SymPlGH.Problem.Record.RecordFixedTreeProgram
public import SymPlGH.Problem.Record.RecordRootRead
public import SymPlGH.Complexity.Structured.FramedListSingleton

/-!
# Exact entries of fixed-table record trees

An entry word specifies a stencil and one corner choice at each node in
postorder. Singleton choice lists make the root's completion space the span
of one message. The exact field read also covers a message discarded as zero.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured
open PlanarCounting.Statement

variable {Local Leaf Unary Binary : Type}

/-- A postorder instruction with the chosen corner label of that node. -/
abbrev FixedRecordEntryInstruction (Local Leaf Unary Binary : Type) :=
  (Leaf × Local) ⊕ ((Unary × Local) ⊕ (Binary × Local))

/-- The bit encoding of `FixedRecordEntryInstruction Local Leaf Unary Binary`. -/
def fixedRecordEntryInstructionBits (localBits : BitEncoding Local) (leafBits : BitEncoding Leaf)
    (unaryBits : BitEncoding Unary) (binaryBits : BitEncoding Binary) :
    BitEncoding (FixedRecordEntryInstruction Local Leaf Unary Binary) :=
  sumBitEncoding (prodBitEncoding leafBits localBits)
    (sumBitEncoding (prodBitEncoding unaryBits localBits) (prodBitEncoding binaryBits localBits))

namespace FixedRecordTree

/-- The physical entry word keeps the stencil of each original node. -/
def entryPostorder : (tree : FixedRecordTree Local Leaf Unary Binary) → tree.Completion →
    List (FixedRecordEntryInstruction Local Leaf Unary Binary)
  | .leaf tag _, assignment => [.inl (tag, assignment.val)]
  | .unary tag _ child, assignment =>
      child.entryPostorder assignment.2 ++ [.inr (.inl (tag, assignment.1.val))]
  | .binary tag _ left right, assignment =>
      left.entryPostorder assignment.2.1 ++ right.entryPostorder assignment.2.2 ++
        [.inr (.inr (tag, assignment.1.val))]

/-- The entry postorder of a completion has one entry per node. -/
@[simp] theorem entryPostorder_length (tree : FixedRecordTree Local Leaf Unary Binary)
    (assignment : tree.Completion) : (tree.entryPostorder assignment).length = tree.nodeCount := by
  induction tree <;> simp_all [entryPostorder, nodeCount, Nat.add_assoc]

end FixedRecordTree

variable (F : ExactFieldPresentation)
variable (localBits : BitEncoding Local) (leafBits : BitEncoding Leaf)
variable (unaryBits : BitEncoding Unary) (binaryBits : BitEncoding Binary) {width : ℕ}
variable (tables : FixedRecordTables F.K Local Leaf Unary Binary width)
variable (root : (Fin width → F.K) →ₗ[F.K] F.K)

variable [Fintype Local] [Fintype Leaf] [Fintype Unary] [Fintype Binary]

end SymPlGH.Record
