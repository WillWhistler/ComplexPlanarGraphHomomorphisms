module

public import SymPlGH.Problem.Record.RecordPreorderStep

/-!
# Fixed-table record trees

A stencil tag selects a fixed leaf, unary or binary coefficient table. A
node's framed choice list gives its admitted local corner labels. This
tree describes the record with independent corners before any separate
identifications of their labels.
-/

@[expose] public section

namespace SymPlGH.Record

open scoped BigOperators

/-- Leaf, unary and binary record stencils in one padded width. -/
structure FixedRecordTables (K Local Leaf Unary Binary : Type) (width : ℕ) where
  leaf : Leaf → Local → Fin width → K
  unary : Unary → Local → Fin width → Fin width → K
  binary : Binary → Local → Fin width → Fin width → Fin width → K

namespace FixedRecordTables

variable {K Local Leaf Unary Binary : Type} [Field K] {width : ℕ}
variable (tables : FixedRecordTables K Local Leaf Unary Binary width)

/-- A unary stencil acts on one child vector by its fixed matrix. -/
def unaryMap (tag : Unary) (choice : Local) : (Fin width → K) →ₗ[K] (Fin width → K) where
  toFun child i := ∑ j, tables.unary tag choice i j * child j
  map_add' left right := by
    funext i
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' scalar child := by
    funext i
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring

/-- Entry `i` of the unary record map is the sum over `j` of the unary table entry at `(i, j)`
    times entry `j` of the child. -/
@[simp] theorem unaryMap_apply (tag : Unary) (choice : Local) (child : Fin width → K) (i : Fin width) :
    tables.unaryMap tag choice child i = ∑ j, tables.unary tag choice i j * child j := rfl

/-- A binary stencil is the bilinear contraction used by the preorder program. -/
def binaryMap (tag : Binary) (choice : Local) :
    (Fin width → K) →ₗ[K] (Fin width → K) →ₗ[K] (Fin width → K) where
  toFun left :=
    { toFun := fun right i => ∑ p : Fin width × Fin width,
        tables.binary tag choice i p.1 p.2 * (left p.1 * right p.2)
      map_add' := by
        intro a b
        funext i
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro scalar right
        funext i
        simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _
        ring }
  map_add' := by
    intro a b
    apply LinearMap.ext
    intro right
    funext i
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply,
      add_mul, mul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro scalar left
    apply LinearMap.ext
    intro right
    funext i
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply,
      RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    ring

/-- The binary record map is the bilinear map given by the binary table. -/
@[simp] theorem binaryMap_apply (tag : Binary) (choice : Local)
    (left right : Fin width → K) (i : Fin width) :
    tables.binaryMap tag choice left right i = ∑ p : Fin width × Fin width,
      tables.binary tag choice i p.1 p.2 * (left p.1 * right p.2) := rfl

end FixedRecordTables

/-- Fixed-table record trees: leaf, unary and binary nodes, each with a tag and a list of local
    choices. -/
inductive FixedRecordTree (Local Leaf Unary Binary : Type) where
  | leaf (tag : Leaf) (choices : List Local)
  | unary (tag : Unary) (choices : List Local) (child : FixedRecordTree Local Leaf Unary Binary)
  | binary (tag : Binary) (choices : List Local) (left right : FixedRecordTree Local Leaf Unary Binary)

/-- One physically framed instruction per node, in postorder. -/
abbrev FixedRecordInstruction (Local Leaf Unary Binary : Type) :=
  (Leaf × List Local) ⊕ ((Unary × List Local) ⊕ (Binary × List Local))

namespace FixedRecordTree

variable {K Local Leaf Unary Binary : Type} [Field K] {width : ℕ}

/-- The number of nodes of a record tree. -/
def nodeCount : FixedRecordTree Local Leaf Unary Binary → ℕ
  | .leaf .. => 1
  | .unary _ _ child => child.nodeCount + 1
  | .binary _ _ left right => left.nodeCount + right.nodeCount + 1

/-- A unary contraction may be multiplied by a dummy scalar one, charged
as an additional leaf in its coordinate height proof. -/
def heightCost : FixedRecordTree Local Leaf Unary Binary → ℕ
  | .leaf .. => 1
  | .unary _ _ child => child.heightCost + 2
  | .binary _ _ left right => left.heightCost + right.heightCost + 1

/-- The height cost of a fixed record tree is at most twice its node count. -/
theorem heightCost_le (tree : FixedRecordTree Local Leaf Unary Binary) :
    tree.heightCost ≤ 2 * tree.nodeCount := by
  induction tree with
  | leaf tag choices => simp [nodeCount, heightCost]
  | unary tag choices child ih => simp only [nodeCount, heightCost]; omega
  | binary tag choices left right ihLeft ihRight => simp only [nodeCount, heightCost]; omega

/-- The postorder instruction list of a record tree. -/
def postorder : FixedRecordTree Local Leaf Unary Binary → List (FixedRecordInstruction Local Leaf Unary Binary)
  | .leaf tag choices => [.inl (tag, choices)]
  | .unary tag choices child => child.postorder ++ [.inr (.inl (tag, choices))]
  | .binary tag choices left right => left.postorder ++ right.postorder ++ [.inr (.inr (tag, choices))]

/-- The postorder of a fixed record tree has one entry per node. -/
@[simp] theorem postorder_length (tree : FixedRecordTree Local Leaf Unary Binary) :
    tree.postorder.length = tree.nodeCount := by
  induction tree <;> simp_all [postorder, nodeCount, Nat.add_assoc]

/-- The assignments of the child subtrees and of the current node are independent. -/
def Completion : FixedRecordTree Local Leaf Unary Binary → Type
  | .leaf _ choices => {u : Local // u ∈ choices}
  | .unary _ choices child => {u : Local // u ∈ choices} × child.Completion
  | .binary _ choices left right => {u : Local // u ∈ choices} × left.Completion × right.Completion

/-- The word of local choices of a completion, in preorder: the choice at a node comes before the
    choices of its children. -/
def completionWord : (tree : FixedRecordTree Local Leaf Unary Binary) → tree.Completion → List Local
  | .leaf _ _, assignment => [assignment.val]
  | .unary _ _ child, assignment => assignment.1.val :: child.completionWord assignment.2
  | .binary _ _ left right, assignment =>
      preorderCompletionWord assignment.1.val (left.completionWord assignment.2.1)
        (right.completionWord assignment.2.2)

/-- The completion word has one letter per node. -/
@[simp] theorem completionWord_length (tree : FixedRecordTree Local Leaf Unary Binary)
    (assignment : tree.Completion) : (tree.completionWord assignment).length = tree.nodeCount := by
  induction tree with
  | leaf tag choices => rfl
  | unary tag choices child ih => simp [completionWord, nodeCount, ih]
  | binary tag choices left right ihLeft ihRight =>
      simp [completionWord, preorderCompletionWord, nodeCount, ihLeft, ihRight]

/-- The original subtree message at one individual completion of its corners. -/
def message (tables : FixedRecordTables K Local Leaf Unary Binary width) :
    (tree : FixedRecordTree Local Leaf Unary Binary) → tree.Completion → Fin width → K
  | .leaf tag _, assignment => tables.leaf tag assignment.val
  | .unary tag _ child, assignment => tables.unaryMap tag assignment.1.val
      (child.message tables assignment.2)
  | .binary tag _ left right, assignment => tables.binaryMap tag assignment.1.val
      (left.message tables assignment.2.1) (right.message tables assignment.2.2)

end FixedRecordTree

end SymPlGH.Record
