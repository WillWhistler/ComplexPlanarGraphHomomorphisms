module

public import SymPlGH.Problem.Record.RecordFixedTree

/-!
# Nodewise choice restrictions for a fixed-table record tree

The mask has one list of permitted symbols per node. Intersecting with the
original lists keeps their order and multiplicities. The restricted tree's
completions lift to the original tree with their words and messages intact.
-/

@[expose] public section

namespace SymPlGH.Record

variable {Local Leaf Unary Binary : Type}

/-- The choices that are allowed, in their original order. -/
def maskLocalChoices [DecidableEq Local] (choices allowed : List Local) : List Local :=
  choices.filter (fun choice => decide (choice ∈ allowed))

/-- A masked choice is a choice that is allowed. -/
@[simp] theorem mem_maskLocalChoices [DecidableEq Local] {choice : Local} {choices allowed : List Local} :
    choice ∈ maskLocalChoices choices allowed ↔ choice ∈ choices ∧ choice ∈ allowed := by
  simp [maskLocalChoices]

namespace FixedRecordTree

/-- A choice mask on a record tree: a list of allowed local choices at each node. -/
def ChoiceMask : FixedRecordTree Local Leaf Unary Binary → Type
  | .leaf .. => List Local
  | .unary _ _ child => List Local × child.ChoiceMask
  | .binary _ _ left right => List Local × left.ChoiceMask × right.ChoiceMask

/-- Erase the mask's typing into one physical row per node in postorder. -/
def maskPostorder : (tree : FixedRecordTree Local Leaf Unary Binary) → tree.ChoiceMask → List (List Local)
  | .leaf .., allowed => [allowed]
  | .unary _ _ child, mask => child.maskPostorder mask.2 ++ [mask.1]
  | .binary _ _ left right, mask =>
      left.maskPostorder mask.2.1 ++ right.maskPostorder mask.2.2 ++ [mask.1]

/-- The masked postorder has one entry per node. -/
@[simp] theorem maskPostorder_length (tree : FixedRecordTree Local Leaf Unary Binary) (mask : tree.ChoiceMask) :
    (tree.maskPostorder mask).length = tree.nodeCount := by
  induction tree with
  | leaf tag choices => rfl
  | unary tag choices child ih => simp [maskPostorder, nodeCount, ih]
  | binary tag choices left right ihLeft ihRight => simp [maskPostorder, nodeCount, ihLeft, ihRight, Nat.add_assoc]

/-- A completion of a record tree is allowed by a mask when the choice at each node is allowed
    there. -/
def MaskAllows : (tree : FixedRecordTree Local Leaf Unary Binary) → tree.ChoiceMask → tree.Completion → Prop
  | .leaf .., allowed, assignment => assignment.val ∈ (show List Local from allowed)
  | .unary _ _ child, mask, assignment =>
      assignment.1.val ∈ mask.1 ∧ child.MaskAllows mask.2 assignment.2
  | .binary _ _ left right, mask, assignment =>
      assignment.1.val ∈ mask.1 ∧ left.MaskAllows mask.2.1 assignment.2.1 ∧
        right.MaskAllows mask.2.2 assignment.2.2

variable [DecidableEq Local]

/-- The record tree with the choices at each node restricted to those allowed by the mask. -/
def restrictChoices : (tree : FixedRecordTree Local Leaf Unary Binary) → tree.ChoiceMask →
    FixedRecordTree Local Leaf Unary Binary
  | .leaf tag choices, allowed => .leaf tag (maskLocalChoices choices allowed)
  | .unary tag choices child, mask =>
      .unary tag (maskLocalChoices choices mask.1) (child.restrictChoices mask.2)
  | .binary tag choices left right, mask =>
      .binary tag (maskLocalChoices choices mask.1)
        (left.restrictChoices mask.2.1) (right.restrictChoices mask.2.2)

/-- A surviving witness is an original completion that satisfies every mask row. -/
def liftMaskedCompletion : (tree : FixedRecordTree Local Leaf Unary Binary) → (mask : tree.ChoiceMask) →
    (tree.restrictChoices mask).Completion → {a : tree.Completion // tree.MaskAllows mask a}
  | .leaf _ choices, mask, a =>
      let keep := mem_maskLocalChoices.mp (show a.val ∈ maskLocalChoices choices mask from a.property)
      ⟨⟨a.val, keep.1⟩, keep.2⟩
  | .unary _ choices child, mask, a =>
      let keep := mem_maskLocalChoices.mp (show a.1.val ∈ maskLocalChoices choices mask.1 from a.1.property)
      let below := child.liftMaskedCompletion mask.2 a.2
      ⟨(⟨a.1.val, keep.1⟩, below.val), keep.2, below.property⟩
  | .binary _ choices left right, mask, a =>
      let keep := mem_maskLocalChoices.mp (show a.1.val ∈ maskLocalChoices choices mask.1 from a.1.property)
      let first := left.liftMaskedCompletion mask.2.1 a.2.1
      let second := right.liftMaskedCompletion mask.2.2 a.2.2
      ⟨(⟨a.1.val, keep.1⟩, first.val, second.val), keep.2, first.property, second.property⟩

/-- Every original completion allowed by the mask is in the restricted tree. -/
def restrictCompletion : (tree : FixedRecordTree Local Leaf Unary Binary) → (mask : tree.ChoiceMask) →
    (a : tree.Completion) → tree.MaskAllows mask a → (tree.restrictChoices mask).Completion
  | .leaf _ _, _, a, ha => ⟨a.val, mem_maskLocalChoices.mpr ⟨a.property, ha⟩⟩
  | .unary _ _ child, mask, a, ha =>
      (⟨a.1.val, mem_maskLocalChoices.mpr ⟨a.1.property, ha.1⟩⟩,
        child.restrictCompletion mask.2 a.2 ha.2)
  | .binary _ _ left right, mask, a, ha =>
      (⟨a.1.val, mem_maskLocalChoices.mpr ⟨a.1.property, ha.1⟩⟩,
        left.restrictCompletion mask.2.1 a.2.1 ha.2.1, right.restrictCompletion mask.2.2 a.2.2 ha.2.2)

/-- Restricting a completion allowed by a choice mask and lifting it back returns the original
    completion. -/
@[simp] theorem liftMaskedCompletion_restrict (tree : FixedRecordTree Local Leaf Unary Binary)
    (mask : tree.ChoiceMask) (a : tree.Completion) (allowed : tree.MaskAllows mask a) :
    (tree.liftMaskedCompletion mask (tree.restrictCompletion mask a allowed)).val = a := by
  induction tree with
  | leaf tag choices => rfl
  | unary tag choices child ih =>
      exact Prod.ext rfl (ih mask.2 a.2 allowed.2)
  | binary tag choices left right ihLeft ihRight =>
      exact Prod.ext rfl (Prod.ext (ihLeft mask.2.1 a.2.1 allowed.2.1) (ihRight mask.2.2 a.2.2 allowed.2.2))

/-- Lifting a completion of the masked tree keeps its completion word. -/
theorem completionWord_liftMasked (tree : FixedRecordTree Local Leaf Unary Binary)
    (mask : tree.ChoiceMask) (a : (tree.restrictChoices mask).Completion) :
    tree.completionWord (tree.liftMaskedCompletion mask a).val = (tree.restrictChoices mask).completionWord a := by
  induction tree <;> simp_all [liftMaskedCompletion, restrictChoices, completionWord]

/-- Lifting a completion of the masked tree keeps its message. -/
theorem message_liftMasked {K : Type} [Field K] {width : ℕ}
    (tables : FixedRecordTables K Local Leaf Unary Binary width) (tree : FixedRecordTree Local Leaf Unary Binary)
    (mask : tree.ChoiceMask) (a : (tree.restrictChoices mask).Completion) :
    tree.message tables (tree.liftMaskedCompletion mask a).val = (tree.restrictChoices mask).message tables a := by
  induction tree <;> simp_all [liftMaskedCompletion, restrictChoices, message]

end FixedRecordTree

end SymPlGH.Record
