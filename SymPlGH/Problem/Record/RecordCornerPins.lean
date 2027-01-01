module

public import SymPlGH.Problem.Record.RecordChoiceMask
public import SymPlGH.Problem.Record.RecordEntryProgram

/-!
# Sparse corner pins on a fixed-table record tree

Each pin names a postorder node and a local slot. A fixed decoder gives
the value at that slot for one stencil and choice. The permitted node
choices are precisely those satisfying every pin at that node.
-/

@[expose] public section

namespace SymPlGH.Record

variable {Local Leaf Unary Binary D : Type} {slots : ℕ}

/-- The postorder node, local slot and required value. -/
abbrev CornerPin (D : Type) := ℕ × (ℕ × D)

/-- The stencil tag and local choice of an entry instruction. -/
def FixedRecordEntryInstruction.tagChoice : FixedRecordEntryInstruction Local Leaf Unary Binary →
    RecordStencilTag Leaf Unary Binary × Local
  | .inl (tag, choice) => (.inl tag, choice)
  | .inr (.inl (tag, choice)) => (.inr (.inl tag), choice)
  | .inr (.inr (tag, choice)) => (.inr (.inr tag), choice)

variable (decode : RecordStencilTag Leaf Unary Binary → Local → Fin slots → Option D)

/-- The finite list of existing slot-value pairs for this local choice. -/
def cornerValueTable (tag : RecordStencilTag Leaf Unary Binary) (choice : Local) : List (ℕ × D) :=
  (List.finRange slots).filterMap fun slot =>
    (decode tag choice slot).map fun value => (slot.val, value)

/-- A slot and value occur in the corner value table exactly when that slot decodes to that value. -/
theorem mem_cornerValueTable (tag : RecordStencilTag Leaf Unary Binary) (choice : Local)
    (slot : ℕ) (value : D) : (slot, value) ∈ cornerValueTable decode tag choice ↔
      ∃ i : Fin slots, i.val = slot ∧ decode tag choice i = some value := by
  simp only [cornerValueTable, List.mem_filterMap, List.mem_finRange, true_and, Option.map_eq_some_iff]
  constructor
  · rintro ⟨i, x, hread, heq⟩
    cases heq
    exact ⟨i, rfl, hread⟩
  · rintro ⟨i, rfl, hread⟩
    exact ⟨i, value, hread, rfl⟩

/-- Whether every corner pin addresses a node below the node count. -/
def cornerPinsInRange (nodeCount : ℕ) (pins : List (CornerPin D)) : Bool :=
  pins.all fun p => decide (p.1 < nodeCount)

/-- The pins are in range exactly when every pin node is below the node count. -/
theorem cornerPinsInRange_eq_true_iff (nodeCount : ℕ) (pins : List (CornerPin D)) :
    cornerPinsInRange nodeCount pins = true ↔ ∀ p ∈ pins, p.1 < nodeCount := by
  simp [cornerPinsInRange, List.all_eq_true]

section LocalChoices

variable [DecidableEq D]

/-- Whether a local choice at a node agrees with every corner pin at that node. -/
def choiceSatisfiesCornerPins (pins : List (CornerPin D)) (node : ℕ)
    (tag : RecordStencilTag Leaf Unary Binary) (choice : Local) : Bool :=
  pins.all fun p => if p.1 = node then decide (p.2 ∈ cornerValueTable decode tag choice) else true

/-- A choice satisfies the pins exactly when every pin at its node lies in its value table. -/
theorem choiceSatisfiesCornerPins_eq_true_iff (pins : List (CornerPin D)) (node : ℕ)
    (tag : RecordStencilTag Leaf Unary Binary) (choice : Local) :
    choiceSatisfiesCornerPins decode pins node tag choice = true ↔
      ∀ p ∈ pins, p.1 = node → p.2 ∈ cornerValueTable decode tag choice := by
  rw [choiceSatisfiesCornerPins, List.all_eq_true]
  constructor
  · intro h p hp hnode
    simpa [hnode] using h p hp
  · intro h p hp
    by_cases hnode : p.1 = node
    · simp [hnode, h p hp hnode]
    · simp [hnode]

variable [Fintype Local]

/-- The local choices at a node that satisfy the corner pins. -/
noncomputable def cornerChoices (pins : List (CornerPin D)) (node : ℕ)
    (tag : RecordStencilTag Leaf Unary Binary) : List Local :=
  (Finset.univ : Finset Local).toList.filter (choiceSatisfiesCornerPins decode pins node tag)

/-- A choice is a corner choice exactly when every pin at its node lies in its value table. -/
theorem mem_cornerChoices (pins : List (CornerPin D)) (node : ℕ)
    (tag : RecordStencilTag Leaf Unary Binary) (choice : Local) :
    choice ∈ cornerChoices decode pins node tag ↔
      ∀ p ∈ pins, p.1 = node → p.2 ∈ cornerValueTable decode tag choice := by
  simp [cornerChoices, choiceSatisfiesCornerPins_eq_true_iff]

end LocalChoices

namespace FixedRecordTree

def numberedChoiceMask (choose : ℕ → RecordStencilTag Leaf Unary Binary → List Local)
    (start : ℕ) : (tree : FixedRecordTree Local Leaf Unary Binary) → tree.ChoiceMask
  | .leaf tag _ => choose start (.inl tag)
  | .unary tag _ child =>
      (choose (start + child.nodeCount) (.inr (.inl tag)), numberedChoiceMask choose start child)
  | .binary tag _ left right =>
      (choose (start + left.nodeCount + right.nodeCount) (.inr (.inr tag)),
        numberedChoiceMask choose start left, numberedChoiceMask choose (start + left.nodeCount) right)

private theorem numberedChoiceMask_postorder (choose : ℕ → RecordStencilTag Leaf Unary Binary → List Local)
    (start : ℕ) (tree : FixedRecordTree Local Leaf Unary Binary) :
    tree.maskPostorder (numberedChoiceMask choose start tree) =
      tree.postorder.mapIdx (fun i token => choose (start + i) (splitRecordInstruction token).1) := by
  induction tree generalizing start with
  | leaf tag choices => simp [numberedChoiceMask, maskPostorder, postorder, splitRecordInstruction]
  | unary tag choices child ih =>
      simp [numberedChoiceMask, maskPostorder, postorder, splitRecordInstruction, ih]
  | binary tag choices left right ihLeft ihRight =>
      simp [numberedChoiceMask, maskPostorder, postorder, List.mapIdx_append, splitRecordInstruction,
        ihLeft, ihRight, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

private def AllNumbered {A : Type} (start : ℕ) (entries : List A) (p : ℕ → A → Prop) : Prop :=
  ∀ i (inside : i < entries.length), p (start + i) entries[i]

private theorem allNumbered_append {A : Type} (start : ℕ) (left right : List A) (p : ℕ → A → Prop) :
    AllNumbered start (left ++ right) p ↔
      AllNumbered start left p ∧ AllNumbered (start + left.length) right p := by
  constructor
  · intro h
    constructor
    · intro i hi
      have read := h i (by simp; omega)
      rwa [List.getElem_append_left hi] at read
    · intro i hi
      have read := h (left.length + i) (by simp; omega)
      rw [List.getElem_append_right (by omega)] at read
      simpa [Nat.add_assoc] using read
  · rintro ⟨hl, hr⟩ i hi
    by_cases inside : i < left.length
    · simpa only [List.getElem_append_left inside] using hl i inside
    · have lower : left.length ≤ i := by omega
      have upper : i - left.length < right.length := by
        simp only [List.length_append] at hi
        omega
      have read := hr (i - left.length) upper
      rw [Nat.add_assoc, Nat.add_sub_of_le lower] at read
      simpa only [List.getElem_append_right lower] using read

private theorem allNumbered_singleton {A : Type} (start : ℕ) (entry : A) (p : ℕ → A → Prop) :
    AllNumbered start [entry] p ↔ p start entry := by
  constructor
  · intro h
    exact h 0 (by simp)
  · intro h i hi
    have : i = 0 := by simpa using hi
    subst i
    exact h

private theorem maskAllows_numberedChoiceMask (choose : ℕ → RecordStencilTag Leaf Unary Binary → List Local)
    (start : ℕ) (tree : FixedRecordTree Local Leaf Unary Binary) (a : tree.Completion) :
    tree.MaskAllows (numberedChoiceMask choose start tree) a ↔
      AllNumbered start (tree.entryPostorder a) (fun i entry =>
        entry.tagChoice.2 ∈ choose i entry.tagChoice.1) := by
  induction tree generalizing start with
  | leaf tag choices =>
      simp [MaskAllows, numberedChoiceMask, entryPostorder, allNumbered_singleton,
        FixedRecordEntryInstruction.tagChoice]
  | unary tag choices child ih =>
      simp [MaskAllows, numberedChoiceMask, entryPostorder, allNumbered_append, allNumbered_singleton,
        FixedRecordEntryInstruction.tagChoice, ih, and_comm]
  | binary tag choices left right ihLeft ihRight =>
      simp [MaskAllows, numberedChoiceMask, entryPostorder, allNumbered_append, allNumbered_singleton,
        FixedRecordEntryInstruction.tagChoice, ihLeft, ihRight, Nat.add_assoc, and_left_comm, and_comm]

/-- Every requested address reads the given value in the original completion. -/
def SatisfiesCornerPins (tree : FixedRecordTree Local Leaf Unary Binary)
    (a : tree.Completion) (pins : List (CornerPin D)) : Prop :=
  ∀ p ∈ pins, ∃ entry, (tree.entryPostorder a)[p.1]? = some entry ∧
    p.2 ∈ cornerValueTable decode entry.tagChoice.1 entry.tagChoice.2

/-- Two pins that address the same slot of a satisfying completion have equal values. -/
theorem SatisfiesCornerPins.value_eq_at_same_slot {tree : FixedRecordTree Local Leaf Unary Binary}
    {a : tree.Completion} {pins : List (CornerPin D)} (satisfies : tree.SatisfiesCornerPins decode a pins)
    {node slot : ℕ} {first second : D} (firstPin : (node, (slot, first)) ∈ pins)
    (secondPin : (node, (slot, second)) ∈ pins) : first = second := by
  obtain ⟨e₁, where₁, value₁⟩ := satisfies _ firstPin
  obtain ⟨e₂, where₂, value₂⟩ := satisfies _ secondPin
  have sameEntry : e₁ = e₂ := Option.some.inj (where₁.symm.trans where₂)
  subst e₂
  obtain ⟨i, slot₁, read₁⟩ := (mem_cornerValueTable decode e₁.tagChoice.1 e₁.tagChoice.2 slot first).mp value₁
  obtain ⟨j, slot₂, read₂⟩ := (mem_cornerValueTable decode e₁.tagChoice.1 e₁.tagChoice.2 slot second).mp value₂
  rw [show i = j from Fin.ext (slot₁.trans slot₂.symm)] at read₁
  exact Option.some.inj (read₁.symm.trans read₂)

variable [DecidableEq D] [Fintype Local]

/-- An out-of-range node address leaves an empty permitted row at every node. -/
noncomputable def cornerPinMask (tree : FixedRecordTree Local Leaf Unary Binary)
    (pins : List (CornerPin D)) : tree.ChoiceMask :=
  numberedChoiceMask (fun node tag =>
    if cornerPinsInRange tree.nodeCount pins then cornerChoices decode pins node tag else []) 0 tree

/-- The postorder of the corner pin mask lists, at each node, the corner choices allowed by the
    pins, or nothing if some pin is out of range. -/
theorem cornerPinMask_postorder (tree : FixedRecordTree Local Leaf Unary Binary) (pins : List (CornerPin D)) :
    tree.maskPostorder (tree.cornerPinMask decode pins) =
      tree.postorder.mapIdx fun node token =>
        if cornerPinsInRange tree.nodeCount pins then
          cornerChoices decode pins node (splitRecordInstruction token).1 else [] := by
  unfold cornerPinMask
  rw [numberedChoiceMask_postorder]
  simp only [Nat.zero_add]

/-- The corner pin mask allows a completion exactly when it satisfies the pins. -/
theorem maskAllows_cornerPinMask_iff (tree : FixedRecordTree Local Leaf Unary Binary)
    (a : tree.Completion) (pins : List (CornerPin D)) :
    tree.MaskAllows (tree.cornerPinMask decode pins) a ↔ tree.SatisfiesCornerPins decode a pins := by
  rw [cornerPinMask, maskAllows_numberedChoiceMask]
  by_cases hvalid : cornerPinsInRange tree.nodeCount pins = true
  · have inside := (cornerPinsInRange_eq_true_iff tree.nodeCount pins).mp hvalid
    simp only [hvalid, ite_true, AllNumbered, Nat.zero_add, mem_cornerChoices, SatisfiesCornerPins]
    constructor
    · intro h p hp
      have hi : p.1 < (tree.entryPostorder a).length := by simpa using inside p hp
      exact ⟨(tree.entryPostorder a)[p.1], List.getElem?_eq_getElem hi, h p.1 hi p hp rfl⟩
    · intro h i hi p hp same
      obtain ⟨entry, read, member⟩ := h p hp
      rw [same, List.getElem?_eq_getElem hi, Option.some.injEq] at read
      rwa [read]
  · have noallowed : ¬ AllNumbered 0 (tree.entryPostorder a) (fun i entry =>
        entry.tagChoice.2 ∈ if cornerPinsInRange tree.nodeCount pins then
          cornerChoices decode pins i entry.tagChoice.1 else []) := by
      intro h
      have hasNode : 0 < (tree.entryPostorder a).length := by
        rw [entryPostorder_length]
        cases tree <;> simp [nodeCount]
      simpa [hvalid] using h 0 hasNode
    refine iff_of_false noallowed ?_
    intro h
    apply hvalid
    apply (cornerPinsInRange_eq_true_iff tree.nodeCount pins).mpr
    intro p hp
    obtain ⟨entry, read, _⟩ := h p hp
    simpa using (List.getElem?_eq_some_iff.mp read).choose

end FixedRecordTree

end SymPlGH.Record
