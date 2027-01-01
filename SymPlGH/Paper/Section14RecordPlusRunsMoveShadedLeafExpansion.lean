module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeExpansion
public import SymPlGH.Paper.Section14RecordMoveShadedLeafDetached
public import SymPlGH.Paper.Section14RecordMoveShadedLeafFields

/-!
# The expansions of the contents written by the shaded doubled leaf, step by step (Lemma 14.23, Lemma 14.40)

In a well-typed record `R` that extends the record after a step of the shaded doubled leaf, the expansion with markers
of the node that the step writes is that of the node it acts on, through the step:

* a rotation by the letters of one item (`slRotItem`) rotates it (`PlusCatalogue.rotE`) by the ports of the items cut
  after those letters (`slRotItem_plusAt`), and so, one after the other, does a rotation by the letters of a list
  of items (`slRotItems_plusAt`);
* a closing (`closeStep`) composes it with the cap of the pairing of the string of the node and its dual
  (`PlusCatalogue.capStepM`, `closeStep_plusAt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) {Kt : OpenKit} {letters : List ℕ}
  {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- The node at the address `|r.exprs| + |a|` of `r.pushExprs (a ++ e :: b)`. -/
theorem pushExprs_getElem?_mid (r : Record) (a : List ENode) (e : ENode) (b : List ENode) :
    (r.pushExprs (a ++ e :: b)).exprs[r.exprs.length + a.length]? = some e := by
  rw [slPushExprs_exprs, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_right (le_refl _), Nat.sub_self]
  rfl

theorem pushExprs_extends_sl (r : Record) (es : List ENode) : r.Extends (r.pushExprs es) :=
  ⟨⟨[], by rw [Record.pushExprs_program, List.append_nil]⟩, ⟨es, slPushExprs_exprs r es⟩⟩

theorem program_extends (r : Record) (more : WordProgram) : r.Extends { r with program := r.program ++ more } :=
  ⟨⟨more, rfl⟩, ⟨[], by simp⟩⟩

/-! ## Rotations -/

/-- **The node of a rotation by one item and its argument**: the record after the step extends the record before
it, the new node is the rotation of the old one by the letters of the near node of the item, after it. -/
theorem slRotItem_node_grow (ops : KitFormOps K Kt letters bank Gen) (x : ℕ × Bool) {rf : Record × BVForm}
    (hc : rf.2.node < rf.1.exprs.length) :
    rf.1.Extends (slRotItem ops x rf).1 ∧ rf.2.node < (slRotItem ops x rf).2.node ∧
      (slRotItem ops x rf).1.exprs[(slRotItem ops x rf).2.node]? =
        some (.rotate rf.2.node ((slNearNode rf.1.program x.1 x.2).2.word
          (slNearNode rf.1.program x.1 x.2).1).length) := by
  obtain ⟨more, hm⟩ := slNearNode_grow rf.1.program x.1 x.2
  set r₁ : Record := { rf.1 with program := (slNearNode rf.1.program x.1 x.2).2 } with hr₁
  have e₁ : rotateNodes ops r₁ rf.2 (slNearNode rf.1.program x.1 x.2).1
      (r₁.program.word (slNearNode rf.1.program x.1 x.2).1).length =
      [rotSideNode ops true (r₁.program.word (slNearNode rf.1.program x.1 x.2).1) _ rf.2.right,
        rotSideNode ops false (r₁.program.word (slNearNode rf.1.program x.1 x.2).1) _ rf.2.left,
        .rotMap r₁.exprs.length (r₁.exprs.length + 1) rf.2.map _,
        .scalar (ops.rotConst rf.2.right rf.2.left (r₁.program.word (slNearNode rf.1.program x.1 x.2).1))
          (r₁.exprs.length + 2)] ++
        .rotate rf.2.node (r₁.program.word (slNearNode rf.1.program x.1 x.2).1).length :: [] := rfl
  refine ⟨?_, ?_, ?_⟩
  · unfold slRotItem
    exact ⟨⟨more, by rw [Record.pushExprs_program]; exact hm⟩, ⟨_, slPushExprs_exprs _ _⟩⟩
  · show rf.2.node < r₁.exprs.length + 4
    have : r₁.exprs.length = rf.1.exprs.length := rfl
    omega
  · show (r₁.pushExprs (rotateNodes ops r₁ rf.2 (slNearNode rf.1.program x.1 x.2).1
      (r₁.program.word (slNearNode rf.1.program x.1 x.2).1).length)).exprs[r₁.exprs.length + 4]? = _
    rw [e₁]
    exact pushExprs_getElem?_mid r₁ _ _ []

end SymPlGH.Paper.Section14Record
