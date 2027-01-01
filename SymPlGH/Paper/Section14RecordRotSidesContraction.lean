module

public import SymPlGH.Paper.Section14RecordMoveM2InvRotStage
public import SymPlGH.Paper.Section14RecordMoveShadedLeafOp
public import SymPlGH.Paper.Section14RecordRotSidesFaces

/-!
# The sides of the maps of the rotations at the contraction and the shaded leaf (Lemmas 14.8 and 14.9 on records)

The rotation of the content of the white face around `z` at the contraction (`m2RotStage`) turns it across the new
node of the program for the dual of the string of the items read first, by the length of the string of that node; it
keeps the sides of the maps of the rotations (`m2RotStage_rotSides`). At the shaded leaf, the rotation of a node with
its form by one item (`slRotItem`) turns it across the node of the item, or across its dual written first, by the
length of the string of that node; it keeps the sides (`slRotItem_rotSides`), and so do the rotations by a list of
items (`slRotItems_rotSides`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-! ## The contraction -/

/-- **The rotation of the contraction keeps the sides of the maps of the rotations** (Lemma 14.8 on records), at a
record of the run. -/
theorem m2RotStage_rotSides (ops : KitFormOps K Kt letters bank Gen) (hinv : ops.rotInv = true) {r : Record}
    (hI : RunInv K r) (h : r.RotSides) (d : ℕ) : (m2RotStage ops r d).RotSides := by
  cases hw : r.m2Wrap d
  · have e : m2RotStage ops r d = r := by simp [m2RotStage, hw]
    rw [e]; exact h
  have hitems_lt : ∀ x ∈ r.m2RotItems d, x.1 < r.program.length := by
    intro x hx
    rw [m2RotItems_eq, List.mem_map] at hx
    obtain ⟨it, hit, rfl⟩ := hx
    have hm := m2White_mem hw
    have hit' : it ∈ r.allItems := by
      have : it ∈ Record.faceReading (r.m2White d) := by rw [m2White_reading]; exact List.mem_append_left _ hit
      unfold Record.faceReading at this
      exact List.mem_flatMap.mpr ⟨_, hm, (List.reverse_perm _).flatten.subset this⟩
    obtain ⟨t, ht, hit''⟩ := List.mem_flatMap.mp (hI.itemsOfTrees it hit')
    exact RTree.node_lt_of_ritems_m2r t (hI.treesBelow t ht) it hit''
  obtain ⟨-, ⟨more, hmore⟩, hp, -⟩ := m2RotDual_spec (d := d) hI.backward (m2RotItems_ne hw) hitems_lt
  have hr₁ : m2RotStage ops r d = ({ r with program := (r.m2RotDual d).2 } : Record).rotFace ops (r.m2WhiteIdx d)
      (r.m2RotDual d).1 (((r.m2RotDual d).2.word (r.m2RotDual d).1).length) := by
    simp only [m2RotStage, hw, ↓reduceIte]
  rw [hr₁]
  have hs : ({ r with program := (r.m2RotDual d).2 } : Record).RotSides :=
    rotSides_extend h (more := more) hmore (new := []) (by simp) fun idx _ _ _ _ he => by simp at he
  exact Record.rotFace_rotSides ops hinv hs _ hp rfl

/-! ## The shaded leaf -/

theorem slNearNode_spec (ws : WordProgram) (p : ℕ) (inv : Bool) (hp : p < ws.length) :
    (∃ more, (slNearNode ws p inv).2 = ws ++ more) ∧ (slNearNode ws p inv).1 < (slNearNode ws p inv).2.length := by
  unfold slNearNode
  split
  · exact ⟨⟨[], by simp⟩, hp⟩
  · exact ⟨⟨_, rfl⟩, by simp⟩

/-- **The rotation of a node with its form by one item keeps the sides of the maps of the rotations** (Lemma 14.9(b)
on records), when the node of the item is a node of the program. -/
theorem slRotItem_rotSides (ops : KitFormOps K Kt letters bank Gen) (hinv : ops.rotInv = true) (x : ℕ × Bool)
    {rf : Record × BVForm} (h : rf.1.RotSides) (hx : x.1 < rf.1.program.length) :
    (slRotItem ops x rf).1.RotSides ∧ ∃ more, (slRotItem ops x rf).1.program = rf.1.program ++ more := by
  obtain ⟨⟨more, hmore⟩, hq⟩ := slNearNode_spec rf.1.program x.1 x.2 hx
  have hs : ({ rf.1 with program := (slNearNode rf.1.program x.1 x.2).2 } : Record).RotSides :=
    rotSides_extend h (more := more) hmore (new := []) (by simp) fun idx _ _ _ _ he => by simp at he
  refine ⟨rotateNodes_rotSides ops hinv hs rf.2 _ _ hq rfl, more, ?_⟩
  show (Record.pushExprs _ _).program = _
  rw [Record.pushExprs_program]; exact hmore

/-- **The rotations of a node with its form by a list of items keep the sides of the maps of the rotations**, when
the nodes of the items are nodes of the program. -/
theorem slRotItems_rotSides (ops : KitFormOps K Kt letters bank Gen) (hinv : ops.rotInv = true) :
    ∀ (xs : List (ℕ × Bool)) {rf : Record × BVForm}, rf.1.RotSides → (∀ x ∈ xs, x.1 < rf.1.program.length) →
      (slRotItems ops xs rf).1.RotSides ∧ ∃ more, (slRotItems ops xs rf).1.program = rf.1.program ++ more
  | [], _, h, _ => ⟨h, [], by simp [slRotItems]⟩
  | x :: xs, rf, h, hxs => by
    obtain ⟨h₀, m₁, h₁⟩ := slRotItem_rotSides ops hinv x h (hxs x List.mem_cons_self)
    have ih := slRotItems_rotSides ops hinv xs (rf := slRotItem ops x rf) h₀ fun y hy => by
        rw [h₁, List.length_append]; have := hxs y (List.mem_cons_of_mem _ hy); omega
    obtain ⟨m₂, h₂⟩ := ih.2
    exact ⟨ih.1, m₁ ++ m₂, by rw [slRotItems, h₂, h₁, List.append_assoc]⟩

end SymPlGH.Paper.Section14Record
