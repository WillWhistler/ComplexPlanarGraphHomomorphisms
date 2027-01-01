module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitInvFaces
public import SymPlGH.Paper.Section14RecordMoveM2InvChain

/-!
# The unshaded bigon on records: the items of a rotated content (proof of Lemma 14.23, `Boxes`)

The content of a face rotated across the string `Q` of a node `p` (`Record.rotFace`), when the items of the content
start with items `T₁` spelling `Q^∨` and its map has the same target items: the five new nodes have their items, which
spell their values (`rotFace_typed`): the two sides of the rotation the wire carried across `Q` and `p`, and `p` and
the wire (the transports of the kit read in the orientation of their items, `rotInv = true`); the snake of the map
the target items `T₂ T₁`; the rotated content the target items `T₂ T₁`. They typecheck at their composites.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

theorem itemsWord_map_wire (ws : WordProgram) (w : Word) : itemsWord ws (w.map Item.wire) = w := by
  induction w with
  | nil => rfl
  | cons a w ih => simp only [List.map_cons, itemsWord, List.flatMap_cons, Item.word] at ih ⊢; rw [ih]; rfl

theorem wires_word_ne (ws : WordProgram) (w : Word) : ∀ it ∈ w.map Item.wire, it.word ws ≠ [] := by
  intro it hit
  obtain ⟨a, -, rfl⟩ := List.mem_map.mp hit
  simp [Item.word]

/-- The items and the values of a record depend on its program and expressions only. -/
theorem exprLegs_eq_of (K : RecordKit) {r r' : Record} (hp : r'.program = r.program) (he : r'.exprs = r.exprs)
    (i : ℕ) : r'.exprLegs K i = r.exprLegs K i := by
  simp only [Record.exprLegs, hp, he]

section Rot

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **The items of a side of a rotation** across the string of the node `p`: the wire carried across it, then `p`; and
`p`, then the wire. -/
theorem rotSide_legs' (ops : KitFormOps K Kt letters bank Gen) (hrot : ops.rotInv = true) (ws : WordProgram)
    (env : ℕ → Option (List Item × List Item)) {s : Bool} {p : ℕ} {o : Option ℕ} (ho : OptBank bank s o)
    (hpon : MagicBlocks.OnWord letters (ws.word p)) :
    (rotSideNode ops s (ws.word p) p o).legs K ws env =
      some ((optWire K (o.map (ops.rotWire s (ws.word p)))).map Item.wire ++ [Item.node p false],
        Item.node p false :: (optWire K o).map Item.wire) := by
  cases o with
  | none => rfl
  | some b =>
    have hb : bank s b := ho b rfl
    show (ENode.transport p (ops.rotWire s (ws.word p) b) ops.rotInv).legs K ws env = _
    simp only [ENode.legs]
    rw [ops.rot_src s _ b hb hpon, ops.rot_tgt s _ b hb hpon, hrot]
    simp [kitItems, optWire]

end Rot

end SymPlGH.Paper.Section14Record
