module

public import SymPlGH.Paper.Section14CompositeNodes
public import SymPlGH.Paper.Section14RecordPlusCloseNode

/-!
# The words paired in closing, turning and the map of a rotated form

The wire condition gives old names for every flattened word. For turns the
typing of the record certifies the split items. The test in the rotated
form already certifies all items on the paired side.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- The pairing in a closing has old names, even without a bound on `p`. -/
theorem p36_old_close (hwo : Cat.WiresOld) (p : ℕ) :
    ∀ a ∈ Cat.flatW (ws.word p), a.1 ∈ Cat.oldNames := by
  intro a ha
  obtain ⟨b, _, hab⟩ := List.mem_flatMap.mp ha
  exact hwo b a hab

/-- The paired dual word of any list of items of the program has old names. -/
theorem p36_old_dual_items (hwo : Cat.WiresOld) (l : List Item) (hl : ∀ it ∈ l, it.InProgram ws) :
    ∀ a ∈ WordNode.dualWord (Cat.pws ws (Cat.ports ws l)), a.1 ∈ Cat.oldNames := by
  have hold : Cat.OldWords ws := fun p _ => p36_old_close Cat ws hwo p
  intro a ha
  simp only [WordNode.dualWord, List.mem_map, List.mem_reverse] at ha
  obtain ⟨b, hb, rfl⟩ := ha
  obtain ⟨p, hp, hbp⟩ := List.mem_flatMap.mp hb
  exact (PlusCatalogue.portOK_itemPorts hold hwo l hl p hp).2 b hbp

/-- The turn in `nodeParts` pairs the dual of the initial segment of the target. -/
theorem p36_old_turn (hwo : Cat.WiresOld) {K : RecordKit} {r : Record} (hwt : r.WellTyped K)
    {a k : ℕ} {c : List Item × List Item}
    (hc : (r.exprLegs K a).bind (fun la => splitItems r.program k la.2) = some c) :
    ∀ b ∈ WordNode.dualWord (discLetters Cat r.program c.1), b.1 ∈ Cat.oldNames := by
  obtain ⟨la, hla, hs⟩ := Option.bind_eq_some_iff.mp hc
  apply p36_old_dual_items Cat r.program hwo c.1
  intro it hit
  apply Record.exprLegs_inProgram K r hwt a la hla it
  rw [(splitItems_spec r.program k la.2 c hs).1]
  exact List.mem_append_right _ (List.mem_append_left _ hit)

/-- The item test in `rotMapDisc_eq_some` certifies the word paired by `rotDisc`. -/
theorem p36_old_rotDisc (hwo : Cat.WiresOld) (c₁ : List Item) (hall : c₁.all (itemIsNode ws) = true) :
    ∀ a ∈ WordNode.dualWord (Cat.pws ws (Cat.ports ws c₁)), a.1 ∈ Cat.oldNames := by
  apply p36_old_dual_items Cat ws hwo c₁
  intro it hit
  have h := List.all_eq_true.mp hall it hit
  cases it with
  | node i b => simpa [itemIsNode, Item.InProgram] using h
  | wire a => contradiction


end SymPlGH.Paper.Section14Composite
