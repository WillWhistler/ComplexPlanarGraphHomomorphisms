module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitRec
public import SymPlGH.Paper.Section14RecordPlusRotSides
public import SymPlGH.Paper.Section14RecordEntranceFacesWords

/-!
# The sides of the maps of the rotations of a content (Section 14.10, 'The expansion of the closed diagram')

A rotation of the content of a face by the first `k` letters across the string of a node `p` of the program, with
`k` the length of that string, keeps the sides of the maps of the rotations (`Record.rotFace_rotSides`). So does the
rotation by an item (`Record.rotItemFace_rotSides`): across the string of the node of the item, the dual of that
string written as a new node, or a new leaf of the letter of a wire; and so does the rotation by a list of items, one
after the other (`Record.rotItems_rotSides`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-- **The sides of the maps of the rotations depend on the program and the expressions only.** -/
theorem Record.rotSides_congr {r r' : Record} (hp : r'.program = r.program) (he : r'.exprs = r.exprs)
    (h : r.RotSides) : r'.RotSides := by
  intro i tR tL j k hi
  rw [he] at hi
  obtain ⟨h1, h2⟩ := h i tR tL j k hi
  have side : ∀ {t : ℕ}, r.RotSide i k t → r'.RotSide i k t := by
    intro t hs
    obtain ⟨ht, p, hpl, hk, hq⟩ := hs
    exact ⟨ht, p, by rw [hp]; exact hpl, by rw [hp]; exact hk, by rw [he]; exact hq⟩
  exact ⟨side h1, side h2⟩

/-- **A node appended to the program keeps the sides of the maps of the rotations.** -/
theorem Record.pushWord_rotSides {r : Record} (h : r.RotSides) (n : WordNode ℕ ℕ) : (r.pushWord n).RotSides :=
  rotSides_extend h (more := [n]) rfl (new := []) (by simp [Record.pushWord]) fun idx _ _ _ _ he => by simp at he

/-- The string of a node appended to the program for the dual of an earlier node. -/
theorem word_push_dual (ws : WordProgram) {p : ℕ} (hp : p < ws.length) :
    (ws ++ [WordNode.dual p]).word ws.length = WordNode.dualWord (ws.word p) := by
  rw [efWord_dual (ws ++ [WordNode.dual p]) ws.length (by simp) p hp (by simp),
    WordProgram.word_append ws [WordNode.dual p] hp]

/-- The string of a leaf appended to the program. -/
theorem word_push_letter (ws : WordProgram) (a : ℕ) (b : Bool) :
    (ws ++ [WordNode.letter a b]).word ws.length = [(a, b)] :=
  efWord_letter (ws ++ [WordNode.letter a b]) ws.length (by simp) a b (by simp)

namespace Record

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

theorem program_rotFace (r : Record) (ops : KitFormOps K Kt letters bank Gen) (fi p k : ℕ) :
    (r.rotFace ops fi p k).program = r.program := by
  unfold Record.rotFace
  split
  · rfl
  · simp only [Record.setForm, Record.setContent, Record.pushExprs_program]

/-- **The rotation of a content keeps the sides of the maps of the rotations**, when it rotates by the length of the
string of a node of the program. -/
theorem rotFace_rotSides (ops : KitFormOps K Kt letters bank Gen) (hinv : ops.rotInv = true) {r : Record}
    (h : r.RotSides) (fi : ℕ) {p k : ℕ} (hpl : p < r.program.length) (hk : (r.program.word p).length = k) :
    (r.rotFace ops fi p k).RotSides := by
  unfold Record.rotFace
  split
  · exact h
  · next fm _ =>
    exact Record.rotSides_congr (r := r.pushExprs (rotateNodes ops r fm p k)) rfl rfl
      (rotateNodes_rotSides ops hinv h fm p k hpl hk)

theorem rotItemFace_program (r : Record) (ops : KitFormOps K Kt letters bank Gen) (fi : ℕ) (it : Item) :
    ∃ more, (r.rotItemFace ops fi it).program = r.program ++ more := by
  cases it with
  | node p b =>
    cases b
    · exact ⟨[.dual p], by simp only [Record.rotItemFace, program_rotFace]; rfl⟩
    · exact ⟨[], by simp only [Record.rotItemFace, program_rotFace, List.append_nil]⟩
  | wire a => exact ⟨[.letter a.1 (!a.2)], by simp only [Record.rotItemFace, program_rotFace]; rfl⟩

/-- **The rotation of a content by an item keeps the sides of the maps of the rotations**, when the node of the item
is a node of the program. -/
theorem rotItemFace_rotSides (ops : KitFormOps K Kt letters bank Gen) (hinv : ops.rotInv = true) {r : Record}
    (h : r.RotSides) (fi : ℕ) (it : Item) (hit : ∀ p b, it = .node p b → p < r.program.length) :
    (r.rotItemFace ops fi it).RotSides := by
  cases it with
  | node p b =>
    have hp := hit p b rfl
    cases b
    · exact rotFace_rotSides ops hinv (pushWord_rotSides h _) fi (by simp [Record.pushWord])
        (by simp only [Record.pushWord]; rw [word_push_dual _ hp, length_dualWord'])
    · exact rotFace_rotSides ops hinv h fi hp rfl
  | wire a =>
    exact rotFace_rotSides ops hinv (pushWord_rotSides h _) fi (by simp [Record.pushWord])
      (by simp only [Record.pushWord]; rw [word_push_letter]; rfl)

end Record

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

theorem Record.rotItems_program (ops : KitFormOps K Kt letters bank Gen) (fi : ℕ) :
    ∀ (its : List Item) (r : Record), ∃ more, (Record.rotItems ops fi its r).program = r.program ++ more
  | [], r => ⟨[], by simp [Record.rotItems]⟩
  | it :: its, r => by
    obtain ⟨m₁, h₁⟩ := Record.rotItemFace_program r ops fi it
    obtain ⟨m₂, h₂⟩ := Record.rotItems_program ops fi its (r.rotItemFace ops fi it)
    exact ⟨m₁ ++ m₂, by rw [Record.rotItems, h₂, h₁, List.append_assoc]⟩

/-- **The rotation of a content by a list of items keeps the sides of the maps of the rotations**, when the nodes of
the items are nodes of the program. -/
theorem Record.rotItems_rotSides (ops : KitFormOps K Kt letters bank Gen) (hinv : ops.rotInv = true) (fi : ℕ) :
    ∀ (its : List Item) {r : Record}, r.RotSides → (∀ p b, Item.node p b ∈ its → p < r.program.length) →
      (Record.rotItems ops fi its r).RotSides
  | [], r, h, _ => h
  | it :: its, r, h, hits => by
    rw [Record.rotItems]
    obtain ⟨m, hm⟩ := Record.rotItemFace_program r ops fi it
    refine Record.rotItems_rotSides ops hinv fi its
      (Record.rotItemFace_rotSides ops hinv h fi it fun p b e => hits p b (by rw [← e]; exact List.mem_cons_self))
      fun p b hp => ?_
    rw [hm, List.length_append]
    have := hits p b (List.mem_cons_of_mem _ hp)
    omega

end SymPlGH.Paper.Section14Record
