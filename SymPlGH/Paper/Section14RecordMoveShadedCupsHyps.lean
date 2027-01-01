module

public import SymPlGH.Paper.Section14RecordMoveShadedPipeHyps
public import SymPlGH.Paper.Section14RecordMoveShadedFacesContent

/-!
# What the cups of the merged content need of the record (proof of Lemma 14.23, `Boxes`)

The items of the contours of `I` and of the trees of the left side have their nodes on the program of the move, and
for every item read backwards the program writes the dual of its node (the strings of the move wrote it,
`pushAll_dual_mem`, `leftNodes_dual_mem`); the nodes of the two strings read the strings of the contours on the
program of the move (`Record.sb_cupsHyps`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

theorem pushNodeS_prefix (ws : WordProgram) (acc : Option ℕ) (p : ℕ) (inv : Bool) :
    ∃ more, (pushNodeS ws acc p inv).2 = ws ++ more := by
  rcases acc with _ | P <;> cases inv
  · exact ⟨[], by simp [pushNodeS]⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem pushNodeS_dual_mem (ws : WordProgram) (acc : Option ℕ) (p : ℕ) :
    WordNode.dual p ∈ (pushNodeS ws acc p true).2 := by
  rcases acc with _ | P <;> simp [pushNodeS]

theorem pushAll_prefix (ws : WordProgram) : ∀ l : List (ℕ × Bool), ∃ more, (pushAll ws l).2 = ws ++ more
  | [] => ⟨[], by simp [pushAll]⟩
  | x :: xs => by
    obtain ⟨m, hm⟩ := pushAll_prefix ws xs
    obtain ⟨m', hm'⟩ := pushNodeS_prefix (pushAll ws xs).2 (pushAll ws xs).1 x.1 x.2
    exact ⟨m ++ m', by show (pushNodeS _ _ _ _).2 = _; rw [hm', hm, List.append_assoc]⟩

/-- **The string of a list of items writes the dual of every item read backwards.** -/
theorem pushAll_dual_mem (ws : WordProgram) :
    ∀ l : List (ℕ × Bool), ∀ x ∈ l, x.2 = true → WordNode.dual x.1 ∈ (pushAll ws l).2
  | [], _, h, _ => absurd h List.not_mem_nil
  | x :: xs, y, hy, h => by
    show WordNode.dual y.1 ∈ (pushNodeS (pushAll ws xs).2 (pushAll ws xs).1 x.1 x.2).2
    rcases List.mem_cons.mp hy with rfl | hy
    · rw [h]; exact pushNodeS_dual_mem _ _ _
    · obtain ⟨m', hm'⟩ := pushNodeS_prefix (pushAll ws xs).2 (pushAll ws xs).1 x.1 x.2
      rw [hm']
      exact List.mem_append_left _ (pushAll_dual_mem ws xs y hy h)

theorem leftNodes_prefix : ∀ (ws : WordProgram) (fs : List (Bool × RTree)), ∃ more, (leftNodes ws fs).2 = ws ++ more
  | ws, [] => ⟨[], by simp [leftNodes]⟩
  | ws, f :: fs => by
    by_cases h : f.1 = true
    · simp only [leftNodes, h, ite_true]; exact leftNodes_prefix ws fs
    · simp only [leftNodes, h, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨m, hm⟩ := leftNodes_prefix (stringNode ws f.2.contour).2 fs
      obtain ⟨m', hm'⟩ := pushAll_prefix ws f.2.contour
      exact ⟨m' ++ m, by rw [hm, show (stringNode ws f.2.contour).2 = (pushAll ws f.2.contour).2 from rfl, hm',
        List.append_assoc]⟩

/-- **The strings of the trees of the left side write the dual of every item read backwards.** -/
theorem leftNodes_dual_mem : ∀ (ws : WordProgram) (fs : List (Bool × RTree)), ∀ f ∈ fs, f.1 = false →
    ∀ x ∈ f.2.contour, x.2 = true → WordNode.dual x.1 ∈ (leftNodes ws fs).2
  | _, [], _, hf, _, _, _, _ => absurd hf List.not_mem_nil
  | ws, g :: fs, f, hf, hl, x, hx, h => by
    by_cases hg : g.1 = true
    · simp only [leftNodes, hg, ite_true]
      rcases List.mem_cons.mp hf with rfl | hf
      · rw [hg] at hl; cases hl
      · exact leftNodes_dual_mem ws fs f hf hl x hx h
    · simp only [leftNodes, hg, Bool.false_eq_true, ↓reduceIte]
      rcases List.mem_cons.mp hf with rfl | hf
      · obtain ⟨m, hm⟩ := leftNodes_prefix (stringNode ws f.2.contour).2 fs
        rw [hm]
        exact List.mem_append_left _ (pushAll_dual_mem ws _ x hx h)
      · exact leftNodes_dual_mem _ fs f hf hl x hx h

namespace Record

variable {K : RecordKit} {r : Record} (hI : RunInv K r) (d : ℕ)
include hI

/-- **What the cups of the merged content need of the record**: the nodes of the strings of the trees of the left
side and of `I` read the strings of their contours on the program of the move, and every item of these contours has
its node, and the dual of its node when it is read backwards, on that program. -/
theorem sb_cupsHyps :
    (∀ p, (r.sbParts d).sLL.1 = some p → (r.sb d).program.word p = itemsString (r.sb d).program
      (stretchContour (((r.sbParts d).J ++ (r.sbParts d).I).filter fun f => !f.1))) ∧
    (∀ x ∈ stretchContour (((r.sbParts d).J ++ (r.sbParts d).I).filter fun f => !f.1),
      x.1 < (r.sb d).program.length ∧ (x.2 = true → WordNode.dual x.1 ∈ (r.sb d).program)) ∧
    (∀ p, (r.sbParts d).sI.1 = some p → (r.sb d).program.word p = itemsString (r.sb d).program
      (stretchContour (r.sbParts d).I)) ∧
    (∀ x ∈ stretchContour (r.sbParts d).I,
      x.1 < (r.sb d).program.length ∧ (x.2 = true → WordNode.dual x.1 ∈ (r.sb d).program)) := by
  obtain ⟨more, hmore⟩ := (Record.sb_extends hI d).program
  obtain ⟨mL, hmL⟩ := sb_program_grow_sLL hI d
  obtain ⟨-, -, ⟨mI, hmI⟩, ⟨mL', hmL'⟩⟩ := Record.sb_sLL_spec hI d
  have hlen : r.program.length ≤ (r.sb d).program.length := by rw [hmore]; simp
  have hbL : ∀ x ∈ stretchContour (((r.sbParts d).J ++ (r.sbParts d).I).filter fun f => !f.1),
      x.1 < r.program.length := by
    intro x hx
    obtain ⟨f, hf, hx⟩ := List.mem_flatMap.mp hx
    exact RTree.contour_below f.2 (Record.sb_JI_fine hI d f (List.mem_filter.mp hf).1).1 x hx
  have hbI : ∀ x ∈ stretchContour (r.sbParts d).I, x.1 < r.program.length := by
    intro x hx
    obtain ⟨f, hf, hx⟩ := List.mem_flatMap.mp hx
    exact RTree.contour_below f.2 (Record.sb_JI_fine hI d f (List.mem_append_right _ hf)).1 x hx
  refine ⟨fun p hp => ?_, fun x hx => ⟨by have := hbL x hx; omega, fun h => ?_⟩, fun p hp => ?_,
    fun x hx => ⟨by have := hbI x hx; omega, fun h => ?_⟩⟩
  · have := sb_word_sLL hI d
    rw [hp] at this
    rw [show (r.sb d).program.word p = accWordS (r.sb d).program (some p) from rfl, this, hmore,
      itemsString_grow _ _ _ hbL]
  · obtain ⟨f, hf, hx'⟩ := List.mem_flatMap.mp hx
    have hf' := List.mem_filter.mp hf
    have hl : f.1 = false := by simpa using hf'.2
    have := leftNodes_dual_mem (r.sbParts d).sI.2 ((r.sbParts d).J ++ (r.sbParts d).I) f hf'.1 hl x hx' h
    rw [hmL, hmL', List.append_assoc]
    exact List.mem_append_left _ this
  · have := sb_word_sI hI d
    rw [hp] at this
    rw [show (r.sb d).program.word p = accWordS (r.sb d).program (some p) from rfl, this, hmore,
      itemsString_grow _ _ _ hbI]
  · have := pushAll_dual_mem r.program (stretchContour (r.sbParts d).I) x hx h
    rw [hmL, hmI, List.append_assoc]
    exact List.mem_append_left _ this

end Record

end SymPlGH.Paper.Section14Record
