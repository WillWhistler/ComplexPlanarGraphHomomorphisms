module

public import SymPlGH.Paper.Section14RecordPlusRunsWhole
public import SymPlGH.Paper.Section14RecordPlusRunsStarts

/-!
# The runs of the diagram of a closed record are the runs of `D⁺`

At a closed record the remaining graph is empty, there is no tree, and the plane is one face with an empty reading:
the diagram is the expansion `D⁺` of its content. Its letters, joins, ends and occurrences are those of
`Record.plusTagged` (`wLinked_closed`, `wEnd_closed`, `wOcc_closed`, `wOcc_of_closed`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit)

section Closed

variable {Cat K} {r : Record} {root : ℕ} (hc : r.IsClosed root)
include hc

theorem closed_trees : r.trees = [] := by
  obtain ⟨-, hv, hs, -⟩ := hc
  simp [Record.trees, hv, hs]

theorem closed_crossingItems : Record.crossingItems r = [] := by
  simp [Record.crossingItems, closed_trees hc]

theorem closed_readoutItems : Record.readoutItems r = [] := by
  simp [Record.readoutItems, closed_trees hc]

theorem closed_faceContent : Record.faceContent r 0 = r.rootNode := by
  obtain ⟨-, -, -, hf⟩ := hc
  simp [Record.faceContent, Record.rootNode, hf]

theorem closed_faces_length : r.faces.length = 1 := by
  obtain ⟨-, -, -, hf⟩ := hc
  simp [hf]

theorem closed_readingSlots : Record.readingSlots Cat r 0 = [] := by
  obtain ⟨-, -, -, hf⟩ := hc
  simp [Record.readingSlots, hf, Record.faceReading]

theorem closed_content (f : ℕ) (hf : f < r.faces.length) :
    Record.nodeTagged Cat K r (Record.faceContent r f) = (Record.plusTagged Cat K r).2 := by
  rw [closed_faces_length hc] at hf
  obtain rfl : f = 0 := by omega
  rw [closed_faceContent hc]
  rfl

/-- The letter of `D⁺` of a letter of the diagram of a closed record. -/
def wProj : WPos → ℕ × ℕ
  | .content _ x => x
  | .side _ _ _ => (0, 0)

omit hc in
theorem plusTagged_fst (r : Record) : (Record.plusTagged Cat K r).1 = Cat.plusProgram r.program := rfl

theorem wJoin_closed {a b : WPos} (h : Record.WJoin Cat K r a b) :
    a = .content 0 (wProj a) ∧ b = .content 0 (wProj b) ∧
      ∃ φ, RunJoins (Record.plusTagged Cat K r).1 (Record.plusTagged Cat K r).2 0 (wProj a) (wProj b) φ := by
  cases a with
  | content f x =>
      cases b with
      | content f' y =>
          obtain ⟨rfl, hf, φ, hj⟩ := h
          have h0 : f = 0 := by rw [closed_faces_length hc] at hf; omega
          subst h0
          rw [closed_content hc 0 hf] at hj
          exact ⟨rfl, rfl, φ, hj⟩
      | side κ c k =>
          obtain ⟨hf, j, b, -, hs⟩ := h
          have h0 : f = 0 := by rw [closed_faces_length hc] at hf; omega
          subst h0
          rw [closed_readingSlots hc] at hs
          simp at hs
  | side κ c k =>
      cases b with
      | content f' y => exact absurd h (by simp [Record.WJoin])
      | side κ' c' k' =>
          obtain ⟨-, ⟨p, hp, -⟩ | ⟨p, d, hp, -⟩⟩ := h
          · rw [closed_crossingItems hc] at hp; simp at hp
          · rw [closed_readoutItems hc] at hp; simp at hp

/-- **The runs of the diagram of a closed record are the runs of `D⁺`.** -/
theorem wLinked_closed_proj {a b : WPos} (h : Record.WLinked Cat K r a b) :
    RunLinked (Record.plusTagged Cat K r).1 (Record.plusTagged Cat K r).2 (wProj a) (wProj b) := by
  induction h with
  | rel a b hab =>
      obtain ⟨-, -, φ, hj⟩ := wJoin_closed hc hab
      exact Relation.EqvGen.rel _ _ ⟨φ, hj⟩
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

theorem wLinked_of_runLinked {x y : ℕ × ℕ}
    (h : RunLinked (Record.plusTagged Cat K r).1 (Record.plusTagged Cat K r).2 x y) :
    Record.WLinked Cat K r (.content 0 x) (.content 0 y) := by
  induction h with
  | rel x y hxy =>
      obtain ⟨φ, hj⟩ := hxy
      refine Relation.EqvGen.rel _ _ ⟨rfl, by rw [closed_faces_length hc]; omega, φ, ?_⟩
      rw [closed_content hc 0 (by rw [closed_faces_length hc]; omega)]
      exact hj
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

theorem wLinked_closed {x y : ℕ × ℕ} :
    Record.WLinked Cat K r (.content 0 x) (.content 0 y) ↔
      RunLinked (Record.plusTagged Cat K r).1 (Record.plusTagged Cat K r).2 x y :=
  ⟨fun h => wLinked_closed_proj hc h, wLinked_of_runLinked hc⟩

theorem wEnd_closed {a : WPos} (h : Record.WEnd Cat K r a) :
    ∃ y, Record.RunEnd Cat K r y ∧ a = .content 0 y := by
  cases a with
  | content f x =>
      obtain ⟨hf, he⟩ := h
      have h0 : f = 0 := by rw [closed_faces_length hc] at hf; omega
      subst h0
      rw [closed_content hc 0 hf] at he
      exact ⟨x, he, rfl⟩
  | side κ c k =>
      obtain ⟨p, d, hp, -⟩ := h
      rw [closed_readoutItems hc] at hp; simp at hp

theorem wEnd_of_runEnd {y : ℕ × ℕ} (hy : Record.RunEnd Cat K r y) : Record.WEnd Cat K r (.content 0 y) :=
  ⟨by rw [closed_faces_length hc]; omega,
    by rw [closed_content hc 0 (by rw [closed_faces_length hc]; omega)]; exact hy⟩

theorem wOcc_closed {q p : ℕ} {x : ℕ × ℕ}
    (h : OccLetter (Record.plusTagged Cat K r).1 (Record.plusTagged Cat K r).2 (Cat.flatAddr r.program q) p x) :
    Record.WOcc Cat K r q p (.content 0 x) :=
  ⟨by rw [closed_faces_length hc]; omega, by rw [closed_content hc 0 (by rw [closed_faces_length hc]; omega)]; exact h⟩

theorem wOcc_of_closed {q p : ℕ} {a : WPos} (h : Record.WOcc Cat K r q p a) :
    ∃ x, a = .content 0 x ∧
      OccLetter (Record.plusTagged Cat K r).1 (Record.plusTagged Cat K r).2 (Cat.flatAddr r.program q) p x := by
  cases a with
  | content f x =>
      obtain ⟨hf, ho⟩ := h
      have h0 : f = 0 := by rw [closed_faces_length hc] at hf; omega
      subst h0
      rw [closed_content hc 0 hf] at ho
      exact ⟨x, rfl, ho⟩
  | side κ c k =>
      obtain ⟨-, ⟨p', hp, -⟩ | ⟨p', d, hp, -⟩, -⟩ := h
      · rw [closed_crossingItems hc] at hp; simp at hp
      · rw [closed_readoutItems hc] at hp; simp at hp


end Closed

end SymPlGH.Paper.Section14Record
