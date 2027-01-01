module

public import SymPlGH.Paper.Section14RecordPlusRunsInvW

/-!
# The runs of a diagram from labels of its letters

Let every letter of the diagram of a record carry a label (`Λ`), kept by every join. When every letter lies on the run
of an end, every end lies on one run with a second end, and no label is carried by three ends, every run has exactly
two ends (`arcs_of_labels`). When moreover the occurrences of a letter of a node carry one label (the letter of the leaf
for a leaf of the program), the occurrences of a letter of a node lie on one run (`ribbons_of_labels`), and two leaf
letters on one run are the same (`leafWires_of_labels`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record) {W : Type} (Λ : WPos → W)

/-- **Labels of the letters of a diagram** that the joins keep, with the facts on the ends that give the runs. -/
structure RunLabels : Prop where
  join : ∀ a b, Record.WJoin Cat K r a b → Λ a = Λ b
  cover : ∀ x, Record.WLetter Cat K r x → ∃ a, Record.WEnd Cat K r a ∧ Record.WLinked Cat K r x a
  pair : ∀ a, Record.WEnd Cat K r a → ∃ b, Record.WEnd Cat K r b ∧ b ≠ a ∧ Record.WLinked Cat K r a b
  count : ∀ a b c, Record.WEnd Cat K r a → Record.WEnd Cat K r b → Record.WEnd Cat K r c → Λ a = Λ b → Λ a = Λ c →
    a = b ∨ a = c ∨ b = c

/-- **The labels of the occurrences**: an occurrence of the letter `p` of a node `q` other than a shared leaf is a
letter with the label `lab q p`, which for a leaf names the leaf and the letter. -/
structure OccLabels (lab : ℕ → ℕ → W) (leafLab : ℕ × ℕ → W) : Prop where
  letter : ∀ q < r.program.length, ¬ Record.SharedLeaf K r q → ∀ p x, Record.WOcc Cat K r q p x → Record.WLetter Cat K r x
  occ : ∀ q < r.program.length, ¬ Record.SharedLeaf K r q → ∀ p x, Record.WOcc Cat K r q p x → Λ x = lab q p
  leaf : ∀ q < r.program.length, (∃ c o, r.program.getD q .empty = .letter c o) → ¬ Record.SharedLeaf K r q →
    ∀ p, lab q p = leafLab (q, p)
  leafInj : Function.Injective leafLab

variable {Cat K r Λ}

theorem RunLabels.linked (h : RunLabels Cat K r Λ) {x y : WPos} (hl : Record.WLinked Cat K r x y) : Λ x = Λ y := by
  induction hl with
  | rel a b hab => exact h.join a b hab
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- **The two ends of the run of a letter**, and every end on its run is one of them. -/
theorem RunLabels.ends (h : RunLabels Cat K r Λ) {x : WPos} (hx : Record.WLetter Cat K r x) :
    ∃ a b, a ≠ b ∧ Record.WEnd Cat K r a ∧ Record.WEnd Cat K r b ∧ Record.WLinked Cat K r x a ∧
      Record.WLinked Cat K r x b ∧ ∀ c, Record.WEnd Cat K r c → Record.WLinked Cat K r x c → c = a ∨ c = b := by
  obtain ⟨a, ha, hxa⟩ := h.cover x hx
  obtain ⟨b, hb, hba, hab⟩ := h.pair a ha
  refine ⟨a, b, fun e => hba e.symm, ha, hb, hxa, Relation.EqvGen.trans _ _ _ hxa hab, fun c hc hxc => ?_⟩
  have e1 : Λ a = Λ b := h.linked hab
  have e2 : Λ a = Λ c := (h.linked hxa).symm.trans (h.linked hxc)
  rcases h.count a b c ha hb hc e1 e2 with e | e | e
  · exact absurd e.symm hba
  · exact Or.inl e.symm
  · exact Or.inr e.symm

/-- **Two letters whose runs have an end of one label lie on one run.** -/
theorem RunLabels.linked_of_label (h : RunLabels Cat K r Λ) {x y : WPos} (hx : Record.WLetter Cat K r x)
    (hy : Record.WLetter Cat K r y) (hxy : Λ x = Λ y) : Record.WLinked Cat K r x y := by
  obtain ⟨a, b, hab, ha, hb, hxa, hxb, -⟩ := h.ends hx
  obtain ⟨a', ha', hya'⟩ := h.cover y hy
  have e1 : Λ a = Λ b := (h.linked hxa).symm.trans (h.linked hxb)
  have e2 : Λ a = Λ a' := (h.linked hxa).symm.trans (hxy.trans (h.linked hya'))
  rcases h.count a b a' ha hb ha' e1 e2 with e | e | e
  · exact absurd e hab
  · exact Relation.EqvGen.trans _ _ _ hxa (by rw [e]; exact Relation.EqvGen.symm _ _ hya')
  · exact Relation.EqvGen.trans _ _ _ hxb (by rw [e]; exact Relation.EqvGen.symm _ _ hya')

variable {lab : ℕ → ℕ → W} {leafLab : ℕ × ℕ → W}

theorem ribbons_of_labels (h : RunLabels Cat K r Λ) (ho : OccLabels Cat K r Λ lab leafLab) :
    ∀ q < r.program.length, ¬ Record.SharedLeaf K r q → ∀ p x y, Record.WOcc Cat K r q p x →
      Record.WOcc Cat K r q p y → Record.WLinked Cat K r x y :=
  fun q hq hsh p x y hx hy => h.linked_of_label (ho.letter q hq hsh p x hx) (ho.letter q hq hsh p y hy)
    ((ho.occ q hq hsh p x hx).trans (ho.occ q hq hsh p y hy).symm)

theorem leafWires_of_labels (h : RunLabels Cat K r Λ) (ho : OccLabels Cat K r Λ lab leafLab) :
    ∀ q < r.program.length, ∀ q' < r.program.length,
    (∃ c o, r.program.getD q .empty = .letter c o) → (∃ c o, r.program.getD q' .empty = .letter c o) →
    ¬ Record.SharedLeaf K r q → ¬ Record.SharedLeaf K r q' →
    ∀ p p' x y, Record.WOcc Cat K r q p x → Record.WOcc Cat K r q' p' y → Record.WLinked Cat K r x y →
      q = q' ∧ p = p' := by
  intro q hq q' hq' hl hl' hs hs' p p' x y hx hy hxy
  have e := (ho.occ q hq hs p x hx).symm.trans ((h.linked hxy).trans (ho.occ q' hq' hs' p' y hy))
  rw [ho.leaf q hq hl hs, ho.leaf q' hq' hl' hs'] at e
  have := ho.leafInj e
  exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

end SymPlGH.Paper.Section14Record
