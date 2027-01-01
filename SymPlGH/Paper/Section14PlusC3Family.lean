module

public import SymPlGH.Paper.Section14PlusDiscList

/-!
# The discs inside a disc of the pruned family (proof of Lemma 14.36, Rule 3 of the fold)

A disc inside a disc of the pruned family of `Δ`, at a position relative to it, is a disc of the pruned family of `Δ`
at the position of the outer disc followed by the relative one (`discPrunedFamily_trans`). So the disc paired by a
pairing that is not capped (`leaf` false) stands in the pruned family at the position of the pairing followed by
`compL` (`discPrunedFamily_pairing_inner`), and the disc of a bend into the front at the position followed by `compR`,
`tens_l` (`discPrunedFamily_bendFront_inner`): these are the discs inside the entries of Rule 3 of the fold.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.Section14Composite

variable {W A : Type}

/-- The positions of the entries of the pruned family of a construction (C1) are not empty. -/
theorem bodyPrunedFamily_pos_ne_nil (leaf : Disc W A → Bool) :
    ∀ (b : Body W A) (e : Disc W A × List Step), e ∈ bodyPrunedFamily leaf b → e.2 ≠ []
  | .nil, e, he => by simp [bodyPrunedFamily] at he
  | .disc d r, e, he => by
      simp only [bodyPrunedFamily, List.mem_append, List.mem_map] at he
      rcases he with ⟨e', -, rfl⟩ | ⟨e', -, rfl⟩ <;> simp
  | .leg _ r, e, he => by
      simp only [bodyPrunedFamily, List.mem_map] at he
      obtain ⟨e', -, rfl⟩ := he
      simp

/-- **The entries of the pruned family after the first have nonempty positions.** -/
theorem discPrunedFamily_tail_pos_ne_nil (leaf : Disc W A → Bool) :
    ∀ (Δ : Disc W A) (e : Disc W A × List Step), e ∈ (discPrunedFamily leaf Δ).tail → e.2 ≠ []
  | .local p none b, e, he => by
      simp only [discPrunedFamily, List.tail_cons] at he
      exact bodyPrunedFamily_pos_ne_nil leaf b e he
  | .local p (some l) b, e, he => by
      simp only [discPrunedFamily, List.tail_cons, List.mem_map] at he
      obtain ⟨e', -, rfl⟩ := he
      simp
  | .wrap p X chi d, e, he => by
      simp only [discPrunedFamily, List.tail_cons, List.mem_map] at he
      obtain ⟨e', -, rfl⟩ := he
      simp
  | .bend x, e, he => by simp [discPrunedFamily] at he
  | .pairing d L Y R pp, e, he => by
      simp only [discPrunedFamily, List.tail_cons, List.mem_map] at he
      obtain ⟨e', -, rfl⟩ := he
      simp
  | .bendFront q d x, e, he => by
      simp only [discPrunedFamily, List.tail_cons, List.mem_map] at he
      obtain ⟨e', -, rfl⟩ := he
      simp

/-- An entry of the pruned family at a nonempty position is after the first. -/
theorem mem_tail_of_mem_discPrunedFamily (leaf : Disc W A → Bool) (Δ : Disc W A) {e : Disc W A × List Step}
    (he : e ∈ discPrunedFamily leaf Δ) (hp : e.2 ≠ []) : e ∈ (discPrunedFamily leaf Δ).tail := by
  obtain ⟨rest, hr⟩ := discPrunedFamily_head leaf Δ
  rw [hr] at he ⊢
  rcases List.mem_cons.mp he with h | h
  · exact absurd (by rw [h]) hp
  · exact h

mutual
/-- **A disc inside a disc of the pruned family** is in the pruned family at the position of the outer disc followed
by its position inside it. -/
theorem discPrunedFamily_trans (leaf : Disc W A → Bool) :
    ∀ (Δ : Disc W A) {δ δ' : Disc W A} {p q : List Step}, (δ, p) ∈ discPrunedFamily leaf Δ →
      (δ', q) ∈ discPrunedFamily leaf δ → (δ', p ++ q) ∈ discPrunedFamily leaf Δ
  | .local p₀ none b, δ, δ', p, q, h, h' => by
      simp only [discPrunedFamily, List.mem_cons, Prod.mk.injEq] at h ⊢
      rcases h with ⟨rfl, rfl⟩ | h
      · simpa [discPrunedFamily] using h'
      · exact Or.inr (bodyPrunedFamily_trans leaf b h h')
  | .local p₀ (some l) b, δ, δ', p, q, h, h' => by
      simp only [discPrunedFamily, List.mem_cons, Prod.mk.injEq, List.mem_map] at h ⊢
      rcases h with ⟨rfl, rfl⟩ | ⟨e, he, hee⟩
      · simpa [discPrunedFamily] using h'
      · obtain ⟨rfl, rfl⟩ := hee
        exact Or.inr ⟨(δ', e.2 ++ q), bodyPrunedFamily_trans leaf b he h', rfl, by simp⟩
  | .wrap p₀ X chi d, δ, δ', p, q, h, h' => by
      simp only [discPrunedFamily, List.mem_cons, Prod.mk.injEq, List.mem_map] at h ⊢
      rcases h with ⟨rfl, rfl⟩ | ⟨e, he, hee⟩
      · simpa [discPrunedFamily] using h'
      · obtain ⟨rfl, rfl⟩ := hee
        exact Or.inr ⟨(δ', e.2 ++ q), discPrunedFamily_trans leaf d he h', rfl, by simp⟩
  | .bend x, δ, δ', p, q, h, h' => by
      simp only [discPrunedFamily, List.mem_singleton, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simpa using h'
  | .pairing d L Y R pp, δ, δ', p, q, h, h' => by
      simp only [discPrunedFamily, List.mem_cons, Prod.mk.injEq, List.mem_map] at h ⊢
      rcases h with ⟨rfl, rfl⟩ | ⟨e, he, hee⟩
      · simpa [discPrunedFamily] using h'
      · obtain ⟨rfl, rfl⟩ := hee
        refine Or.inr ⟨(δ', e.2 ++ q), ?_, rfl, by simp⟩
        split_ifs at he ⊢ with hl
        · have he0 : (e.1, e.2) ∈ discPrunedFamily leaf d := List.mem_of_mem_tail he
          have hne : e.2 ≠ [] := discPrunedFamily_tail_pos_ne_nil leaf d e he
          exact mem_tail_of_mem_discPrunedFamily leaf d (discPrunedFamily_trans leaf d he0 h')
            (by simp [hne])
        · exact discPrunedFamily_trans leaf d he h'
  | .bendFront q₀ d x, δ, δ', p, q, h, h' => by
      simp only [discPrunedFamily, List.mem_cons, Prod.mk.injEq, List.mem_map] at h ⊢
      rcases h with ⟨rfl, rfl⟩ | ⟨e, he, hee⟩
      · simpa [discPrunedFamily] using h'
      · obtain ⟨rfl, rfl⟩ := hee
        exact Or.inr ⟨(δ', e.2 ++ q), discPrunedFamily_trans leaf d he h', rfl, by simp⟩

theorem bodyPrunedFamily_trans (leaf : Disc W A → Bool) :
    ∀ (b : Body W A) {δ δ' : Disc W A} {p q : List Step}, (δ, p) ∈ bodyPrunedFamily leaf b →
      (δ', q) ∈ discPrunedFamily leaf δ → (δ', p ++ q) ∈ bodyPrunedFamily leaf b
  | .nil, δ, δ', p, q, h, _ => by simp [bodyPrunedFamily] at h
  | .disc d r, δ, δ', p, q, h, h' => by
      simp only [bodyPrunedFamily, List.mem_append, List.mem_map] at h ⊢
      rcases h with ⟨e, he, hee⟩ | ⟨e, he, hee⟩
      · obtain ⟨rfl, rfl⟩ := hee
        exact Or.inl ⟨(δ', e.2 ++ q), discPrunedFamily_trans leaf d he h', by simp⟩
      · obtain ⟨rfl, rfl⟩ := hee
        exact Or.inr ⟨(δ', e.2 ++ q), bodyPrunedFamily_trans leaf r he h', by simp⟩
  | .leg _ r, δ, δ', p, q, h, h' => by
      simp only [bodyPrunedFamily, List.mem_map] at h ⊢
      obtain ⟨e, he, hee⟩ := h
      obtain ⟨rfl, rfl⟩ := hee
      exact ⟨(δ', e.2 ++ q), bodyPrunedFamily_trans leaf r he h', by simp⟩
end

/-- **The disc paired by a pairing that is not capped** is in the pruned family at the position of the pairing followed
by `compL`. -/
theorem discPrunedFamily_pairing_inner (leaf : Disc W A → Bool) (Δ : Disc W A) {d : Disc W A} {L Y R : List W}
    {pp : A} {p : List Step} (h : (.pairing d L Y R pp, p) ∈ discPrunedFamily leaf Δ)
    (hl : leaf (.pairing d L Y R pp) = false) : (d, p ++ [Step.compL]) ∈ discPrunedFamily leaf Δ := by
  refine discPrunedFamily_trans leaf Δ h ?_
  obtain ⟨rest, hr⟩ := discPrunedFamily_head leaf d
  simp [discPrunedFamily, hl, hr]

/-- **The disc of a bend into the front** is in the pruned family at the position of the bend followed by `compR`,
`tens_l`. -/
theorem discPrunedFamily_bendFront_inner (leaf : Disc W A → Bool) (Δ : Disc W A) {d : Disc W A} {q : List W}
    {x : List W} {p : List Step} (h : (.bendFront q d x, p) ∈ discPrunedFamily leaf Δ) :
    (d, p ++ [Step.compR, Step.tens_l]) ∈ discPrunedFamily leaf Δ := by
  refine discPrunedFamily_trans leaf Δ h ?_
  obtain ⟨rest, hr⟩ := discPrunedFamily_head leaf d
  simp [discPrunedFamily, hr]

end SymPlGH.Paper.Section14Record
