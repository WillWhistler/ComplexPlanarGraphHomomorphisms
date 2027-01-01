module

public import SymPlGH.Paper.Section14PlusDiscLetterMapLook

/-!
# The letters of `D⁺` an entry covers (Section 14.10, Lemma 14.47)

An entry of the letter map covers letters of `D⁺` at the leaves of its part (`entryCovers`): the leaf interval of a
local tensor, the letters of a block of a cup at its leaf, the leaves of nested cups or of identities of ports. The
letter map reads only covered letters (`letterAtEntry_covers`). In a list of entries any two of which cover no common
letter (`CoverApart`), the entries covering a letter are one, and the letter map is read at it
(`letterMapD'_eq_of_apart`). Moving the positions of the entries, as placing cups does (`insE`, `insCupsE`), keeps the
covered letters.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations

variable (extCov : ℕ → ℕ → List ℕ → ℕ × ℕ → Prop)

/-- **The letters of `D⁺` an entry covers**, the parts `LetterPart.ext` covering what `extCov` says (the leaf of the
part in `D⁺`, its tag and arguments, the letter). -/
def entryCovers (e : LetterEntry) (x : ℕ × ℕ) : Prop :=
  let oT := e.2.2.2.1
  match e.2.2.2.2 with
  | .loc n => oT ≤ x.1 ∧ x.1 < oT + n
  | .cup len st => x.1 = oT ∧ st ≤ x.2 ∧ x.2 < st + len
  | .cups ls => (cupGroupIndex ls oT x).isSome
  | .idents ls lo hi => oT ≤ x.1 ∧ ∃ g, identsLetter ls (x.1 - oT) x.2 = some g ∧ winOK lo hi g = true
  | .front ls _ lo hi => oT ≤ x.1 ∧ ∃ g, identsLetter ls (x.1 - oT) x.2 = some g ∧ winOK lo hi g = true
  | .back ls _ => oT ≤ x.1 ∧ (identsLetter ls (x.1 - oT) x.2).isSome
  | .ext tag args => extCov oT tag args x

/-- **Two entries cover no common letter.** -/
def CoverApart (e₁ e₂ : LetterEntry) : Prop := ∀ x, ¬ (entryCovers extCov e₁ x ∧ entryCovers extCov e₂ x)

/-- The covered letters depend on the part only. -/
theorem entryCovers_congr {e₁ e₂ : LetterEntry} (h : e₁.2.2.2 = e₂.2.2.2) (x : ℕ × ℕ) :
    entryCovers extCov e₁ x ↔ entryCovers extCov e₂ x := by
  unfold entryCovers; rw [h]

variable {extCov}

/-- **The letter map reads only covered letters.** -/
theorem letterAtEntry_covers {P : PlusData} (ws : WordProgram) (c : CExpr P.R.signature)
    {extMap : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)}
    (hext : ∀ base oT tag args x y, extMap base oT tag args x = some y → extCov oT tag args x)
    {e : LetterEntry} {x y : ℕ × ℕ} (h : letterAtEntry ws c extMap e x = some y) : entryCovers extCov e x := by
  obtain ⟨pos, w, q, oT, k⟩ := e
  unfold letterAtEntry at h
  unfold entryCovers
  cases k with
  | loc n => simp only at h ⊢; split_ifs at h with h1; exact h1
  | cup len st => simp only at h ⊢; split_ifs at h with h1; exact h1
  | cups ls =>
      simp only at h ⊢
      cases hg : cupGroupIndex ls oT x with
      | none => rw [hg] at h; cases h
      | some g => rfl
  | idents ls lo hi =>
      simp only at h ⊢
      split_ifs at h with h1
      cases hg : identsLetter ls (x.1 - oT) x.2 with
      | none => rw [hg] at h; cases h
      | some g =>
          rw [hg] at h
          simp only [Option.bind_some] at h
          split_ifs at h with h2
          exact ⟨h1, g, rfl, h2⟩
  | front ls off lo hi =>
      simp only at h ⊢
      split_ifs at h with h1
      cases hg : identsLetter ls (x.1 - oT) x.2 with
      | none => rw [hg] at h; cases h
      | some g =>
          rw [hg] at h
          simp only [Option.bind_some] at h
          split_ifs at h with h2
          exact ⟨h1, g, rfl, h2⟩
  | back ls st =>
      simp only at h ⊢
      split_ifs at h with h1
      cases hg : identsLetter ls (x.1 - oT) x.2 with
      | none => rw [hg] at h; cases h
      | some g => exact ⟨h1, rfl⟩
  | ext tag args => exact hext _ _ _ _ _ _ h

/-- In a list of entries pairwise covering no common letter, two entries covering one letter are one. -/
theorem eq_of_pairwise_apart : ∀ {l : List LetterEntry}, l.Pairwise (CoverApart extCov) →
    ∀ {e₁ e₂ : LetterEntry} {x : ℕ × ℕ}, e₁ ∈ l → e₂ ∈ l → entryCovers extCov e₁ x → entryCovers extCov e₂ x → e₁ = e₂
  | [], _, _, _, _, h, _, _, _ => by cases h
  | a :: l, hp, e₁, e₂, x, h₁, h₂, c₁, c₂ => by
      rw [List.pairwise_cons] at hp
      rcases List.mem_cons.mp h₁ with e1 | h₁' <;> rcases List.mem_cons.mp h₂ with e2 | h₂'
      · rw [e1, e2]
      · subst e1; exact absurd ⟨c₁, c₂⟩ (hp.1 e₂ h₂' x)
      · subst e2; exact absurd ⟨c₂, c₁⟩ (hp.1 e₁ h₁' x)
      · exact eq_of_pairwise_apart hp.2 h₁' h₂' c₁ c₂

/-- Moving the positions of the entries keeps them pairwise apart. -/
theorem pairwise_apart_map {l : List LetterEntry} (f : List Step → List Step) (h : l.Pairwise (CoverApart extCov)) :
    (l.map fun e => (f e.1, e.2)).Pairwise (CoverApart extCov) := by
  rw [List.pairwise_map]
  exact h.imp fun h x hx => h x ⟨(entryCovers_congr extCov rfl x).mp hx.1, (entryCovers_congr extCov rfl x).mp hx.2⟩

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (cands : Bool → List Letter)

/-- **The letter map read at a covering entry of a list of root entries apart.** -/
theorem letterMapD'_eq_of_apart (ext : ExtLetterEs) (extMap : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ))
    (hext : ∀ base oT tag args x y, extMap base oT tag args x = some y → extCov oT tag args x)
    (c : CExpr P.R.signature)
    (hap : (Record.letterEs' Cat K r leg cands ext r.rootNode 0).1.Pairwise (CoverApart extCov))
    {e : LetterEntry} {x y : ℕ × ℕ}
    (he : e ∈ (Record.letterEs' Cat K r leg cands ext r.rootNode 0).1)
    (hy : letterAtEntry (Cat.plusProgram r.program) c extMap e x = some y) :
    Record.letterMapD' Cat K r leg cands ext extMap c x = y :=
  letterMapD'_eq_of_entry Cat K r leg cands ext extMap c he hy fun e' he' y' hy' => by
    have := eq_of_pairwise_apart hap he' he (letterAtEntry_covers _ c hext hy') (letterAtEntry_covers _ c hext hy)
    subst this
    rw [hy] at hy'
    exact (Option.some.inj hy').symm

end SymPlGH.Paper.Section14Composite
