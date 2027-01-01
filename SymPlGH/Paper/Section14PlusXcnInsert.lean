module

public import SymPlGH.Paper.Section14PlusXcnKind

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations

variable {A : Type} {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}
  {d : Disc Letter A} {E : List LetterEntry} {gs : List GeomEntry} {cs : List CupRow}

theorem CrossLetterBound.insertCup {e : GeomEntry}
    (h : CrossLetterBound Cat K r e E) (hw : XcnWrap d e.1)
    (L : Kinds Letter A) (n : ℕ) (X : Word) (k : List Step × ℕ × LetterPart) :
    CrossLetterBound Cat K r (d.insPos L n X e.1, e.2) (insEL L isDiscL splitAtL cutAtL d n X k E) := by
  obtain ⟨-, h2, h3⟩ := hw.step (K := L) n X
  refine ⟨fun j hj => ?_, h.2⟩
  obtain ⟨v, hv, hp, hc⟩ := h.1 j hj
  refine ⟨(Disc.insT L d n X (v.1 ++ v.2.2.1), v.2.1, ([], v.2.2.2)),
    List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨v, hv, ?_⟩), by simp [hp,h2], hc⟩
  simp only [insEnt, hc.isDisc, Bool.false_eq_true, ite_false, hp, h3]
  exact List.mem_singleton_self _

private theorem xcn_insert_all (L : Kinds Letter A) (n : ℕ) (Xs : List Word)
    (kg : ℕ → OccKey) (kl : ℕ → List Step × ℕ × LetterPart) (kc : ℕ → ℕ × ℕ)
    (h : ∀ e ∈ gs, (∃ c ∈ cs, (c.1 = e.1 ∨ c.1 = e.1 ++ [Step.compL, Step.tens_r]) ∧ ∃ S, BCup d c.1 S) ∨
       XcnWrap d e.1 ∧ CrossLetterBound Cat K r e E) :
    CrossLetterPack Cat K r (insCupsE L d n Xs kg gs) (insCupsEL L isDiscL splitAtL cutAtL d n Xs kl E)
      (bandInsR L d n Xs kc cs) := by
  induction Xs generalizing d n kg kl kc gs E cs with
  | nil =>
    rw [insCupsE, insCupsEL, bandInsR]
    intro e he
    rcases h e he with ⟨c,hc,hp,-⟩|⟨-,h⟩
    · exact Or.inl ⟨c,hc,hp⟩
    · exact Or.inr h
  | cons X Xs ih =>
    rw [insCupsE, insCupsEL, bandInsR]
    apply ih
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact Or.inl ⟨_, List.mem_cons_self, Or.inl rfl, X, BCup.insertCup_new d n X⟩
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp he
    rcases h v hv with ⟨c,hc,hp,S,hS⟩|⟨hw,hv⟩
    · exact Or.inl ⟨(d.insT L n X c.1, c.2), List.mem_cons_of_mem _ (List.mem_map.mpr ⟨c,hc,rfl⟩),
        hS.insT_insPos hp n X, S, (hS.insertCup n X).1⟩
    · exact Or.inr ⟨(hw.step (K := L) n X).1, hv.insertCup hw L n X (kl 0)⟩

/-- The three ledgers stay in correspondence through any sequence of inserted cups. -/
theorem CrossLetterPack.insertCups (h : CrossLetterPack Cat K r gs E cs)
    (hc : FamCovered d.family gs) (hs : FamSized d.family gs)
    (hsound : ∀ c ∈ cs, ∃ S, BCup d c.1 S)
    (hcomplete : ∀ Q S, BCup d Q S → ∃ c ∈ cs, c.1 = Q)
    (L : Kinds Letter A) (n : ℕ) (Xs : List Word)
    (kg : ℕ → OccKey) (kl : ℕ → List Step × ℕ × LetterPart) (kc : ℕ → ℕ × ℕ) :
    CrossLetterPack Cat K r (insCupsE L d n Xs kg gs) (insCupsEL L isDiscL splitAtL cutAtL d n Xs kl E)
      (bandInsR L d n Xs kc cs) := by
  apply xcn_insert_all
  intro e he
  rcases h e he with ⟨c, hc, hp⟩ | hb
  · exact Or.inl ⟨c, hc, hp, hsound c hc⟩
  rcases famSized_xcn_kind hc hs he with hw | ⟨S,hS⟩
  · exact Or.inr ⟨hw, hb⟩
  obtain ⟨c,hm,hp⟩ := hcomplete e.1 S hS
  exact Or.inl ⟨c, hm, Or.inl hp, S, hp.symm ▸ hS⟩


end SymPlGH.Paper.Section14Composite
