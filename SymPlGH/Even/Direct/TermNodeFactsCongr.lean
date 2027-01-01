module

public import SymPlGH.Even.Direct.TermRoute
public import SymPlGH.Even.Direct.TermRouteReads
public import SymPlGH.Even.Direct.EnvBaseStarts
public import SymPlGH.Even.Direct.Elim.ElimMergeTyping
public import SymPlGH.Even.Direct.Typed.TypedWordTabs

/-!
# The facts of a word node at another reading of the decorations

Lemmas 14.34, 14.36 and 14.37, at the typed datum (Lemmas 13.25 and 14.37).

A term with no duplication reads the start field only at the words of the nodes it refers to
(`den_start_congr_on`); a typed term referring to the empty node and to typed copies of the nodes of a set reads it only
at the words of those nodes (`mem_word_typedDecoProgram_node`, `den_tdReading_congr_on`). The facts of a word node
(`TermNodeFacts`) read the decorations of the domain only through the terms of its input and output, so they hold at a
second reading as soon as the terms at the two readings agree at the terms referring to the nodes of a set, which the
terms of the node refer to (`TermNodeFacts.of_den_on`); four terms keyed jointly at one reading are keyed jointly at
the other (`Par4.of_den_on`), and pruning keeps the references (`refsIn_pruneSel`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (NoDupRef Tok)

/-! ## Terms reading the nodes of a set -/

section Den

variable {L : ExactFieldPresentation} {R : RecordDatum L} (P : DecoProgram) (D : DecoReading R)
  (st : ℕ × ℕ → (a : Fin R.letters) → Fin (R.readerCount a))

/-- **A term with no duplication reads the start field only at the labels and letters of the words of the nodes it
refers to and of their duals.** -/
theorem den_start_congr_on (good : ℕ → Prop)
    (h : ∀ j, good j → ∀ t ∈ P.word j, st t.2.1 (D.lo t.1) = D.start t.2.1 (D.lo t.1) ∧
      st t.2.1 (D.lo (DecoLetter.dual t).1) = D.start t.2.1 (D.lo (DecoLetter.dual t).1)) :
    ∀ σ : DecoSel R R.Perms, RefsIn good σ → NoDupRef σ →
      DecoSel.den P ({ D with start := st } : DecoReading R) σ = DecoSel.den P D σ := by
  have hw : ∀ i, good i → ∀ (b : Bool) (g : R.Perms),
      (decoWordAt P i b).map (({ D with start := st } : DecoReading R).selOf g) =
        (decoWordAt P i b).map (D.selOf g) := by
    intro i hi b g
    refine List.map_congr_left fun t ht => EvenProg.selOf_start_congr D st g t ?_
    cases b
    · simp only [decoWordAt, Bool.false_eq_true, ↓reduceIte, List.mem_map, List.mem_reverse] at ht
      obtain ⟨u, hu, rfl⟩ := ht
      exact (h i hi u hu).2
    · simp only [decoWordAt, ↓reduceIte] at ht
      exact (h i hi t ht).1
  intro σ
  induction σ with
  | lit _ => intro _ _; rfl
  | ref i g b => intro hr _; exact hw i hr b g
  | cat x y hx hy =>
      intro hr hn
      have hr' : RefsIn good x ∧ RefsIn good y := hr
      have hn' : NoDupRef x ∧ NoDupRef y := hn
      show DecoSel.den P _ x ++ DecoSel.den P _ y = DecoSel.den P D x ++ DecoSel.den P D y
      rw [hx hr'.1 hn'.1, hy hr'.2 hn'.2]
  | dupRef s i g b => intro _ hn; exact hn.elim

end Den

section Typed

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) {lo : Letter → Fin R₀.letters} {tl : Letter → H → Letter}

/-- **Every letter of a word of a typed copy of a node in the typed decorated program is a letter of a word of the node
typed at a lift**, with its label (Lemma 13.25). -/
theorem mem_word_typedDecoProgram_node (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l)) (P : DecoProgram) (j : ℕ)
    (t : DecoLetter) (ht : t ∈ (typedDecoProgram T lo tl P).word j) :
    ∃ u ∈ P.word (addrNode H j), ∃ m : H, t.1 = tl u.1 m ∧ t.2.1 = u.2.1 := by
  by_cases hj : j < (typedDecoProgram T lo tl P).length
  · rcases typedDecoProgram_addr_cases T lo tl P hj with rfl | ⟨i, -, l, rfl⟩
    · rw [word_typedDecoProgram_zero] at ht
      exact absurd ht List.not_mem_nil
    · have e := decoWordAt_typedDecoProgram (T := T) (lo := lo) (tl := tl) P i true l
      simp only [decoWordAt, typedDecoPort, ↓reduceIte] at e
      rw [e] at ht
      obtain ⟨u, hu, m, h1, h2⟩ := mem_typedDecoPortWord (T := T) (P := P) hmate hdual i true l t ht
      rw [addrNode_typedAddr]
      exact ⟨u, by simpa [decoWordAt] using hu, m, h1, h2⟩
  · rw [DecoProgram.word_of_length_le _ (Nat.le_of_not_lt hj)] at ht
    exact absurd ht List.not_mem_nil

variable {loT : Letter → Fin RT.letters} {untyped : Fin RT.letters → Fin R₀.letters}
  (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a) (vals : ℕ → RT.Perms)
  (act : H → RT.Perms → RT.Perms) (κ : ℕ → H)

/-- **A typed term with no duplication referring to the empty node and to typed copies of the nodes of a set has the
same value at two readings of the decorations whose starts agree at the labels and letters of the words of those
nodes** (Lemmas 13.25, 14.34 and 14.37), both readings starting dual letters alike. -/
theorem den_tdReading_congr_on (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
    (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x)) (hun : ∀ l a, untyped (T.lo l a) = a)
    (D₀ D₁ : DecoReading R₀) (P : DecoProgram) (good : ℕ → Prop)
    (h1 : ∀ lab x, (D₁.start lab (lo (dualLetter x))).val = (D₁.start lab (lo x)).val)
    (h0 : ∀ lab x, (D₀.start lab (lo (dualLetter x))).val = (D₀.start lab (lo x)).val)
    (hag : ∀ i, good i → ∀ u ∈ P.word i, (D₁.start u.2.1 (lo u.1)).val = (D₀.start u.2.1 (lo u.1)).val)
    (σ : DecoSel RT RT.Perms) (hσ : RefsIn (fun j => j = 0 ∨ (j ≠ 0 ∧ good (addrNode H j))) σ)
    (hnd : NoDupRef σ) :
    DecoSel.den (typedDecoProgram T lo tl P) (tdReading D₁ loT untyped hcount vals P act κ) σ =
      DecoSel.den (typedDecoProgram T lo tl P) (tdReading D₀ loT untyped hcount vals P act κ) σ := by
  have hut : ∀ x m, untyped (loT (tl x m)) = lo x := fun x m => by rw [hlo, hun]
  have hud : ∀ x m, untyped (loT (dualLetter (tl x m))) = lo (dualLetter x) := fun x m => by
    rw [← hdual, hut]
  refine den_start_congr_on (typedDecoProgram T lo tl P) (tdReading D₀ loT untyped hcount vals P act κ)
    (tdReading D₁ loT untyped hcount vals P act κ).start _ ?_ σ hσ hnd
  intro j hj t ht
  rcases hj with rfl | ⟨hj0, hg⟩
  · rw [word_typedDecoProgram_zero] at ht
    exact absurd ht List.not_mem_nil
  obtain ⟨u, hu, m, e1, e2⟩ := mem_word_typedDecoProgram_node T hmate hdual P j t ht
  have hv := hag _ hg u hu
  constructor
  · apply Fin.ext
    show ((D₁.start t.2.1 (untyped (loT t.1))) : ℕ) = (D₀.start t.2.1 (untyped (loT t.1)) : ℕ)
    rw [e1, e2, hut]
    exact hv
  · apply Fin.ext
    show ((D₁.start t.2.1 (untyped (loT (DecoLetter.dual t).1))) : ℕ) =
      (D₀.start t.2.1 (untyped (loT (DecoLetter.dual t).1)) : ℕ)
    have e3 : (DecoLetter.dual t).1 = dualLetter (tl u.1 m) := by
      rw [← e1]
      rfl
    rw [e3, e2, hud, h1, h0]
    exact hv

end Typed

/-! ## Pruning keeps the references -/

section Prune

variable {L : ExactFieldPresentation} {RT : RecordDatum L} (PT : DecoProgram)

/-- **Pruning keeps the references in a set.** -/
theorem refsIn_pruneSel (good : ℕ → Prop) : ∀ σ : DecoSel RT RT.Perms, RefsIn good σ → RefsIn good (pruneSel PT σ)
  | .lit _, _ => trivial
  | .ref a m b, h => by
      unfold pruneSel
      split_ifs
      · trivial
      · exact h
  | .cat x y, h => ⟨refsIn_pruneSel good x h.1, refsIn_pruneSel good y h.2⟩
  | .dupRef _ _ _ _, _ => trivial

end Prune

/-! ## Four terms keyed jointly at another reading -/

section Par4

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {readers : Fin R₀.letters → ℕ} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act readers hreaders τ)
  (st : ℕ × ℕ → H × Fin R₀.letters) (tw : ℕ → H) (P : DecoProgram)
  (Γ : Subgroup (RT.Perms ⋊[actHom hτ.act hτ.mul] H)) {q : ℕ} (hq : RT.slotWidth ≤ q)
  {op : Fin q → Fin q → Fin q → Fin q} (hop : TwistOperation (RT.sortFrame hq Finset.univ) op)
  (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
  (κ κ' : ℕ → H)

/-- **Four terms keyed jointly at a reading lift stay keyed jointly at a second reading of the first tuple** whose
terms are those of the first reading at the terms with no duplication referring to the nodes of a set, when the first
of the four refers only to them: the keying reads the reading only through the terms at the first tuple. -/
theorem Par4.of_den_on (good : ℕ → Prop) {pv pv' : Fin 4 → ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H}
    {D₀ D₀' : Fin 4 → DecoReading R₀}
    (hden : ∀ σ : DecoSel RT RT.Perms, RefsIn good σ → NoDupRef σ →
      DecoSel.den (typedDecoProgram T lo tl P) (tdReading (D₀' 0) loT untyped hcount (fun h => (pv' 0 h).left) P act
        κ') σ =
      DecoSel.den (typedDecoProgram T lo tl P) (tdReading (D₀ 0) loT untyped hcount (fun h => (pv 0 h).left) P act κ)
        σ)
    {l : H} {σ : Fin 4 → DecoSel RT RT.Perms}
    (h : Par4 lo tl loT hτ st tw P Γ hq hop pv D₀ untyped hcount κ l σ) :
    RefsIn good (σ 0) → NoDupRef (σ 0) → Par4 lo tl loT hτ st tw P Γ hq hop pv' D₀' untyped hcount κ' l σ := by
  induction h with
  | lit hs => intro _ _; exact Par4.lit hs
  | ref hk => intro _ _; exact Par4.ref hk
  | @cat l x y _ _ ihx ihy =>
      intro hr hn
      have hr' : RefsIn good (x 0) ∧ RefsIn good (y 0) := hr
      have hn' : NoDupRef (x 0) ∧ NoDupRef (y 0) := hn
      refine Par4.cat (ihx hr'.1 hn'.1) ?_
      rw [hden (x 0) hr'.1 hn'.1]
      exact ihy hr'.2 hn'.2

end Par4

/-! ## The facts of a word node at another reading -/

section Nodes

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {readers : Fin R₀.letters → ℕ} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act readers hreaders τ)
  (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
  (hun : ∀ x, RT.readerCount x = readers (untyped x)) {Context : Type} {bits : BitEncoding Context} {q : ℕ}
  (arity : Context → ℕ) (st : Context → ℕ × ℕ → H × Fin R₀.letters) (tw : Context → ℕ → H)
  (P P' : Context → DecoProgram) (Γ : Context → Subgroup (RT.Perms ⋊[actHom hτ.act hτ.mul] H))
  (hq : RT.slotWidth ≤ q) {op : Fin q → Fin q → Fin q → Fin q} (hop : TwistOperation (RT.sortFrame hq Finset.univ) op)
  (pv pv' : (x : Context) → (Fin (arity x) → Fin q) → ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H)
  (D₀ D₀' : (x : Context) → (Fin (arity x) → Fin q) → DecoReading R₀) (κ κ' : Context → ℕ → H)
  (𝔻 : (x : Context) → (Fin (arity x) → Fin q) → Prop)
  (visP : Program ((Context × List (Fin q)) × ℕ) (H × List (Tok RT × (H × H)) × List (Tok RT × (H × H)))
    (prodBitEncoding (prodBitEncoding bits (listBitEncoding (finBitEncoding q))) NB)
    (prodBitEncoding (liftBits H) (prodBitEncoding (aToksBits RT H) (aToksBits RT H))))
  (tabP : Program Context (List (H × H)) bits (liftTableBits H))

/-- **The facts of a word node hold at a second reading of the decorations** of an equal program whose terms of the
typed program are those of the first at every tuple of the domain, at the terms with no duplication referring to the
nodes of a set, when the terms of the node refer only to them (Lemmas 14.36 and 14.37): the token data, the
duplications and the letters of the terms do not involve the reading, and four terms keyed jointly stay keyed jointly
(`Par4.of_den_on`, the pruned terms referring to the same nodes). -/
theorem TermNodeFacts.of_den_on (good : Context → ℕ → Prop) (x : Context) (p : ℕ) (nd : TermNodeData arity x)
    (hP : ∀ x, P' x = P x)
    (hden : ∀ z, 𝔻 x z → ∀ σ : DecoSel RT RT.Perms, RefsIn (good x) σ → NoDupRef σ →
      DecoSel.den (typedDecoProgram T lo tl (P x)) (tdReading (D₀' x z) loT untyped hcount
        (fun h => (pv' x z h).left) (P x) act (κ' x)) σ =
      DecoSel.den (typedDecoProgram T lo tl (P x)) (tdReading (D₀ x z) loT untyped hcount
        (fun h => (pv x z h).left) (P x) act (κ x)) σ)
    (hrefs : ∀ z, 𝔻 x z → RefsIn (good x) (nd.σin z) ∧ RefsIn (good x) (nd.σout z))
    (hf : TermNodeFacts lo tl loT hτ untyped hcount hun arity st tw P Γ hq hop pv D₀ κ 𝔻 visP tabP x p nd) :
    TermNodeFacts lo tl loT hτ untyped hcount hun arity st tw P' Γ hq hop pv' D₀' κ' 𝔻 visP tabP x p nd := by
  obtain rfl : P' = P := funext hP
  exact
    { vis := hf.vis
      noDupIn := hf.noDupIn
      noDupOut := hf.noDupOut
      letIn := fun z hz => by
        rw [hden z hz _ (hrefs z hz).1 (hf.noDupIn z hz)]
        exact hf.letIn z hz
      letOut := fun z hz => by
        rw [hden z hz _ (hrefs z hz).2 (hf.noDupOut z hz)]
        exact hf.letOut z hz
      parIn := fun zs hzs h3 => Par4.of_den_on lo tl loT hτ (st x) (tw x) (P' x) (Γ x) hq hop untyped hcount
        (κ x) (κ' x) (good x) (hden (zs 0) (hzs 0)) (hf.parIn zs hzs h3)
        (refsIn_pruneSel _ (good x) _ (hrefs (zs 0) (hzs 0)).1) (noDupRef_pruneSel _ _ (hf.noDupIn _ (hzs 0)))
      parOut := fun zs hzs h3 => Par4.of_den_on lo tl loT hτ (st x) (tw x) (P' x) (Γ x) hq hop untyped hcount
        (κ x) (κ' x) (good x) (hden (zs 0) (hzs 0)) (hf.parOut zs hzs h3)
        (refsIn_pruneSel _ (good x) _ (hrefs (zs 0) (hzs 0)).2) (noDupRef_pruneSel _ _ (hf.noDupOut _ (hzs 0))) }

end Nodes

end SymPlGH.Record.Direct
