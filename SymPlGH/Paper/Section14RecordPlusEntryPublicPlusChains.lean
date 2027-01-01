module

public import SymPlGH.Paper.Section14RecordPlusEntryLiveWitnessChains
public import SymPlGH.Paper.Section14RecordPlusEntryValuesLetterChains

/-!
# Chains of letters across added readers (Section 14.10, Lemmas 14.46 and 14.47;
Lemma 14.37)

Two expressions agree leaf by leaf except that some identities on a one-letter port of the first are readers of
that letter in the second (`ReadSub`). The leaf addresses are the same. An identity has one common letter at its
input and output; the reader in its place has two, joined by its reader step. So a chain of letters of the first
expression gives a chain of the second, the reader steps inserted where the chain crosses from one side of such a
leaf to the other (`chain_readSub`). The tuple of the first is the tuple of the second without the variables of the
added readers (`restrictY`); the top labels, hence the moves of the bands, agree (`compMoves_readSub`), and the
inserted reader steps move nothing, so both chains move positions alike.

At a reading of the second expression witnessed at its interfaces (`PosWit`), the masked positions at the letters
(`WitFacts`) carry the masked witnessed output at the target letters of every leaf (`exists_witFacts_masks`). A
letter that carries a position is therefore read unsummed (`tgtUnsummed_of_masks`). Hence at an added reader whose
letter is not summed, reached by a chain of the first expression from the reader of a text variable, the label read
is the slot of that variable moved along the chain (`readSub_addedReader_val`): the masked position at the leaf
letter of the added reader, read at its input and output alike.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## Expressions with added readers -/

section Syntax

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} (X : CompressedExpansion R₀.signature) (ws : WordProgram)

/-- **Two expressions that agree except at added readers**: leaf by leaf the same leaf, or an identity on a port of
one letter in the first and the reader of that letter in the second. -/
inductive ReadSub : CExpr R₀.signature → CExpr R₀.signature → Prop
  | same {c : CExpr R₀.signature} : IsLeafC c → ReadSub c c
  | added {q : ℕ × Bool} {b : Fin R₀.letters} : (portWordAt ws q).map X.letterOf = [b] →
      ReadSub (.identity q) (.read b)
  | comp {f g f' g' : CExpr R₀.signature} : ReadSub f f' → ReadSub g g' → ReadSub (.comp f g) (.comp f' g')
  | tensor {f g f' g' : CExpr R₀.signature} : ReadSub f f' → ReadSub g g' → ReadSub (.tensor f g) (.tensor f' g')

/-- **The tuple of the first expression** read from a tuple of the second: the variables of the added readers
removed. -/
def restrictY {α : Type} : CExpr R₀.signature → CExpr R₀.signature → List α → List α
  | .comp f g, .comp f' g', y => restrictY f f' (y.take (nVars f')) ++ restrictY g g' (y.drop (nVars f'))
  | .tensor f g, .tensor f' g', y => restrictY f f' (y.take (nVars f')) ++ restrictY g g' (y.drop (nVars f'))
  | .identity _, .read _, _ => []
  | _, _, y => y

/-- The letter `x` of the first expression and the letter `p` of the second at its place: the same letter, or, at an
added reader, the letter of its output in place of the common letter of the identity. -/
def LetCorr (Lv : List (ℕ × CExpr R₀.signature)) (x p : ℕ × ℕ) : Prop :=
  p = x ∨ (x.2 = 0 ∧ p = (x.1, 1) ∧ ∃ b, (x.1, CExpr.read b) ∈ Lv)

variable {X ws}

theorem restrictY_leaf {α : Type} {c : CExpr R₀.signature} (hc : IsLeafC c) (y : List α) : restrictY c c y = y := by
  cases c with
  | comp f g => exact absurd rfl (hc.1 f g)
  | tensor f g => exact absurd rfl (hc.2 f g)
  | _ => rfl

theorem leavesFrom_leafC {c : CExpr R₀.signature} (hc : IsLeafC c) (o : ℕ) : leavesFrom c o = [(o, c)] := by
  cases c with
  | comp f g => exact absurd rfl (hc.1 f g)
  | tensor f g => exact absurd rfl (hc.2 f g)
  | _ => rfl

theorem leafCount_leafC {c : CExpr R₀.signature} (hc : IsLeafC c) : leafCount c = 1 := by
  cases c with
  | comp f g => exact absurd rfl (hc.1 f g)
  | tensor f g => exact absurd rfl (hc.2 f g)
  | _ => rfl

theorem compPairs_leafC {c : CExpr R₀.signature} (hc : IsLeafC c) (o : ℕ) : compPairs ws c o = [] := by
  cases c with
  | comp f g => exact absurd rfl (hc.1 f g)
  | tensor f g => exact absurd rfl (hc.2 f g)
  | _ => rfl

theorem port_length_of_added {q : ℕ × Bool} {b : Fin R₀.letters} (h : (portWordAt ws q).map X.letterOf = [b]) :
    (portWordAt ws q).length = 1 := by
  simpa using congrArg List.length h

theorem ReadSub.nVars_eq_add {f g : CExpr R₀.signature} : nVars (.comp f g) = nVars f + nVars g ∧
    nVars (.tensor f g) = nVars f + nVars g := by
  simp [nVars, CExpr.varKinds]

theorem ReadSub.length_restrictY {α : Type} : ∀ {c₁ c₂ : CExpr R₀.signature}, ReadSub X ws c₁ c₂ →
    ∀ y : List α, y.length = nVars c₂ → (restrictY c₁ c₂ y).length = nVars c₁
  | _, _, .same hc, y, hy => by rw [restrictY_leaf hc]; exact hy
  | _, _, .added _, _, _ => rfl
  | _, _, .comp (f := f) (g := g) (f' := f') (g' := g') hf hg, y, hy => by
      have hy' : y.length = nVars f' + nVars g' := by rw [hy]; exact ReadSub.nVars_eq_add.1
      simp only [restrictY, List.length_append]
      rw [hf.length_restrictY _ (by simp; omega), hg.length_restrictY _ (by simp; omega)]
      exact ReadSub.nVars_eq_add.1.symm
  | _, _, .tensor (f := f) (g := g) (f' := f') (g' := g') hf hg, y, hy => by
      have hy' : y.length = nVars f' + nVars g' := by rw [hy]; exact ReadSub.nVars_eq_add.2
      simp only [restrictY, List.length_append]
      rw [hf.length_restrictY _ (by simp; omega), hg.length_restrictY _ (by simp; omega)]
      exact ReadSub.nVars_eq_add.2.symm

theorem ReadSub.letters : ∀ {c₁ c₂ : CExpr R₀.signature}, ReadSub X ws c₁ c₂ →
    inLettersC X ws c₁ = inLettersC X ws c₂ ∧ outLettersC X ws c₁ = outLettersC X ws c₂
  | _, _, .same _ => ⟨rfl, rfl⟩
  | _, _, .added h => ⟨h, h⟩
  | _, _, .comp hf hg => ⟨hf.letters.1, hg.letters.2⟩
  | _, _, .tensor hf hg => by
      simp only [inLettersC, outLettersC]
      rw [hf.letters.1, hf.letters.2, hg.letters.1, hg.letters.2]
      exact ⟨rfl, rfl⟩

theorem ReadSub.inLen_eq {c₁ c₂ : CExpr R₀.signature} (h : ReadSub X ws c₁ c₂) : inLen ws c₁ = inLen ws c₂ := by
  rw [← length_inLettersC X ws c₁, ← length_inLettersC X ws c₂, h.letters.1]

theorem ReadSub.leafCount_eq : ∀ {c₁ c₂ : CExpr R₀.signature}, ReadSub X ws c₁ c₂ → leafCount c₁ = leafCount c₂
  | _, _, .same _ => rfl
  | _, _, .added _ => rfl
  | _, _, .comp hf hg => by simp only [leafCount]; rw [hf.leafCount_eq, hg.leafCount_eq]
  | _, _, .tensor hf hg => by simp only [leafCount]; rw [hf.leafCount_eq, hg.leafCount_eq]

theorem ReadSub.runSrc_eq : ∀ {c₁ c₂ : CExpr R₀.signature}, ReadSub X ws c₁ c₂ → ∀ o, runSrc ws c₁ o = runSrc ws c₂ o
  | _, _, .same _, _ => rfl
  | _, _, .added h, o => by simp only [runSrc]; rw [port_length_of_added h]
  | _, _, .comp hf _, o => hf.runSrc_eq o
  | _, _, .tensor hf hg, o => by simp only [runSrc]; rw [hf.runSrc_eq, hg.runSrc_eq, hf.leafCount_eq]

theorem ReadSub.leaves : ∀ {c₁ c₂ : CExpr R₀.signature}, ReadSub X ws c₁ c₂ → ∀ o,
    List.Forall₂ (fun e e' => e.1 = e'.1 ∧ (e.2 = e'.2 ∨ ∃ q b, e.2 = CExpr.identity q ∧ e'.2 = CExpr.read b))
      (leavesFrom c₁ o) (leavesFrom c₂ o)
  | _, _, .same hc, o => by
      rw [leavesFrom_leafC hc]
      exact List.Forall₂.cons ⟨rfl, Or.inl rfl⟩ List.Forall₂.nil
  | _, _, .added _, o => List.Forall₂.cons ⟨rfl, Or.inr ⟨_, _, rfl, rfl⟩⟩ List.Forall₂.nil
  | _, _, .comp hf hg, o => by
      simp only [leavesFrom]
      rw [hf.leafCount_eq]
      exact List.rel_append (hf.leaves o) (hg.leaves _)
  | _, _, .tensor hf hg, o => by
      simp only [leavesFrom]
      rw [hf.leafCount_eq]
      exact List.rel_append (hf.leaves o) (hg.leaves _)

theorem rs_forall₂_mem {α β : Type} {Rl : α → β → Prop} :
    ∀ {l : List α} {l' : List β}, List.Forall₂ Rl l l' → ∀ a ∈ l, ∃ b ∈ l', Rl a b
  | _, _, .nil, _, h => by simp at h
  | _, _, .cons hab ht, a, h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨_, List.mem_cons_self, hab⟩
      · obtain ⟨b, hb, hr⟩ := rs_forall₂_mem ht a h
        exact ⟨b, List.mem_cons_of_mem _ hb, hr⟩

theorem rs_forall₂_getElem? {α β : Type} {Rl : α → β → Prop} :
    ∀ {l : List α} {l' : List β}, List.Forall₂ Rl l l' → ∀ (i : ℕ) (a : α), l[i]? = some a →
      ∃ b, l'[i]? = some b ∧ Rl a b
  | _, _, .nil, _, _, h => by simp at h
  | _, _, .cons hab _, 0, a, h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      exact ⟨_, rfl, hab⟩
  | _, _, .cons _ ht, i + 1, a, h => by
      simp only [List.getElem?_cons_succ] at h ⊢
      exact rs_forall₂_getElem? ht i a h

/-- A leaf of the first expression other than an identity is a leaf of the second. -/
theorem ReadSub.mem_leaves {c₁ c₂ : CExpr R₀.signature} (h : ReadSub X ws c₁ c₂) {o o' : ℕ} {l : CExpr R₀.signature}
    (hm : (o', l) ∈ leavesFrom c₁ o) (hl : ∀ q, l ≠ CExpr.identity q) : (o', l) ∈ leavesFrom c₂ o := by
  obtain ⟨e', he', h1, h2⟩ := rs_forall₂_mem (h.leaves o) _ hm
  rcases h2 with h2 | ⟨q, b, hq, -⟩
  · have : e' = (o', l) := Prod.ext h1.symm h2.symm
    rw [← this]; exact he'
  · exact absurd hq (hl q)

theorem ReadSub.runTgt_rel {Lv : List (ℕ × CExpr R₀.signature)} : ∀ {c₁ c₂ : CExpr R₀.signature},
    ReadSub X ws c₁ c₂ → ∀ o, (∀ e ∈ leavesFrom c₂ o, e ∈ Lv) →
      List.Forall₂ (fun a a' => a.2 = a'.2 ∧ LetCorr Lv a.1 a'.1) (runTgt ws c₁ o) (runTgt ws c₂ o)
  | _, _, .same _, _, _ => List.forall₂_same.mpr fun _ _ => ⟨rfl, Or.inl rfl⟩
  | _, _, .added (b := b) h, o, hL => by
      simp only [runTgt, lettersAt]
      rw [port_length_of_added h]
      refine List.Forall₂.cons ⟨rfl, Or.inr ⟨rfl, rfl, b, hL _ (by simp [leavesFrom])⟩⟩ List.Forall₂.nil
  | _, _, .comp hf hg, o, hL => by
      simp only [runTgt]
      rw [hf.leafCount_eq]
      exact hg.runTgt_rel _ fun e he => hL e (by simp only [leavesFrom, List.mem_append]; exact Or.inr he)
  | _, _, .tensor hf hg, o, hL => by
      simp only [runTgt]
      refine List.rel_append (hf.runTgt_rel o fun e he => hL e ?_) ?_
      · simp only [leavesFrom, List.mem_append]; exact Or.inl he
      · rw [hf.leafCount_eq]
        exact hg.runTgt_rel _ fun e he => hL e (by simp only [leavesFrom, List.mem_append]; exact Or.inr he)

theorem ReadSub.compPairs_rel {Lv : List (ℕ × CExpr R₀.signature)} : ∀ {c₁ c₂ : CExpr R₀.signature},
    ReadSub X ws c₁ c₂ → ∀ o, (∀ e ∈ leavesFrom c₂ o, e ∈ Lv) →
      List.Forall₂ (fun p p' => p.2 = p'.2 ∧ List.Forall₂ (LetCorr Lv) p.1 p'.1) (compPairs ws c₁ o)
        (compPairs ws c₂ o)
  | _, _, .same hc, o, _ => by rw [compPairs_leafC hc]; exact List.Forall₂.nil
  | _, _, .added _, _, _ => List.Forall₂.nil
  | _, _, .comp hf hg, o, hL => by
      have hLf : ∀ e ∈ leavesFrom _ o, e ∈ Lv := fun e he => hL e (by
        simp only [leavesFrom, List.mem_append]; exact Or.inl he)
      have hLg : ∀ e ∈ leavesFrom _ (o + leafCount _), e ∈ Lv := fun e he => hL e (by
        simp only [leavesFrom, List.mem_append]; exact Or.inr he)
      simp only [compPairs]
      refine List.Forall₂.cons ⟨?_, ?_⟩ ?_
      · simp only
        rw [hg.runSrc_eq, hf.leafCount_eq]
      · simp only
        exact List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr
          ((hf.runTgt_rel o hLf).imp fun _ _ h => h.2))
      · rw [hf.leafCount_eq]
        exact List.rel_append (hf.compPairs_rel o hLf) (hg.compPairs_rel _ hLg)
  | _, _, .tensor hf hg, o, hL => by
      have hLf : ∀ e ∈ leavesFrom _ o, e ∈ Lv := fun e he => hL e (by
        simp only [leavesFrom, List.mem_append]; exact Or.inl he)
      have hLg : ∀ e ∈ leavesFrom _ (o + leafCount _), e ∈ Lv := fun e he => hL e (by
        simp only [leavesFrom, List.mem_append]; exact Or.inr he)
      simp only [compPairs]
      rw [hf.leafCount_eq]
      exact List.rel_append (hf.compPairs_rel o hLf) (hg.compPairs_rel _ hLg)

theorem ReadSub.inv_occ {f : CExpr R₀.signature} {k : Fin R₀.signature.coupons} (h : ReadSub X ws f (.occ k)) :
    f = .occ k := by
  cases h; rfl

theorem ReadSub.inv_select {f : CExpr R₀.signature} {ls : List (Fin R₀.letters)} (h : ReadSub X ws f (.select ls)) :
    f = .select ls := by
  cases h; rfl

theorem ReadSub.inv_identity {f : CExpr R₀.signature} {q : ℕ × Bool} (h : ReadSub X ws f (.identity q)) :
    f = .identity q := by
  cases h; rfl

theorem ReadSub.inv_tensor {f a b : CExpr R₀.signature} (h : ReadSub X ws f (.tensor a b)) :
    ∃ a' b', f = .tensor a' b' ∧ ReadSub X ws a' a ∧ ReadSub X ws b' b := by
  cases h with
  | same hc => exact absurd rfl (hc.2 a b)
  | tensor ha hb => exact ⟨_, _, rfl, ha, hb⟩

theorem selAfterOcc_iff (f g : CExpr R₀.signature) : selAfterOcc f g = true ↔
    ∃ k, f = .occ k ∧ ((∃ ls, g = .select ls) ∨ ∃ ls q, g = .tensor (.select ls) (.identity q)) := by
  constructor
  · intro h
    unfold selAfterOcc at h
    split at h
    · exact ⟨_, rfl, Or.inl ⟨_, rfl⟩⟩
    · exact ⟨_, rfl, Or.inr ⟨_, _, rfl⟩⟩
    · exact absurd h (by simp)
  · rintro ⟨k, rfl, ⟨ls, rfl⟩ | ⟨ls, q, rfl⟩⟩ <;> rfl

theorem selAfterOcc_readSub {f₁ f₂ g₁ g₂ : CExpr R₀.signature} (hf : ReadSub X ws f₁ f₂) (hg : ReadSub X ws g₁ g₂)
    (h : selAfterOcc f₂ g₂ = true) : selAfterOcc f₁ g₁ = true := by
  obtain ⟨k, rfl, hg2⟩ := (selAfterOcc_iff f₂ g₂).mp h
  rw [hf.inv_occ, selAfterOcc_iff]
  refine ⟨k, rfl, ?_⟩
  rcases hg2 with ⟨ls, rfl⟩ | ⟨ls, q, rfl⟩
  · exact Or.inl ⟨ls, hg.inv_select⟩
  · obtain ⟨a', b', rfl, ha, hb⟩ := hg.inv_tensor
    rw [ha.inv_select, hb.inv_identity]
    exact Or.inr ⟨ls, q, rfl⟩

theorem ReadSub.mem_freeSelects : ∀ {c₁ c₂ : CExpr R₀.signature}, ReadSub X ws c₁ c₂ → ∀ o e,
    e ∈ freeSelects c₁ o → e ∈ freeSelects c₂ o
  | _, _, .same _, _, _, h => h
  | _, _, .added _, _, _, h => by simp [freeSelects] at h
  | _, _, .comp (f := f₁) (g := g₁) (f' := f₂) (g' := g₂) hf hg, o, e, h => by
      simp only [freeSelects, List.mem_append] at h ⊢
      rcases h with h | h
      · exact Or.inl (hf.mem_freeSelects o e h)
      · right
        by_cases hs : selAfterOcc f₁ g₁ = true
        · rw [if_pos hs] at h; simp at h
        · rw [if_neg hs] at h
          have hs' : ¬ selAfterOcc f₂ g₂ = true := fun h' => hs (selAfterOcc_readSub hf hg h')
          rw [if_neg hs', ← hf.leafCount_eq]
          exact hg.mem_freeSelects _ e h
  | _, _, .tensor hf hg, o, e, h => by
      simp only [freeSelects, List.mem_append] at h ⊢
      rcases h with h | h
      · exact Or.inl (hf.mem_freeSelects o e h)
      · right
        rw [← hf.leafCount_eq]
        exact hg.mem_freeSelects _ e h

/-- **The slices of the two tuples** at the variables of related subexpressions. -/
def SliceRel {α : Type} (c₁ c₂ : CExpr R₀.signature) (vb₁ vb₂ : ℕ) (Y₁ Y₂ : List α) : Prop :=
  vb₂ + nVars c₂ ≤ Y₂.length ∧ (Y₁.drop vb₁).take (nVars c₁) = restrictY c₁ c₂ ((Y₂.drop vb₂).take (nVars c₂))

theorem sliceRel_split {α : Type} {c₁ c₂ f g f' g' : CExpr R₀.signature} (hf : ReadSub X ws f f')
    (hg : ReadSub X ws g g')
    (hr : ∀ z : List α, restrictY c₁ c₂ z = restrictY f f' (z.take (nVars f')) ++ restrictY g g' (z.drop (nVars f')))
    (hn₁ : nVars c₁ = nVars f + nVars g) (hn₂ : nVars c₂ = nVars f' + nVars g') {vb₁ vb₂ : ℕ} {Y₁ Y₂ : List α}
    (h : SliceRel c₁ c₂ vb₁ vb₂ Y₁ Y₂) :
    SliceRel f f' vb₁ vb₂ Y₁ Y₂ ∧ SliceRel g g' (vb₁ + nVars f) (vb₂ + nVars f') Y₁ Y₂ := by
  obtain ⟨hb, he⟩ := h
  rw [hn₂] at hb
  rw [hn₁, hn₂, hr] at he
  have e1 : ((Y₂.drop vb₂).take (nVars f' + nVars g')).take (nVars f') = (Y₂.drop vb₂).take (nVars f') := by
    rw [List.take_take]; congr 1; omega
  have e2 : ((Y₂.drop vb₂).take (nVars f' + nVars g')).drop (nVars f') =
      (Y₂.drop (vb₂ + nVars f')).take (nVars g') := by
    rw [List.drop_take, List.drop_drop]; congr 1; omega
  rw [e1, e2] at he
  have l1 : (restrictY f f' ((Y₂.drop vb₂).take (nVars f'))).length = nVars f :=
    hf.length_restrictY _ (by simp; omega)
  have l2 : (restrictY g g' ((Y₂.drop (vb₂ + nVars f')).take (nVars g'))).length = nVars g :=
    hg.length_restrictY _ (by simp; omega)
  have t1 := congrArg (List.take (nVars f)) he
  have t2 := congrArg (List.drop (nVars f)) he
  rw [List.take_take, Nat.min_eq_left (by omega), List.take_left' l1] at t1
  rw [List.drop_take, List.drop_drop, List.drop_left' l1, Nat.add_sub_cancel_left] at t2
  exact ⟨⟨by omega, t1⟩, ⟨by omega, t2⟩⟩

theorem ReadSub.sliceRel_comp {α : Type} {f g f' g' : CExpr R₀.signature} (hf : ReadSub X ws f f')
    (hg : ReadSub X ws g g') {vb₁ vb₂ : ℕ} {Y₁ Y₂ : List α} (h : SliceRel (.comp f g) (.comp f' g') vb₁ vb₂ Y₁ Y₂) :
    SliceRel f f' vb₁ vb₂ Y₁ Y₂ ∧ SliceRel g g' (vb₁ + nVars f) (vb₂ + nVars f') Y₁ Y₂ :=
  sliceRel_split hf hg (fun _ => rfl) ReadSub.nVars_eq_add.1 ReadSub.nVars_eq_add.1 h

theorem ReadSub.sliceRel_tensor {α : Type} {f g f' g' : CExpr R₀.signature} (hf : ReadSub X ws f f')
    (hg : ReadSub X ws g g') {vb₁ vb₂ : ℕ} {Y₁ Y₂ : List α}
    (h : SliceRel (.tensor f g) (.tensor f' g') vb₁ vb₂ Y₁ Y₂) :
    SliceRel f f' vb₁ vb₂ Y₁ Y₂ ∧ SliceRel g g' (vb₁ + nVars f) (vb₂ + nVars f') Y₁ Y₂ :=
  sliceRel_split hf hg (fun _ => rfl) ReadSub.nVars_eq_add.2 ReadSub.nVars_eq_add.2 h

theorem ReadSub.sliceRel_root {α : Type} {c₁ c₂ : CExpr R₀.signature} (h : ReadSub X ws c₁ c₂) (Y : List α)
    (hY : Y.length = nVars c₂) : SliceRel c₁ c₂ 0 0 (restrictY c₁ c₂ Y) Y := by
  refine ⟨by omega, ?_⟩
  rw [List.drop_zero, List.drop_zero, ← hY, List.take_length, List.take_of_length_le (by
    rw [h.length_restrictY Y hY])]

/-- The values at the letters of the text variables of the first expression are values of the second. -/
theorem ReadSub.mem_varLetters {α : Type} : ∀ {c₁ c₂ : CExpr R₀.signature}, ReadSub X ws c₁ c₂ →
    ∀ {vb₁ vb₂ o : ℕ} {Y₁ Y₂ : List α}, SliceRel c₁ c₂ vb₁ vb₂ Y₁ Y₂ → ∀ x i, (x, i) ∈ varLetters c₁ vb₁ o →
      ∃ i₂, (x, i₂) ∈ varLetters c₂ vb₂ o ∧ Y₂[i₂]? = Y₁[i]?
  | _, _, .same (c := c) hc, vb₁, vb₂, o, Y₁, Y₂, ⟨hb, he⟩, x, i, hm => by
      rw [restrictY_leaf hc] at he
      have key : ∀ j < nVars c, Y₂[vb₂ + j]? = Y₁[vb₁ + j]? := by
        intro j hj
        have := congrArg (fun l : List α => l[j]?) he
        simp only [List.getElem?_take, hj, if_true, List.getElem?_drop] at this
        exact this.symm
      cases c with
      | comp f g => exact absurd rfl (hc.1 f g)
      | tensor f g => exact absurd rfl (hc.2 f g)
      | read a =>
          simp only [varLetters, List.mem_singleton, Prod.mk.injEq] at hm
          obtain ⟨rfl, rfl⟩ := hm
          refine ⟨vb₂, by simp [varLetters], ?_⟩
          simpa using key 0 (by simp [nVars, CExpr.varKinds])
      | select ls =>
          simp only [varLetters, List.mem_map, List.mem_range, Prod.mk.injEq] at hm
          obtain ⟨j, hj, rfl, rfl⟩ := hm
          refine ⟨vb₂ + j, by simp only [varLetters, List.mem_map, List.mem_range]; exact ⟨j, hj, rfl⟩, ?_⟩
          exact key j (by simpa [nVars, CExpr.varKinds] using hj)
      | _ => simp [varLetters] at hm
  | _, _, .added _, _, _, _, _, _, _, _, _, hm => by simp [varLetters] at hm
  | _, _, .comp hf hg, vb₁, vb₂, o, Y₁, Y₂, h, x, i, hm => by
      obtain ⟨h1, h2⟩ := ReadSub.sliceRel_comp hf hg h
      simp only [varLetters, List.mem_append] at hm ⊢
      rcases hm with hm | hm
      · obtain ⟨i₂, hi, he⟩ := hf.mem_varLetters h1 x i hm
        exact ⟨i₂, Or.inl hi, he⟩
      · rw [hf.leafCount_eq] at hm
        obtain ⟨i₂, hi, he⟩ := hg.mem_varLetters h2 x i hm
        exact ⟨i₂, Or.inr hi, he⟩
  | _, _, .tensor hf hg, vb₁, vb₂, o, Y₁, Y₂, h, x, i, hm => by
      obtain ⟨h1, h2⟩ := ReadSub.sliceRel_tensor hf hg h
      simp only [varLetters, List.mem_append] at hm ⊢
      rcases hm with hm | hm
      · obtain ⟨i₂, hi, he⟩ := hf.mem_varLetters h1 x i hm
        exact ⟨i₂, Or.inl hi, he⟩
      · rw [hf.leafCount_eq] at hm
        obtain ⟨i₂, hi, he⟩ := hg.mem_varLetters h2 x i hm
        exact ⟨i₂, Or.inr hi, he⟩

end Syntax

/-! ## The moves of the bands agree -/

section Moves

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms)
  (inProgram outP : CExpr R₀.signature → H) {X : CompressedExpansion R₀.signature} {ws : WordProgram}

/-- The permutations of the nodes depend only on their letters. -/
def PermsByLetters (X : CompressedExpansion R₀.signature) (ws : WordProgram) : Prop :=
  ∀ c c' : CExpr R₀.signature, inLettersC X ws c = inLettersC X ws c' → outLettersC X ws c = outLettersC X ws c' →
    inProgram c = inProgram c' ∧ outP c = outP c'

variable {inProgram outP}

theorem ReadSub.topCL_eq (hio : PermsByLetters inProgram outP X ws) : ∀ {c₁ c₂ : CExpr R₀.signature},
    ReadSub X ws c₁ c₂ → ∀ (z : List (Fin d)) (ρ : H), z.length = nVars c₂ →
      topCL code act inProgram outP c₁ (restrictY c₁ c₂ z) ρ = topCL code act inProgram outP c₂ z ρ
  | _, _, .same hc, z, _, _ => by rw [restrictY_leaf hc]
  | _, _, .added _, _, _, _ => rfl
  | _, _, .comp (f := f) (g := g) (f' := f') (g' := g') hf hg, z, ρ, hz => by
      have hz' : z.length = nVars f' + nVars g' := by rw [hz]; exact ReadSub.nVars_eq_add.1
      have l1 := hf.length_restrictY (z.take (nVars f')) (by simp; omega)
      have hof := hio _ _ hf.letters.1 hf.letters.2
      have hog := hio _ _ hg.letters.1 hg.letters.2
      simp only [topCL, restrictY]
      rw [List.take_left' l1, List.drop_left' l1, hf.topCL_eq hio _ ρ (by simp; omega),
        hg.topCL_eq hio _ ρ (by simp; omega), hof.2, hog.2]
  | _, _, .tensor (f := f) (g := g) (f' := f') (g' := g') hf hg, z, ρ, hz => by
      have hz' : z.length = nVars f' + nVars g' := by rw [hz]; exact ReadSub.nVars_eq_add.2
      have l1 := hf.length_restrictY (z.take (nVars f')) (by simp; omega)
      have hof := hio _ _ hf.letters.1 hf.letters.2
      have hog := hio _ _ hg.letters.1 hg.letters.2
      simp only [topCL, restrictY]
      rw [List.take_left' l1, List.drop_left' l1, hog.2, hof.1, hof.2, hf.topCL_eq hio _ _ (by simp; omega),
        hg.topCL_eq hio _ ρ (by simp; omega)]

theorem ReadSub.srcMoves_eq (hio : PermsByLetters inProgram outP X ws) : ∀ {c₁ c₂ : CExpr R₀.signature},
    ReadSub X ws c₁ c₂ → ∀ (ρ : H) {vb₁ vb₂ : ℕ} {Y₁ Y₂ : List (Fin d)}, SliceRel c₁ c₂ vb₁ vb₂ Y₁ Y₂ → ∀ j,
      srcMoves T code act inProgram outP X ws ρ c₁ vb₁ Y₁ j = srcMoves T code act inProgram outP X ws ρ c₂ vb₂ Y₂ j
  | _, _, .same (c := c) hc, _, _, _, _, _, _, _ => by
      cases c with
      | comp f g => exact absurd rfl (hc.1 f g)
      | tensor f g => exact absurd rfl (hc.2 f g)
      | _ => rfl
  | _, _, .added _, _, _, _, _, _, _, _ => rfl
  | _, _, .comp hf hg, ρ, _, _, _, _, h, j => by
      simp only [srcMoves]
      exact hf.srcMoves_eq hio ρ (ReadSub.sliceRel_comp hf hg h).1 j
  | _, _, .tensor (f := f) (g := g) (f' := f') (g' := g') hf hg, ρ, vb₁, vb₂, Y₁, Y₂, h, j => by
      obtain ⟨h1, h2⟩ := ReadSub.sliceRel_tensor hf hg h
      have hof := hio _ _ hf.letters.1 hf.letters.2
      have hog := hio _ _ hg.letters.1 hg.letters.2
      simp only [srcMoves]
      rw [hf.inLen_eq]
      split_ifs with hj
      · rw [h2.2, hg.topCL_eq code act hio _ ρ (by
          have := h2.1; simp; omega), hf.letters.1, hof.1, hog.2,
          hf.srcMoves_eq hio _ h1 j]
      · exact hg.srcMoves_eq hio ρ h2 _

theorem ReadSub.compMoves_eq (hio : PermsByLetters inProgram outP X ws) : ∀ {c₁ c₂ : CExpr R₀.signature},
    ReadSub X ws c₁ c₂ → ∀ (ρ : H) {vb₁ vb₂ : ℕ} {Y₁ Y₂ : List (Fin d)}, SliceRel c₁ c₂ vb₁ vb₂ Y₁ Y₂ →
      compMoves T code act inProgram outP X ws ρ c₁ vb₁ Y₁ = compMoves T code act inProgram outP X ws ρ c₂ vb₂ Y₂
  | _, _, .same (c := c) hc, _, _, _, _, _, _ => by
      cases c with
      | comp f g => exact absurd rfl (hc.1 f g)
      | tensor f g => exact absurd rfl (hc.2 f g)
      | _ => rfl
  | _, _, .added _, _, _, _, _, _, _ => rfl
  | _, _, .comp hf hg, ρ, _, _, _, _, h => by
      obtain ⟨h1, h2⟩ := ReadSub.sliceRel_comp hf hg h
      simp only [compMoves]
      rw [hf.compMoves_eq hio ρ h1, hg.compMoves_eq hio ρ h2]
      congr 1
      funext k
      exact hg.srcMoves_eq T code act hio ρ h2 k
  | _, _, .tensor hf hg, ρ, _, _, _, _, h => by
      obtain ⟨h1, h2⟩ := ReadSub.sliceRel_tensor hf hg h
      have hog := hio _ _ hg.letters.1 hg.letters.2
      simp only [compMoves]
      rw [hog.2, hf.compMoves_eq hio _ h1, hg.compMoves_eq hio ρ h2]

theorem ReadSub.stepPerm_eq (hio : PermsByLetters inProgram outP X ws) {c₁ c₂ : CExpr R₀.signature}
    (h : ReadSub X ws c₁ c₂) (ρ : H) (Y : List (Fin d)) (hY : Y.length = nVars c₂) (st : FlowStep) (dir : Bool) :
    stepPerm T code act inProgram outP X ws ρ c₁ (restrictY c₁ c₂ Y) st dir =
      stepPerm T code act inProgram outP X ws ρ c₂ Y st dir := by
  have hc := h.compMoves_eq T code act hio ρ (h.sliceRel_root Y hY)
  cases st <;> simp only [stepPerm, stepMoves, bandMoves, hc]

end Moves

/-! ## Chains across added readers -/

section Chains

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {inProgram outP : CExpr R₀.signature → H} {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop}

theorem stepPerm_read (ρ : H) (c : CExpr R₀.signature) (y : List (Fin d)) (o : ℕ) (dir : Bool) :
    stepPerm T code act inProgram outP X ws ρ c y (.read o) dir = 1 := by
  cases dir <;> simp [stepPerm, stepMoves, movesPerm]

/-- **Crossing an added reader** from the letter of one of its sides to the other: its reader step, which moves
nothing. -/
theorem letCorr_bridge (ρ : H) (c : CExpr R₀.signature) (y : List (Fin d)) {x p q : ℕ × ℕ}
    (hp : LetCorr (leavesFrom c 0) x p) (hq : LetCorr (leavesFrom c 0) x q) :
    ∃ pre : List (FlowStep × Bool), LetterChainOK ws passes c p pre q ∧
      chainTransport T code act inProgram outP X ws ρ c y pre = 1 := by
  have hx0 : ∀ z : ℕ × ℕ, z.2 = 0 → z = (z.1, 0) := fun z hz => Prod.ext rfl hz
  rcases hp with hp | ⟨hx, hp, b, hb⟩ <;> rcases hq with hq | ⟨hx', hq, b', hb'⟩
  · exact ⟨[], hp.trans hq.symm, rfl⟩
  · refine ⟨[(.read x.1, false)], ⟨(x.1, 1), ⟨⟨b', Or.inl hb'⟩, rfl, hp.trans (hx0 x hx')⟩, hq.symm⟩, ?_⟩
    simp [chainTransport, stepPerm_read]
  · refine ⟨[(.read x.1, true)], ⟨(x.1, 0), ⟨⟨b, Or.inl hb⟩, hp, rfl⟩, (hq.trans (hx0 x hx)).symm⟩, ?_⟩
    simp [chainTransport, stepPerm_read]
  · exact ⟨[], hp.trans hq.symm, rfl⟩

/-- **A step of the first expression is a step of the second**, between letters at the places of its ends. -/
theorem ReadSub.stepJoins {c₁ c₂ : CExpr R₀.signature} (h : ReadSub X ws c₁ c₂) (st : FlowStep) {x z : ℕ × ℕ}
    (hs : StepJoins ws passes c₁ st x z) :
    ∃ q z₂, LetCorr (leavesFrom c₂ 0) x q ∧ StepJoins ws passes c₂ st q z₂ ∧ LetCorr (leavesFrom c₂ 0) z z₂ := by
  cases st with
  | band i k =>
      obtain ⟨Tl, Sr, hi, hx, hz⟩ := hs
      obtain ⟨⟨Tl₂, Sr₂⟩, hi₂, hS, hT⟩ := rs_forall₂_getElem? (h.compPairs_rel 0 fun e he => he) i _ hi
      simp only at hS hT
      obtain ⟨q, hq, hc⟩ := rs_forall₂_getElem? hT k x hx
      refine ⟨q, z, hc, ⟨Tl₂, Sr₂, hi₂, hq, ?_⟩, Or.inl rfl⟩
      rw [← hS]; exact hz
  | cross o j =>
      obtain ⟨l, s, t, hm, hj, hp, rfl, rfl⟩ := hs
      exact ⟨_, _, Or.inl rfl, ⟨l, s, t, h.mem_leaves hm (fun q e => by cases e), hj, hp, rfl, rfl⟩, Or.inl rfl⟩
  | read o =>
      obtain ⟨⟨a, hm⟩, rfl, rfl⟩ := hs
      refine ⟨_, _, Or.inl rfl, ⟨⟨a, ?_⟩, rfl, rfl⟩, Or.inl rfl⟩
      rcases hm with hm | hm
      · exact Or.inl (h.mem_leaves hm fun q e => by cases e)
      · exact Or.inr (h.mem_freeSelects 0 _ hm)

/-- **A chain of the first expression is a chain of the second** (Lemma 14.47): from a letter at the place of
its start to a letter at the place of its end, the reader steps of the added readers inserted where it crosses
them; both chains move positions alike. -/
theorem ReadSub.chain (hio : PermsByLetters inProgram outP X ws) {c₁ c₂ : CExpr R₀.signature} (h : ReadSub X ws c₁ c₂)
    (ρ : H) (Y : List (Fin d)) (hY : Y.length = nVars c₂) :
    ∀ (s : List (FlowStep × Bool)) (x x' p : ℕ × ℕ), LetterChainOK ws passes c₁ x s x' →
      LetCorr (leavesFrom c₂ 0) x p →
      ∃ (s₂ : List (FlowStep × Bool)) (p' : ℕ × ℕ), LetterChainOK ws passes c₂ p s₂ p' ∧
        LetCorr (leavesFrom c₂ 0) x' p' ∧
        chainTransport T code act inProgram outP X ws ρ c₂ Y s₂ =
          chainTransport T code act inProgram outP X ws ρ c₁ (restrictY c₁ c₂ Y) s
  | [], x, x', p, hc, hp => by
      have e : x = x' := hc
      subst e
      exact ⟨[], p, rfl, hp, rfl⟩
  | (st, true) :: rest, x, x', p, hc, hp => by
      obtain ⟨z, hs, hr⟩ := hc
      obtain ⟨q, z₂, hq, hs₂, hz⟩ := h.stepJoins st hs
      obtain ⟨pre, hpre, hct⟩ := letCorr_bridge (T := T) (code := code) (act := act) (inProgram := inProgram) (outP := outP)
        (X := X) (passes := passes) ρ c₂ Y hp hq
      obtain ⟨s₂, p', hch, hp', hct'⟩ := ReadSub.chain hio h ρ Y hY rest z x' z₂ hr hz
      refine ⟨pre ++ (st, true) :: s₂, p', letterChainOK_append passes c₂ _ _ _ _ _ hpre ⟨z₂, hs₂, hch⟩, hp', ?_⟩
      rw [chainTransport_append code act, hct, mul_one]
      simp only [chainTransport]
      rw [hct', h.stepPerm_eq T code act hio ρ Y hY]
  | (st, false) :: rest, x, x', p, hc, hp => by
      obtain ⟨z, hs, hr⟩ := hc
      obtain ⟨q, x₂, hq, hs₂, hx⟩ := h.stepJoins st hs
      obtain ⟨pre, hpre, hct⟩ := letCorr_bridge (T := T) (code := code) (act := act) (inProgram := inProgram) (outP := outP)
        (X := X) (passes := passes) ρ c₂ Y hp hx
      obtain ⟨s₂, p', hch, hp', hct'⟩ := ReadSub.chain hio h ρ Y hY rest z x' q hr hq
      refine ⟨pre ++ (st, false) :: s₂, p', letterChainOK_append passes c₂ _ _ _ _ _ hpre ⟨q, hs₂, hch⟩, hp', ?_⟩
      rw [chainTransport_append code act, hct, mul_one]
      simp only [chainTransport]
      rw [hct', h.stepPerm_eq T code act hio ρ Y hY]

/-- **Along a chain a letter carries a masked position exactly when its end does.** -/
theorem chain_isSome (ρ : H) (c : CExpr R₀.signature) (y : List (Fin d)) (V : ℕ × ℕ → Option ℕ)
    (hS : ∀ st x x', StepJoins ws passes c st x x' →
      V x' = (V x).map (movesPerm (stepMoves T code act inProgram outP X ws ρ c y st))) :
    ∀ (steps : List (FlowStep × Bool)) (x x' : ℕ × ℕ), LetterChainOK ws passes c x steps x' →
      ((V x).isSome ↔ (V x').isSome)
  | [], x, x', hc => by
      have e : x = x' := hc
      subst e; exact Iff.rfl
  | (st, true) :: rest, x, x', hc => by
      obtain ⟨z, hs, hr⟩ := hc
      rw [← chain_isSome ρ c y V hS rest z x' hr, hS st x z hs, Option.isSome_map]
  | (st, false) :: rest, x, x', hc => by
      obtain ⟨z, hs, hr⟩ := hc
      rw [← chain_isSome ρ c y V hS rest z x' hr, hS st z x hs, Option.isSome_map]

end Chains

/-! ## The masked positions at the target letters of the leaves -/

section Masks

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {sm : Fin R₀.letters → Bool}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms} {inProgram outP : CExpr R₀.signature → H}
  {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount}
  {carries : Fin R₀.signature.coupons → Bool}
  {tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop}
  {tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)}
  {occVal : ℕ → Fin d}

variable (sm X ws) in
/-- **The masked positions at the target letters of the leaves** of an expression whose first leaf is `o`: every
target letter of a leaf carries the mask of some position at its letter. -/
def LeafMasks (c : CExpr R₀.signature) (o : ℕ) (V : ℕ × ℕ → Option ℕ) : Prop :=
  ∀ e ∈ leavesFrom c o, ∀ k (hk : k < (outLettersC X ws e.2).length),
    ∃ m, V ((runTgt ws e.2 e.1).getD k letDflt).1 = maskS sm ((outLettersC X ws e.2)[k]'hk) m

theorem leafMasks_of_witFacts {c : CExpr R₀.signature} (hc : IsLeafC c) {ρ : H} {vb tb o : ℕ} {y t : List (Fin d)}
    {σ σ' : TSel R₀.readerCount} {V : ℕ × ℕ → Option ℕ}
    (h : WitFacts T sm code act inProgram outP X ws letterCup passes tabTurns ρ c vb tb o y t σ σ' V) :
    LeafMasks sm X ws c o V := by
  intro e he k hk
  rw [leavesFrom_leafC hc, List.mem_singleton] at he
  subst he
  exact ⟨_, h.1 k hk⟩

theorem leafMasks_append {f g : CExpr R₀.signature} {o : ℕ} {V : ℕ × ℕ → Option ℕ} (hf : LeafMasks sm X ws f o V)
    (hg : LeafMasks sm X ws g (o + leafCount f) V) (c : CExpr R₀.signature)
    (hc : leavesFrom c o = leavesFrom f o ++ leavesFrom g (o + leafCount f)) : LeafMasks sm X ws c o V := by
  intro e he
  rw [hc, List.mem_append] at he
  rcases he with he | he
  · exact hf e he
  · exact hg e he

/-- **A witnessed reading has masked positions at the target letters of all its leaves** (Lemma 14.47): the
assignment of `exists_witFacts`, glued alike. -/
theorem exists_witFacts_masks (hsmD : ∀ a : Letter, sm (X.letterOf (dualLetter a)) = sm (X.letterOf a))
    (y t : List (Fin d)) :
    ∀ (c : CExpr R₀.signature) (ρ : H) (vb tb o : ℕ) (σ σ' : TSel R₀.readerCount),
    LetTyped X ws c → TablesPassL X ws letterCup tabC tabF passes tabTurns c → CapsReadC X ws letterCup c →
    CrossMask sm X ws passes c →
    WitHyps T sm hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal ρ c vb tb y t σ σ' →
    ∃ v : ℕ × ℕ → Option ℕ, ∀ V : ℕ × ℕ → Option ℕ, (∀ x, o ≤ x.1 → x.1 < o + leafCount c → V x = v x) →
      WitFacts T sm code act inProgram outP X ws letterCup passes tabTurns ρ c vb tb o y t σ σ' V ∧
        LeafMasks sm X ws c o V
  | .comp f g, ρ, vb, tb, o, σ, σ', htyp, hP, hC, hX, h => by
      obtain ⟨μ, -, hf, hg⟩ := witHyps_comp ρ f g vb tb y t σ σ' h
      obtain ⟨vf, Hf⟩ := exists_witFacts_masks hsmD y t f ρ vb tb o σ μ htyp.1 hP.1 hC.1 hX.1 hf
      obtain ⟨vg, Hg⟩ := exists_witFacts_masks hsmD y t g ρ _ _ (o + leafCount f) μ σ' htyp.2.1 hP.2 hC.2 hX.2
        (hg htyp.2.2)
      refine ⟨fun x => if x.1 < o + leafCount f then vf x else vg x, fun V hV => ?_⟩
      have lc : leafCount (CExpr.comp f g) = leafCount f + leafCount g := rfl
      have A := Hf V fun x h1 h2 => by
        rw [hV x h1 (by rw [lc]; omega)]
        exact if_pos h2
      have B := Hg V fun x h1 h2 => by
        rw [hV x (by omega) (by rw [lc]; omega)]
        exact if_neg (by omega)
      exact ⟨witFacts_comp ρ f g vb tb o y t σ μ σ' V htyp.2.2 A.1 B.1, leafMasks_append A.2 B.2 _ rfl⟩
  | .tensor f g, ρ, vb, tb, o, σ, σ', htyp, hP, hC, hX, h => by
      obtain ⟨hl, hf, hg⟩ := witHyps_tensor ρ f g vb tb y t σ σ' h
      obtain ⟨vf, Hf⟩ := exists_witFacts_masks hsmD y t f _ vb tb o _ _ htyp.1 hP.1 hC.1 hX.1 hf
      obtain ⟨vg, Hg⟩ := exists_witFacts_masks hsmD y t g ρ _ _ (o + leafCount f) _ _ htyp.2 hP.2 hC.2 hX.2 hg
      refine ⟨fun x => if x.1 < o + leafCount f then vf x else vg x, fun V hV => ?_⟩
      have lc : leafCount (CExpr.tensor f g) = leafCount f + leafCount g := rfl
      have A := Hf V fun x h1 h2 => by
        rw [hV x h1 (by rw [lc]; omega)]
        exact if_pos h2
      have B := Hg V fun x h1 h2 => by
        rw [hV x (by omega) (by rw [lc]; omega)]
        exact if_neg (by omega)
      exact ⟨witFacts_tensor ρ f g vb tb o y t σ σ' V hl A.1 B.1, leafMasks_append A.2 B.2 _ rfl⟩
  | .occ k₀, ρ, vb, tb, o, σ, σ', htyp, hP, hC, hX, h => by
      obtain ⟨v, E⟩ := exists_witFacts hsmD y t _ ρ vb tb o σ σ' htyp hP hC hX h
      exact ⟨v, fun V hV => ⟨E V hV, leafMasks_of_witFacts ⟨fun _ _ e => (by cases e), fun _ _ e => (by cases e)⟩
        (E V hV)⟩⟩
  | .read a, ρ, vb, tb, o, σ, σ', htyp, hP, hC, hX, h => by
      obtain ⟨v, E⟩ := exists_witFacts hsmD y t _ ρ vb tb o σ σ' htyp hP hC hX h
      exact ⟨v, fun V hV => ⟨E V hV, leafMasks_of_witFacts ⟨fun _ _ e => (by cases e), fun _ _ e => (by cases e)⟩
        (E V hV)⟩⟩
  | .select ls, ρ, vb, tb, o, σ, σ', htyp, hP, hC, hX, h => by
      obtain ⟨v, E⟩ := exists_witFacts hsmD y t _ ρ vb tb o σ σ' htyp hP hC hX h
      exact ⟨v, fun V hV => ⟨E V hV, leafMasks_of_witFacts ⟨fun _ _ e => (by cases e), fun _ _ e => (by cases e)⟩
        (E V hV)⟩⟩
  | .table l s t', ρ, vb, tb, o, σ, σ', htyp, hP, hC, hX, h => by
      obtain ⟨v, E⟩ := exists_witFacts hsmD y t _ ρ vb tb o σ σ' htyp hP hC hX h
      exact ⟨v, fun V hV => ⟨E V hV, leafMasks_of_witFacts ⟨fun _ _ e => (by cases e), fun _ _ e => (by cases e)⟩
        (E V hV)⟩⟩
  | .identity q, ρ, vb, tb, o, σ, σ', htyp, hP, hC, hX, h => by
      obtain ⟨v, E⟩ := exists_witFacts hsmD y t _ ρ vb tb o σ σ' htyp hP hC hX h
      exact ⟨v, fun V hV => ⟨E V hV, leafMasks_of_witFacts ⟨fun _ _ e => (by cases e), fun _ _ e => (by cases e)⟩
        (E V hV)⟩⟩
  | .cup q, ρ, vb, tb, o, σ, σ', htyp, hP, hC, hX, h => by
      obtain ⟨v, E⟩ := exists_witFacts hsmD y t _ ρ vb tb o σ σ' htyp hP hC hX h
      exact ⟨v, fun V hV => ⟨E V hV, leafMasks_of_witFacts ⟨fun _ _ e => (by cases e), fun _ _ e => (by cases e)⟩
        (E V hV)⟩⟩
  | .cap q, ρ, vb, tb, o, σ, σ', htyp, hP, hC, hX, h => by
      obtain ⟨v, E⟩ := exists_witFacts hsmD y t _ ρ vb tb o σ σ' htyp hP hC hX h
      exact ⟨v, fun V hV => ⟨E V hV, leafMasks_of_witFacts ⟨fun _ _ e => (by cases e), fun _ _ e => (by cases e)⟩
        (E V hV)⟩⟩

/-- **A closed witnessed expression has masked positions at its letters and at the target letters of its
leaves.** -/
theorem witFacts_masks_root (hsmD : ∀ a : Letter, sm (X.letterOf (dualLetter a)) = sm (X.letterOf a))
    (c : CExpr R₀.signature) (htyp : LetTyped X ws c) (hP : TablesPassL X ws letterCup tabC tabF passes tabTurns c)
    (hC : CapsReadC X ws letterCup c) (hX : CrossMask sm X ws passes c) (hin : inLettersC X ws c = []) (ρ : H)
    (y t : List (Fin d)) (hy : ReadsRange c y) (ht : t.length = nTurns X ws letterCup c)
    (hw : PosWit T sm hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ c y t [] []) :
    ∃ v : ℕ × ℕ → Option ℕ, WitFacts T sm code act inProgram outP X ws letterCup passes tabTurns ρ c 0 0 0 y t [] [] v ∧
      LeafMasks sm X ws c 0 v := by
  have hd : 0 < d := Nat.pos_of_ne_zero fun hd => by
    subst hd
    exact (code 1).elim0
  have hyl : (y.drop 0).take (nVars c) = y := by rw [List.drop_zero, ← hy.1, List.take_length]
  have htl : (t.drop 0).take (nTurns X ws letterCup c) = t := by rw [List.drop_zero, ← ht, List.take_length]
  have hH : WitHyps T sm hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF
      (fun i => y.getD i ⟨0, hd⟩) ρ c 0 0 y t [] [] := by
    refine ⟨by rw [hin]; rfl, by rw [hy.1]; omega, fun i a hi => ?_, fun i hi => ?_, by
      rw [ht]; exact le_of_eq (Nat.zero_add _), ?_⟩
    · have := hy.2 i a hi
      simpa [slotVal] using this
    · have hil : i < y.length := by
        rw [hy.1]
        exact (List.getElem?_eq_some_iff.mp hi).1
      simp only [Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hil, Option.getD_some]
    · rw [hyl, htl]
      exact hw
  obtain ⟨v, H⟩ := exists_witFacts_masks hsmD y t c ρ 0 0 0 [] [] htyp hP hC hX hH
  exact ⟨v, H v fun _ _ _ => rfl⟩

/-- **A letter carrying a position is read unsummed** at the targets of the leaves. -/
theorem tgtUnsummed_of_masks {c : CExpr R₀.signature} {o : ℕ} {V : ℕ × ℕ → Option ℕ} (hM : LeafMasks sm X ws c o V)
    {x : ℕ × ℕ} (hx : (V x).isSome) : TgtUnsummed sm X ws c o x := by
  intro e he k hk hxk
  obtain ⟨m, hm⟩ := hM e he k hk
  rw [hxk] at hm
  unfold maskS at hm
  by_contra hs
  rw [Bool.not_eq_false] at hs
  rw [if_pos hs] at hm
  rw [hm] at hx
  exact Bool.false_ne_true hx

/-- **The value read at an added reader** (Lemmas 14.46 and 14.47; Lemma 14.37): for a
closed expression typed by letters, whose tables pass their letters and carry their turn slots, whose caps read
their slots and whose tables pass their letters unsummed or summed alike, with summation invariant under duals, at
every reading witnessed at the right lift `ρ` from a text tuple `y` in range, an added reader of an unsummed letter
at the leaf `o` (in place of an identity of the first expression `c₁`) reads the slot of a text variable of `c₁`
moved along a chain of letters of `c₁` from its reader to the letter of the identity, at the tuple of `c₁` read from
`y`. -/
theorem readSub_addedReader_val (hsmD : ∀ a : Letter, sm (X.letterOf (dualLetter a)) = sm (X.letterOf a))
    (hio : PermsByLetters inProgram outP X ws) {c₁ c₂ : CExpr R₀.signature} (hrel : ReadSub X ws c₁ c₂)
    (htyp : LetTyped X ws c₂) (hP : TablesPassL X ws letterCup tabC tabF passes tabTurns c₂)
    (hC : CapsReadC X ws letterCup c₂) (hX : CrossMask sm X ws passes c₂) (hin : inLettersC X ws c₂ = []) (ρ : H)
    (y t : List (Fin d)) (hy : ReadsRange c₂ y) (ht : t.length = nTurns X ws letterCup c₂)
    (hw : PosWit T sm hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ c₂ y t [] [])
    {x₀ : ℕ × ℕ} {i : ℕ} {s : List (FlowStep × Bool)} {o j : ℕ} {b : Fin R₀.letters}
    (h0 : (x₀, i) ∈ varLetters c₁ 0 0) (hch : LetterChainOK ws passes c₁ x₀ s (o, 0))
    (hrd : (o, CExpr.read b) ∈ leavesFrom c₂ 0) (hj : ((o, 1), j) ∈ varLetters c₂ 0 0) (hb : sm b = false) :
    slotVal y j = chainTransport T code act inProgram outP X ws ρ c₁ (restrictY c₁ c₂ y) s
      (slotVal (restrictY c₁ c₂ y) i) := by
  obtain ⟨v, H, hM⟩ := witFacts_masks_root hsmD c₂ htyp hP hC hX hin ρ y t hy ht hw
  have hS := witFacts_step H
  obtain ⟨s₂, p', hch₂, hp', hct⟩ := hrel.chain (T := T) (code := code) (act := act) hio ρ y hy.1 s x₀ (o, 0) x₀
    hch (Or.inl rfl)
  -- the leaf letters of the added reader
  have h01 : v (o, 0) = v (o, 1) := H.2.2.2.2.1 o b (Or.inl hrd)
  have hp'v : v p' = v (o, 1) := by
    rcases hp' with rfl | ⟨-, rfl, -⟩
    · exact h01
    · rfl
  have hsome1 : (v (o, 1)).isSome := by
    obtain ⟨m, hm⟩ := hM _ hrd 0 (by simp [outLettersC])
    have e : ((runTgt ws (CExpr.read (S := R₀.signature) b) o).getD 0 letDflt).1 = (o, 1) := rfl
    rw [e] at hm
    rw [hm]
    simp [outLettersC, maskS, hb]
  have hv1 := H.2.2.2.2.2.1 (o, 1) j hj (tgtUnsummed_of_masks hM hsome1)
  -- the start of the chain
  have hsome0 : (v x₀).isSome := by
    rw [chain_isSome ρ c₂ y v hS s₂ x₀ p' hch₂, hp'v]
    exact hsome1
  obtain ⟨i₂, hi₂, hyi⟩ := hrel.mem_varLetters (hrel.sliceRel_root y hy.1) x₀ i h0
  have hv0 := H.2.2.2.2.2.1 x₀ i₂ hi₂ (tgtUnsummed_of_masks hM hsome0)
  have hend := chain_some ρ c₂ y v hS s₂ x₀ p' _ hch₂ hv0
  rw [hp'v, hv1, hct] at hend
  have e2 : slotVal y i₂ = slotVal (restrictY c₁ c₂ y) i := by simp only [slotVal, hyi]
  rw [← e2]
  exact Option.some.inj hend

end Masks

end SymPlGH.Paper.Section14Record
