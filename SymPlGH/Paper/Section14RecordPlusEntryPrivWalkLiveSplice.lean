module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxBands

/-!
# Chains across the holes of a matched context (Section 14.10, Lemma 14.47; proof of Lemma 14.23)

A letter of the first filling of a context lies in a common subterm or in exactly one hole (`offAt_or_ctxHole`,
`offAt_not_ctxHole`, `ctxHole_unique`). A chain of letters leaving a hole leaves it by a band from a letter of its
boundary (`chainSplitRun`). The boundary letters of a hole are its letters of the source and of the target by place
(`holeBnd`); entering a hole at a letter of its source the band moves the letter by the site (`holeCorr`).

When every chain inside a hole between two boundary letters has a chain with share steps inside the second site
between the boundary letters at the same places with the same move up to the moves by the sites at the two ends
(the hypothesis `hseg`), every chain of letters of the first filling between two letters of common subterms is a chain
with share steps of the second filling between the corresponding letters with the same move (`letterChain_splice`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

section Basics

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L}

/-- **The boundary letter of a site** at a place: of its source (`true`) or of its target (`false`). -/
def holeBnd (ws : WordProgram) (e : CExpr R₀.signature) (oE : ℕ) : Bool → ℕ → Option (ℕ × ℕ)
  | true, j => ((runSrc ws e oE)[j]?).map Prod.fst
  | false, j => ((runTgt ws e oE)[j]?).map Prod.fst

theorem movesPerm_append : ∀ (A B : List (RT.Perms × Option (Fin RT.letters))),
    movesPerm (A ++ B) = movesPerm B * movesPerm A
  | [], B => by simp [movesPerm]
  | m :: A, B => by simp only [List.cons_append, movesPerm, movesPerm_append A B, mul_assoc]

end Basics

section Corr

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms)
  (X : CompressedExpansion R₀.signature) (ws : WordProgram)

/-- **The move of a boundary letter by its site**: entering at a letter of the source, the moves of the letter down to
its leaf inside the site; at the target nothing. -/
def holeCorr (ρE : H) (e : CExpr R₀.signature) (vbE : ℕ) (y : List (Fin d)) : Bool → ℕ → Equiv.Perm ℕ
  | true, j => movesPerm (srcMoves T code act (inPC T X ws) (outPC T X ws) X ws ρE e vbE y j)
  | false, _ => 1

end Corr

section Holes

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {X : CompressedExpansion R₀.signature} {ws : WordProgram}

/-- **A letter of a common subterm is in no hole.** -/
theorem offAt_not_ctxHole {K : SiteCtx R₀.signature} {vb vb' : ℕ} {ρ : H} {o o' : ℕ} {e e' : CExpr R₀.signature}
    {vbE vbE' : ℕ} {ρE : H} {oE oE' : ℕ} (hH : CtxHole T X ws K vb vb' ρ o o' e e' vbE vbE' ρE oE oE') :
    ∀ {p : ℕ}, K.OffAt o p → oE ≤ p → p < oE + leafCount e → False := by
  induction hH with
  | here => intro p hp; exact hp.elim
  | compL hH ih =>
      intro p hp h1 h2
      have := hH.range
      rcases hp with hp | hp
      · exact ih hp h1 h2
      · have := hp.range; omega
  | compR hH ih =>
      intro p hp h1 h2
      have := hH.range
      rcases hp with hp | hp
      · have := hp.range; omega
      · exact ih hp h1 h2
  | tensorL hH ih =>
      intro p hp h1 h2
      have := hH.range
      rcases hp with hp | hp
      · exact ih hp h1 h2
      · have := hp.range; omega
  | tensorR hH ih =>
      intro p hp h1 h2
      have := hH.range
      rcases hp with hp | hp
      · have := hp.range; omega
      · exact ih hp h1 h2

/-- **One hole at a letter.** -/
theorem ctxHole_unique {K : SiteCtx R₀.signature} {vb vb' : ℕ} {ρ : H} {o o' : ℕ} {e₁ e₁' : CExpr R₀.signature}
    {vb₁ vb₁' : ℕ} {ρ₁ : H} {o₁ o₁' : ℕ} (h₁ : CtxHole T X ws K vb vb' ρ o o' e₁ e₁' vb₁ vb₁' ρ₁ o₁ o₁') :
    ∀ {e₂ e₂' : CExpr R₀.signature} {vb₂ vb₂' : ℕ} {ρ₂ : H} {o₂ o₂' : ℕ},
      CtxHole T X ws K vb vb' ρ o o' e₂ e₂' vb₂ vb₂' ρ₂ o₂ o₂' → ∀ {p : ℕ}, o₁ ≤ p → p < o₁ + leafCount e₁ →
      o₂ ≤ p → p < o₂ + leafCount e₂ →
      e₂ = e₁ ∧ e₂' = e₁' ∧ vb₂ = vb₁ ∧ vb₂' = vb₁' ∧ ρ₂ = ρ₁ ∧ o₂ = o₁ ∧ o₂' = o₁' := by
  induction h₁ with
  | here =>
      intro e₂ e₂' vb₂ vb₂' ρ₂ o₂ o₂' h₂ p _ _ _ _
      cases h₂
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | compL hH ih =>
      intro e₂ e₂' vb₂ vb₂' ρ₂ o₂ o₂' h₂ p a1 a2 a3 a4
      have := hH.range
      cases h₂ with
      | compL h₂ => exact ih h₂ a1 a2 a3 a4
      | compR h₂ => have := h₂.range; omega
  | compR hH ih =>
      intro e₂ e₂' vb₂ vb₂' ρ₂ o₂ o₂' h₂ p a1 a2 a3 a4
      have := hH.range
      cases h₂ with
      | compL h₂ => have := h₂.range; omega
      | compR h₂ => exact ih h₂ a1 a2 a3 a4
  | tensorL hH ih =>
      intro e₂ e₂' vb₂ vb₂' ρ₂ o₂ o₂' h₂ p a1 a2 a3 a4
      have := hH.range
      cases h₂ with
      | tensorL h₂ => exact ih h₂ a1 a2 a3 a4
      | tensorR h₂ => have := h₂.range; omega
  | tensorR hH ih =>
      intro e₂ e₂' vb₂ vb₂' ρ₂ o₂ o₂' h₂ p a1 a2 a3 a4
      have := hH.range
      cases h₂ with
      | tensorL h₂ => have := h₂.range; omega
      | tensorR h₂ => exact ih h₂ a1 a2 a3 a4

/-- **A letter of the first filling lies in a common subterm or in a hole.** -/
theorem offAt_or_ctxHole : ∀ (K : SiteCtx R₀.signature) (vb vb' : ℕ) (ρ : H) (o o' p : ℕ), o ≤ p →
    p < o + leafCount K.fillL → K.OffAt o p ∨ ∃ (e e' : CExpr R₀.signature) (vbE vbE' : ℕ) (ρE : H) (oE oE' : ℕ),
      CtxHole T X ws K vb vb' ρ o o' e e' vbE vbE' ρE oE oE' ∧ oE ≤ p ∧ p < oE + leafCount e
  | .leaf _, _, _, _, _, _, _, h1, h2 => Or.inl ⟨h1, h2⟩
  | .hole e e', vb, vb', ρ, o, o', _, h1, h2 => Or.inr ⟨e, e', vb, vb', ρ, o, o', .here, h1, h2⟩
  | .comp f g, vb, vb', ρ, o, o', p, h1, h2 => by
      by_cases hp : p < o + leafCount f.fillL
      · rcases offAt_or_ctxHole f vb vb' ρ o o' p h1 hp with h | ⟨e, e', a, b, c, oE, oE', hH, h3, h4⟩
        · exact Or.inl (Or.inl h)
        · exact Or.inr ⟨e, e', a, b, c, oE, oE', .compL hH, h3, h4⟩
      · rcases offAt_or_ctxHole g (vb + nVars f.fillL) (vb' + nVars f.fillR) ρ (o + leafCount f.fillL)
          (o' + leafCount f.fillR) p (by omega) (by simp only [SiteCtx.fillL, leafCount] at h2; omega) with
          h | ⟨e, e', a, b, c, oE, oE', hH, h3, h4⟩
        · exact Or.inl (Or.inr h)
        · exact Or.inr ⟨e, e', a, b, c, oE, oE', .compR hH, h3, h4⟩
  | .tensor f g, vb, vb', ρ, o, o', p, h1, h2 => by
      by_cases hp : p < o + leafCount f.fillL
      · rcases offAt_or_ctxHole f vb vb' (permLift (outPC T X ws g.fillL) ρ) o o' p h1 hp with
          h | ⟨e, e', a, b, c, oE, oE', hH, h3, h4⟩
        · exact Or.inl (Or.inl h)
        · exact Or.inr ⟨e, e', a, b, c, oE, oE', .tensorL hH, h3, h4⟩
      · rcases offAt_or_ctxHole g (vb + nVars f.fillL) (vb' + nVars f.fillR) ρ (o + leafCount f.fillL)
          (o' + leafCount f.fillR) p (by omega) (by simp only [SiteCtx.fillL, leafCount] at h2; omega) with
          h | ⟨e, e', a, b, c, oE, oE', hH, h3, h4⟩
        · exact Or.inl (Or.inr h)
        · exact Or.inr ⟨e, e', a, b, c, oE, oE', .tensorR hH, h3, h4⟩

end Holes

section Runs

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} {ws : WordProgram}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop}

/-- **A chain from a letter of a set to a letter out of it leaves the set at a step**: it runs inside the set to a
letter `v`, steps from `v` to a letter `w` out of the set, and goes on. -/
theorem chainSplitRun (In : ℕ × ℕ → Prop) {c : CExpr R₀.signature} :
    ∀ (s : List (FlowStep × Bool)) (u z : ℕ × ℕ), In u → ¬ In z → LetterChainOK ws passes c u s z →
      ∃ (s₁ : List (FlowStep × Bool)) (v : ℕ × ℕ) (st : FlowStep) (dir : Bool) (w : ℕ × ℕ)
        (s₂ : List (FlowStep × Bool)), s = s₁ ++ (st, dir) :: s₂ ∧ In v ∧
        LetterChainIn (ws := ws) (passes := passes) In c u s₁ v ∧
        LetterChainOK ws passes c v [(st, dir)] w ∧ ¬ In w ∧ LetterChainOK ws passes c w s₂ z
  | [], u, z, hu, hz, h => absurd ((show u = z from h) ▸ hu) hz
  | (st, dir) :: rest, u, z, hu, hz, h => by
      obtain ⟨u₁, hs, hr⟩ : ∃ u₁, (if dir then StepJoins ws passes c st u u₁ else StepJoins ws passes c st u₁ u) ∧
          LetterChainOK ws passes c u₁ rest z := by
        cases dir with
        | true => obtain ⟨u₁, h1, h2⟩ := h; exact ⟨u₁, h1, h2⟩
        | false => obtain ⟨u₁, h1, h2⟩ := h; exact ⟨u₁, h1, h2⟩
      have hstep : LetterChainOK ws passes c u [(st, dir)] u₁ := by
        cases dir with
        | true => exact ⟨u₁, hs, rfl⟩
        | false => exact ⟨u₁, hs, rfl⟩
      by_cases h₁ : In u₁
      · obtain ⟨s₁, v, st', dir', w, s₂, rfl, hv, hin, hst, hw, hs₂⟩ := chainSplitRun In rest u₁ z h₁ hz hr
        refine ⟨(st, dir) :: s₁, v, st', dir', w, s₂, rfl, hv, ?_, hst, hw, hs₂⟩
        cases dir with
        | true => exact ⟨u₁, h₁, hs, hin⟩
        | false => exact ⟨u₁, h₁, hs, hin⟩
      · exact ⟨[], u, st, dir, u₁, rest, rfl, hu, rfl, hstep, h₁, hr⟩

end Runs

section Ranges

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} {ws : WordProgram}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop}

theorem holeBnd_range {e : CExpr R₀.signature} {oE : ℕ} {b : Bool} {j : ℕ} {x : ℕ × ℕ}
    (h : holeBnd ws e oE b j = some x) : oE ≤ x.1 ∧ x.1 < oE + leafCount e := by
  cases b with
  | true =>
      obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h
      exact runSrc_range ws e oE w (List.mem_of_getElem? hw)
  | false =>
      obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h
      exact runTgt_range ws e oE w (List.mem_of_getElem? hw)

/-- **The letters joined by a step are letters of the expression.** -/
theorem stepJoins_range {c : CExpr R₀.signature} {st : FlowStep} {a b : ℕ × ℕ}
    (h : StepJoins ws passes c st a b) : a.1 < leafCount c ∧ b.1 < leafCount c := by
  cases st with
  | band i k =>
      obtain ⟨Tl, Sr, hi, hT, hS⟩ := h
      have h1 := compPairs_range c 0 _ (List.mem_of_getElem? hi) a (List.mem_append_left _ (List.mem_of_getElem? hT))
      have h2 := compPairs_range c 0 _ (List.mem_of_getElem? hi) b (List.mem_append_right _ (List.mem_of_getElem? hS))
      omega
  | cross o j =>
      obtain ⟨l, s, t, hm, -, -, rfl, rfl⟩ := h
      have := leavesFrom_fst_bounds c 0 hm
      simp only at this ⊢
      omega
  | read o =>
      obtain ⟨⟨a', ha⟩, rfl, rfl⟩ := h
      rcases ha with ha | ha
      · have := leavesFrom_fst_bounds c 0 ha; simp only at this ⊢; omega
      · have := leavesFrom_fst_bounds c 0 (freeSelects_mem_leaves c 0 ha); simp only at this ⊢; omega

/-- A crossing and a reader join two letters of one leaf. -/
theorem stepJoins_fst_of_not_band {c : CExpr R₀.signature} {st : FlowStep} {a b : ℕ × ℕ}
    (h : StepJoins ws passes c st a b) (hb : ∀ i k, st ≠ .band i k) : a.1 = b.1 := by
  cases st with
  | band i k => exact absurd rfl (hb i k)
  | cross o j => obtain ⟨l, s, t, -, -, -, rfl, rfl⟩ := h; rfl
  | read o => obtain ⟨-, rfl, rfl⟩ := h; rfl

end Ranges

section Runs'

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} {ws : WordProgram}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop}

/-- **A chain from a letter of a set stays in the set, or leaves it at a step** (as `chainSplitRun`). -/
theorem chainSplitRun' (In : ℕ × ℕ → Prop) {c : CExpr R₀.signature} (s : List (FlowStep × Bool)) (u z : ℕ × ℕ)
    (hu : In u) (h : LetterChainOK ws passes c u s z) :
    LetterChainIn (ws := ws) (passes := passes) In c u s z ∨
      ∃ (s₁ : List (FlowStep × Bool)) (v : ℕ × ℕ) (st : FlowStep) (dir : Bool) (w : ℕ × ℕ)
        (s₂ : List (FlowStep × Bool)), s = s₁ ++ (st, dir) :: s₂ ∧ In v ∧
        LetterChainIn (ws := ws) (passes := passes) In c u s₁ v ∧
        LetterChainOK ws passes c v [(st, dir)] w ∧ ¬ In w ∧ LetterChainOK ws passes c w s₂ z := by
  induction s generalizing u with
  | nil => exact Or.inl h
  | cons p rest ih =>
      obtain ⟨st, dir⟩ := p
      obtain ⟨u₁, hs, hr⟩ : ∃ u₁, (if dir then StepJoins ws passes c st u u₁ else StepJoins ws passes c st u₁ u) ∧
          LetterChainOK ws passes c u₁ rest z := by
        cases dir with
        | true => obtain ⟨u₁, h1, h2⟩ := h; exact ⟨u₁, h1, h2⟩
        | false => obtain ⟨u₁, h1, h2⟩ := h; exact ⟨u₁, h1, h2⟩
      have hstep : LetterChainOK ws passes c u [(st, dir)] u₁ := by
        cases dir with
        | true => exact ⟨u₁, hs, rfl⟩
        | false => exact ⟨u₁, hs, rfl⟩
      by_cases h₁ : In u₁
      · rcases ih u₁ h₁ hr with hin | ⟨s₁, v, st', dir', w, s₂, rfl, hv, hin, hst, hw, hs₂⟩
        · left
          cases dir with
          | true => exact ⟨u₁, h₁, hs, hin⟩
          | false => exact ⟨u₁, h₁, hs, hin⟩
        · right
          refine ⟨(st, dir) :: s₁, v, st', dir', w, s₂, rfl, hv, ?_, hst, hw, hs₂⟩
          cases dir with
          | true => exact ⟨u₁, h₁, hs, hin⟩
          | false => exact ⟨u₁, h₁, hs, hin⟩
      · exact Or.inr ⟨[], u, st, dir, u₁, rest, rfl, hu, rfl, hstep, h₁, hr⟩

end Runs'

section Free

variable {n : ℕ} {S : CouponSignature n}

/-- **The second sites of the holes are no occurrence, selection, identity or selection beside an identity.** -/
def SiteCtx.HolesNotAtoms : SiteCtx S → Prop
  | .leaf _ => True
  | .hole _ e' => (∀ k, e' ≠ .occ k) ∧ (∀ ls, e' ≠ .select ls) ∧ (∀ w, e' ≠ .identity w) ∧
      ∀ ls w, e' ≠ .tensor (.select ls) (.identity w)
  | .comp f g => f.HolesNotAtoms ∧ g.HolesNotAtoms
  | .tensor f g => f.HolesNotAtoms ∧ g.HolesNotAtoms

theorem SiteCtx.fillR_atom {K : SiteCtx S} (hK : K.HolesNotAtoms)
    (h : (∃ k, K.fillR = .occ k) ∨ (∃ ls, K.fillR = .select ls) ∨ ∃ w, K.fillR = .identity w) :
    K.fillL = K.fillR := by
  cases K with
  | leaf c => rfl
  | hole e e' =>
      obtain ⟨h1, h2, h3, -⟩ := hK
      rcases h with ⟨k, hk⟩ | ⟨ls, hk⟩ | ⟨w, hk⟩
      · exact absurd hk (h1 k)
      · exact absurd hk (h2 ls)
      · exact absurd hk (h3 w)
  | comp f g => rcases h with ⟨_, hk⟩ | ⟨_, hk⟩ | ⟨_, hk⟩ <;> cases hk
  | tensor f g => rcases h with ⟨_, hk⟩ | ⟨_, hk⟩ | ⟨_, hk⟩ <;> cases hk

/-- A composite of two contexts read at an occurrence in the second filling is read at one in the first. -/
theorem selAfterOcc_ctx {f g : SiteCtx S} (hf : f.HolesNotAtoms) (hg : g.HolesNotAtoms)
    (h : selAfterOcc f.fillR g.fillR = true) : selAfterOcc f.fillL g.fillL = true := by
  have hfo : ∃ k, f.fillR = .occ k := by
    unfold selAfterOcc at h
    split at h <;> first | exact ⟨_, by assumption⟩ | cases h
  obtain ⟨k, hk⟩ := hfo
  have ef := SiteCtx.fillR_atom hf (Or.inl ⟨k, hk⟩)
  rw [ef, hk]
  rw [hk] at h
  cases hg' : g with
  | leaf c => subst hg'; exact h
  | hole e e' =>
      subst hg'
      obtain ⟨-, h2, -, h4⟩ := hg
      simp only [SiteCtx.fillR] at h
      exfalso
      cases e' with
      | select ls => exact h2 ls rfl
      | tensor a b =>
          cases a <;> cases b <;> simp [selAfterOcc] at h
          exact h4 _ _ rfl
      | _ => simp [selAfterOcc] at h
  | comp a b => subst hg'; simp [SiteCtx.fillR, selAfterOcc] at h
  | tensor a b =>
      subst hg'
      obtain ⟨ha, hb⟩ := hg
      simp only [SiteCtx.fillR, SiteCtx.fillL] at h ⊢
      have hs : ∃ ls, a.fillR = .select ls := by
        cases h1 : a.fillR <;> rw [h1] at h <;> simp [selAfterOcc] at h ⊢
      obtain ⟨ls, hls⟩ := hs
      have hi : ∃ w, b.fillR = .identity w := by
        cases h1 : b.fillR <;> rw [hls, h1] at h <;> simp [selAfterOcc] at h ⊢
      obtain ⟨w, hw⟩ := hi
      rw [SiteCtx.fillR_atom ha (Or.inr (Or.inl ⟨ls, hls⟩)), SiteCtx.fillR_atom hb (Or.inr (Or.inr ⟨w, hw⟩)), hls, hw]
      rfl

/-- **A free selection of a common subterm stays free in the second filling.** -/
theorem freeSelects_ctx : ∀ (K : SiteCtx S), K.HolesNotAtoms → ∀ (o o' p : ℕ) (d : CExpr S), K.OffAt o p →
    (p, d) ∈ freeSelects K.fillL o → (K.offMap o o' p, d) ∈ freeSelects K.fillR o'
  | .leaf c, _, o, o', p, d, hp, h => by
      show (p - o + o', d) ∈ freeSelects c o'
      rw [freeSelects_offShift c o o']
      exact List.mem_map.mpr ⟨_, h, rfl⟩
  | .hole _ _, _, _, _, _, _, hp, _ => hp.elim
  | .comp f g, hK, o, o', p, d, hp, h => by
      simp only [SiteCtx.fillL, SiteCtx.fillR, freeSelects] at h ⊢
      rcases hp with hp | hp
      · have hr := hp.range
        simp only [SiteCtx.offMap, if_pos hr.2]
        rcases List.mem_append.mp h with h | h
        · exact List.mem_append_left _ (freeSelects_ctx f hK.1 o o' p d hp h)
        · split at h
          · simp at h
          · have := (leavesFrom_fst_bounds g.fillL _ (freeSelects_mem_leaves g.fillL _ h)).1
            simp only at this; omega
      · have hr := hp.range
        simp only [SiteCtx.offMap, if_neg (show ¬ p < o + leafCount f.fillL by omega)]
        rcases List.mem_append.mp h with h | h
        · have := (leavesFrom_fst_bounds f.fillL _ (freeSelects_mem_leaves f.fillL _ h)).2
          simp only at this; omega
        · split at h
          · simp at h
          · rename_i hsel
            have hsel' : selAfterOcc f.fillR g.fillR = false := by
              cases h' : selAfterOcc f.fillR g.fillR
              · rfl
              · exact absurd (selAfterOcc_ctx hK.1 hK.2 h') (by simp [hsel])
            rw [hsel']
            exact List.mem_append_right _ (freeSelects_ctx g hK.2 _ _ p d hp h)
  | .tensor f g, hK, o, o', p, d, hp, h => by
      simp only [SiteCtx.fillL, SiteCtx.fillR, freeSelects] at h ⊢
      rcases hp with hp | hp
      · have hr := hp.range
        simp only [SiteCtx.offMap, if_pos hr.2]
        rcases List.mem_append.mp h with h | h
        · exact List.mem_append_left _ (freeSelects_ctx f hK.1 o o' p d hp h)
        · have := (leavesFrom_fst_bounds g.fillL _ (freeSelects_mem_leaves g.fillL _ h)).1
          simp only at this; omega
      · have hr := hp.range
        simp only [SiteCtx.offMap, if_neg (show ¬ p < o + leafCount f.fillL by omega)]
        rcases List.mem_append.mp h with h | h
        · have := (leavesFrom_fst_bounds f.fillL _ (freeSelects_mem_leaves f.fillL _ h)).2
          simp only at this; omega
        · exact List.mem_append_right _ (freeSelects_ctx g hK.2 _ _ p d hp h)

end Free

section Vars

variable {n : ℕ} {S : CouponSignature n}

/-- **The variable in the second filling of a variable of a common subterm**, its letter at the leaf `p`. -/
def SiteCtx.varMap : SiteCtx S → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | .leaf _, vb, vb', _, _, v => v - vb + vb'
  | .hole _ _, _, _, _, _, v => v
  | .comp f g, vb, vb', o, p, v => if p < o + leafCount f.fillL then f.varMap vb vb' o p v
      else g.varMap (vb + nVars f.fillL) (vb' + nVars f.fillR) (o + leafCount f.fillL) p v
  | .tensor f g, vb, vb', o, p, v => if p < o + leafCount f.fillL then f.varMap vb vb' o p v
      else g.varMap (vb + nVars f.fillL) (vb' + nVars f.fillR) (o + leafCount f.fillL) p v

theorem varLetters_bounds_gen : ∀ (c : CExpr S) (vb o : ℕ) (x : ℕ × ℕ) (v : ℕ), (x, v) ∈ varLetters c vb o →
    o ≤ x.1 ∧ x.1 < o + leafCount c ∧ vb ≤ v
  | .comp f g, vb, o, x, v, h => by
      rcases List.mem_append.mp h with h | h
      · have := varLetters_bounds_gen f vb o x v h; simp only [leafCount]; omega
      · have := varLetters_bounds_gen g _ _ x v h; simp only [leafCount]; omega
  | .tensor f g, vb, o, x, v, h => by
      rcases List.mem_append.mp h with h | h
      · have := varLetters_bounds_gen f vb o x v h; simp only [leafCount]; omega
      · have := varLetters_bounds_gen g _ _ x v h; simp only [leafCount]; omega
  | .read _, vb, o, x, v, h => by
      simp only [varLetters, List.mem_singleton, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; simp [leafCount]
  | .select ls, vb, o, x, v, h => by
      simp only [varLetters, List.mem_map, List.mem_range, Prod.mk.injEq] at h
      obtain ⟨j, -, rfl, rfl⟩ := h; simp [leafCount]
  | .occ _, _, _, _, _, h | .table _ _ _, _, _, _, _, h | .identity _, _, _, _, _, h | .cup _, _, _, _, _, h
  | .cap _, _, _, _, _, h => by simp [varLetters] at h

theorem varLetters_shift : ∀ (c : CExpr S) (vb vb' o o' : ℕ),
    varLetters c vb' o' = (varLetters c vb o).map fun e => ((e.1.1 - o + o', e.1.2), e.2 - vb + vb')
  | .comp f g, vb, vb', o, o' => by
      simp only [varLetters, List.map_append]
      rw [varLetters_shift f vb vb' o o', varLetters_shift g (vb + nVars f) (vb' + nVars f) (o + leafCount f)
        (o' + leafCount f)]
      congr 1
      refine List.map_congr_left fun e he => ?_
      have := varLetters_bounds_gen g _ _ e.1 e.2 he
      simp only [Prod.mk.injEq]
      exact ⟨⟨by omega, trivial⟩, by omega⟩
  | .tensor f g, vb, vb', o, o' => by
      simp only [varLetters, List.map_append]
      rw [varLetters_shift f vb vb' o o', varLetters_shift g (vb + nVars f) (vb' + nVars f) (o + leafCount f)
        (o' + leafCount f)]
      congr 1
      refine List.map_congr_left fun e he => ?_
      have := varLetters_bounds_gen g _ _ e.1 e.2 he
      simp only [Prod.mk.injEq]
      exact ⟨⟨by omega, trivial⟩, by omega⟩
  | .read _, vb, vb', o, o' => by simp [varLetters]
  | .select ls, vb, vb', o, o' => by
      simp only [varLetters, List.map_map]
      refine List.map_congr_left fun j _ => ?_
      simp only [Function.comp_apply, Prod.mk.injEq]
      simp
      omega
  | .occ _, _, _, _, _ | .table _ _ _, _, _, _, _ | .identity _, _, _, _, _ | .cup _, _, _, _, _
  | .cap _, _, _, _, _ => by simp [varLetters]

/-- **The letter of a variable of a common subterm is the letter of its variable in the second filling.** -/
theorem varLetters_ctx : ∀ (K : SiteCtx S) (vb vb' o o' : ℕ) (x : ℕ × ℕ) (v : ℕ), K.OffAt o x.1 →
    (x, v) ∈ varLetters K.fillL vb o →
    ((K.offMap o o' x.1, x.2), K.varMap vb vb' o x.1 v) ∈ varLetters K.fillR vb' o'
  | .leaf c, vb, vb', o, o', x, v, _, h => by
      show ((x.1 - o + o', x.2), v - vb + vb') ∈ varLetters c vb' o'
      rw [varLetters_shift c vb vb' o o']
      exact List.mem_map.mpr ⟨(x, v), h, rfl⟩
  | .hole _ _, _, _, _, _, _, _, hp, _ => hp.elim
  | .comp f g, vb, vb', o, o', x, v, hp, h => by
      simp only [SiteCtx.fillL, SiteCtx.fillR, varLetters] at h ⊢
      rcases hp with hp | hp
      · have hr := hp.range
        simp only [SiteCtx.offMap, SiteCtx.varMap, if_pos hr.2]
        rcases List.mem_append.mp h with h | h
        · exact List.mem_append_left _ (varLetters_ctx f vb vb' o o' x v hp h)
        · have := varLetters_bounds_gen _ _ _ x v h; omega
      · have hr := hp.range
        simp only [SiteCtx.offMap, SiteCtx.varMap, if_neg (show ¬ x.1 < o + leafCount f.fillL by omega)]
        rcases List.mem_append.mp h with h | h
        · have := varLetters_bounds_gen _ _ _ x v h; omega
        · exact List.mem_append_right _ (varLetters_ctx g _ _ _ _ x v hp h)
  | .tensor f g, vb, vb', o, o', x, v, hp, h => by
      simp only [SiteCtx.fillL, SiteCtx.fillR, varLetters] at h ⊢
      rcases hp with hp | hp
      · have hr := hp.range
        simp only [SiteCtx.offMap, SiteCtx.varMap, if_pos hr.2]
        rcases List.mem_append.mp h with h | h
        · exact List.mem_append_left _ (varLetters_ctx f vb vb' o o' x v hp h)
        · have := varLetters_bounds_gen _ _ _ x v h; omega
      · have hr := hp.range
        simp only [SiteCtx.offMap, SiteCtx.varMap, if_neg (show ¬ x.1 < o + leafCount f.fillL by omega)]
        rcases List.mem_append.mp h with h | h
        · have := varLetters_bounds_gen _ _ _ x v h; omega
        · exact List.mem_append_right _ (varLetters_ctx g _ _ _ _ x v hp h)

end Vars

end SymPlGH.Paper.Section14Record
