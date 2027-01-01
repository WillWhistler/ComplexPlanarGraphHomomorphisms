module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandPaintGood

/-!
# Chains inside a hole from a letter with a corresponding start (Section 14.10, Lemma 14.47; proof of Lemma
14.23)

When every letter of a colouring of a site has the empty colour or the private colour of a corresponding start, a
chain inside the site from a letter joined inside the site to a boundary letter to any letter of the site is a chain
with share steps of the second filling between corresponding starts with the same move (`holeChains_of_colour`): the
colour of the first letter is not empty, so neither is that of the last.

At a hole holding a fixed tensor (a local tensor with its legs, and in the second filling the same legs, the coupon and
its reader layer) the colouring takes the private colours of the corresponding legs at the input legs, and the private
colours of the letters of the target of the reader layer at the output legs, so chains from letters of the hole to
boundary letters are chains with share steps of the second filling from corresponding starts, given the corresponding
starts of the legs (`hsegS_fixed`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

section Rep

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {X X' : CompressedExpansion R₀.signature} {ws ws' : WordProgram}
  {letterCup' : ∀ a : Letter, OExpr R₀.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)]}
  {passes passes' : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {sm : Fin R₀.letters → Bool}
  {tabTurns' : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)} {y y' : List (Fin d)} {ρ : H}
  {c c' e e' : CExpr R₀.signature} {oE oE' iE vbE : ℕ} {ρE : H}

/-- **Chains inside a site between corresponding starts from a colouring with corresponding starts** (Lemma
14.47): a chain inside the site from a letter joined inside the site to a boundary letter is a chain with
share steps of the second filling with the same move between corresponding starts of its two ends. -/
theorem holeChains_of_colour (F : ℕ × ℕ → SiteColour) (Hp Hq : Bool → ℕ → Equiv.Perm ℕ)
    (StartCorr : ℕ × ℕ → ℕ × ℕ → Prop)
    (hp : PosAtL (outPC T X ws) ρ c e oE iE vbE ρE)
    (hP : PaintIn T code act (inPC T X ws) (outPC T X ws) X ws passes y F ρE e vbE oE)
    (hbnd : ∀ (b : Bool) (j : ℕ) (x x' : ℕ × ℕ), holeBnd ws e oE b j = some x → holeBnd ws' e' oE' b j = some x' →
      F x = SiteColour.push (Hp b j * (Hq b j)⁻¹)
        (privColour T code act (inPC T X' ws') (outPC T X' ws') sm X' ws' letterCup' passes' tabTurns' ρ c' y' x'))
    (hrep : ∀ u : ℕ × ℕ, oE ≤ u.1 → u.1 < oE + leafCount e → F u = SiteColour.bot ∨ ∃ u', StartCorr u u' ∧
      F u = privColour T code act (inPC T X' ws') (outPC T X' ws') sm X' ws' letterCup' passes' tabTurns' ρ c' y' u') :
    ∀ (u z : ℕ × ℕ) (s : List (FlowStep × Bool)), oE ≤ u.1 → u.1 < oE + leafCount e →
      (∃ (b : Bool) (j : ℕ) (v v' : ℕ × ℕ) (s₀ : List (FlowStep × Bool)), holeBnd ws e oE b j = some v ∧
        holeBnd ws' e' oE' b j = some v' ∧
        LetterChainIn (ws := ws) (passes := passes) (fun w => oE ≤ w.1 ∧ w.1 < oE + leafCount e) c u s₀ v) →
      LetterChainIn (ws := ws) (passes := passes) (fun w => oE ≤ w.1 ∧ w.1 < oE + leafCount e) c u s z →
      ∃ u' z' s', StartCorr u u' ∧ StartCorr z z' ∧ LetterChainS sm X' ws' letterCup' passes' tabTurns' c' u' s' z' ∧
        chainTransportS T code act (inPC T X' ws') (outPC T X' ws') X' ws' ρ c' y' s' =
          chainTransport T code act (inPC T X ws) (outPC T X ws) X ws ρ c y s := by
  intro u z s h1 h2 ⟨b, j, v, v', s₀, hv, hv', hs₀⟩ hs
  set D := privColour T code act (inPC T X' ws') (outPC T X' ws') sm X' ws' letterCup' passes' tabTurns' ρ c' y'
  have hc₀ := paint_chain hp hP s₀ u v ⟨h1, h2⟩ hs₀
  rw [hbnd b j v v' hv hv'] at hc₀
  have hu : F u ≠ SiteColour.bot := by
    intro hb
    have h0 : SiteColour.push (Hp b j * (Hq b j)⁻¹) (D v') v' (Hq b j * (Hp b j)⁻¹) := by
      show D v' v' (Hq b j * (Hp b j)⁻¹ * (Hp b j * (Hq b j)⁻¹))
      rw [show Hq b j * (Hp b j)⁻¹ * (Hp b j * (Hq b j)⁻¹) = 1 by group]
      exact privColour_self v'
    rw [hc₀, hb] at h0
    exact h0
  obtain ⟨u', hsu, hFu⟩ := (hrep u h1 h2).resolve_left hu
  have hz := letterChainIn_last s u z ⟨h1, h2⟩ hs
  have hcz := paint_chain hp hP s u z ⟨h1, h2⟩ hs
  rw [hFu] at hcz
  rcases hrep z hz.1 hz.2 with hb | ⟨z', hsz, hFz⟩
  · exfalso
    have h0 : SiteColour.push (chainTransport T code act (inPC T X ws) (outPC T X ws) X ws ρ c y s) (D u') u'
        (chainTransport T code act (inPC T X ws) (outPC T X ws) X ws ρ c y s)⁻¹ := by
      show D u' u' ((chainTransport T code act (inPC T X ws) (outPC T X ws) X ws ρ c y s)⁻¹ *
        chainTransport T code act (inPC T X ws) (outPC T X ws) X ws ρ c y s)
      rw [inv_mul_cancel]
      exact privColour_self u'
    rw [← hcz, hb] at h0
    exact h0
  · rw [hFz] at hcz
    have h0 : D z' z' 1 := privColour_self z'
    rw [hcz] at h0
    obtain ⟨t, ht, htt⟩ := h0
    exact ⟨u', z', t, hsu, hsz, ht, by rw [htt, one_mul]⟩

end Rep

section WrapGood

variable {Q : PlusData} (Cat : PlusCatalogue Q) (ws₀ : WordProgram) {RT : RecordDatum Q.L} {H : Type} [Group H]
  {T : LiftedLetters RT Q.R.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {inProgram outP : CExpr Q.R.signature → H} {X : CompressedExpansion Q.R.signature} {ws : WordProgram}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {y : List (Fin d)} {Good : ℕ × ℕ → SiteColour → Prop}

set_option hygiene false in
local notation "𝐏𝐆" => PaintOK T code act inProgram outP X ws passes y Good

theorem leafCount_readsAt_one (lg : ℕ → Letter → CExpr Q.R.signature) :
    ∀ (u : Word) (off : ℕ), (∀ o a, a ∈ u → PaintLegOne ws (lg o a)) →
      leafCount (Cat.readsAt ws₀ lg off u) = u.length + 1
  | [], _, _ => rfl
  | a :: rest, off, h => by
      simp only [PlusCatalogue.readsAt, leafCount]
      rw [leafCount_readsAt_one lg rest (off + 1) (fun o a' ha => h o a' (List.mem_cons_of_mem _ ha))]
      rcases h off a List.mem_cons_self with ⟨b, hb⟩ | ⟨b, hb⟩ | ⟨w, hb, -⟩ <;> rw [hb] <;> simp [leafCount] <;> omega

theorem leaf_readsAt (lg : ℕ → Letter → CExpr Q.R.signature) :
    ∀ (u : Word) (off o : ℕ), (∀ o a, a ∈ u → PaintLegOne ws (lg o a)) → ∀ (j : ℕ) (a : Letter), u[j]? = some a →
      (o + j, lg (off + j) a) ∈ leavesFrom (Cat.readsAt ws₀ lg off u) o
  | [], _, _, _, j, a, h => by simp at h
  | b :: rest, off, o, hl, j, a, h => by
      simp only [PlusCatalogue.readsAt, leavesFrom, List.mem_append]
      have hb := hl off b List.mem_cons_self
      cases j with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at h
          subst h
          left
          rcases hb with ⟨c, hc⟩ | ⟨c, hc⟩ | ⟨w, hc, -⟩ <;> simp [hc, leavesFrom]
      | succ j =>
          right
          simp only [List.getElem?_cons_succ] at h
          have := leaf_readsAt lg rest (off + 1) (o + leafCount (lg off b))
            (fun o' a' ha => hl o' a' (List.mem_cons_of_mem _ ha)) j a h
          have hlc : leafCount (lg off b) = 1 := by
            rcases hb with ⟨c, hc⟩ | ⟨c, hc⟩ | ⟨w, hc, -⟩ <;> rw [hc] <;> rfl
          rw [hlc, show o + 1 + j = o + (j + 1) by omega, show off + 1 + j = off + (j + 1) by omega] at this
          rw [hlc]
          exact this

theorem occFree_readsAt_one (lg : ℕ → Letter → CExpr Q.R.signature) :
    ∀ (u : Word) (off : ℕ), (∀ o a, a ∈ u → PaintLegOne ws (lg o a)) → OccFree (Cat.readsAt ws₀ lg off u) = true
  | [], _, _ => rfl
  | a :: rest, off, h => by
      simp only [PlusCatalogue.readsAt, OccFree, Bool.and_eq_true]
      refine ⟨?_, occFree_readsAt_one lg rest (off + 1) (fun o a' ha => h o a' (List.mem_cons_of_mem _ ha))⟩
      rcases h off a List.mem_cons_self with ⟨b, hb⟩ | ⟨b, hb⟩ | ⟨w, hb, -⟩ <;> rw [hb] <;> rfl

/-- **A local tensor with legs of one letter takes any colours at its two ends**, good at its letters when the colours
passed down its input legs, pulled back up its output legs and at its target are good. -/
theorem paintOK_wrapOcc_good (lg : ℕ → Letter → CExpr Q.R.signature)
    (hemp : (portWordAt ws (Cat.emptyAddr ws₀, false)).length = 0) (hbot : ∀ x, Good x SiteColour.bot)
    (k : Fin Q.R.signature.coupons) (u v : Word) (hu : ∀ o a, a ∈ u → PaintLegOne ws (lg o a))
    (hv : ∀ o a, a ∈ v → PaintLegOne ws (lg o a)) (ρ : H) (vb o : ℕ) (S Tg : ℕ → SiteColour)
    (hGin : ∀ (j : ℕ) (a : Letter), u[j]? = some a →
      Good (o + j, 0) (SiteColour.push (movesPerm (srcMoves T code act inProgram outP X ws ρ (Cat.readsAt ws₀ lg 0 u) vb y j))
        (S j)) ∧
      (((∃ b, lg (0 + j) a = .read b) ∨ ∃ b, lg (0 + j) a = .select [b]) → Good (o + j, 1)
        (SiteColour.push (movesPerm (srcMoves T code act inProgram outP X ws ρ (Cat.readsAt ws₀ lg 0 u) vb y j)) (S j))))
    (hGs : ∀ p < (Q.R.signature.input k).length, Good (o + (u.length + 1), p)
      (SiteColour.push (movesPerm (srcMoves T code act inProgram outP X ws ρ (Cat.readsAt ws₀ lg 0 u) vb y p)) (S p)))
    (hGt : ∀ p < (Q.R.signature.output k).length, Good (o + (u.length + 1), (Q.R.signature.input k).length + p)
      (SiteColour.push (movesPerm (srcMoves T code act inProgram outP X ws ρ (Cat.readsAt ws₀ lg u.length v)
        (vb + nVars (Cat.readsAt ws₀ lg 0 u) + nVars (CExpr.occ (S := Q.R.signature) k)) y p))⁻¹ (Tg p)))
    (hGout : ∀ (j : ℕ) (a : Letter), v[j]? = some a → Good (o + (u.length + 1) + 1 + j, 0) (Tg j) ∧
      (((∃ b, lg (u.length + j) a = .read b) ∨ ∃ b, lg (u.length + j) a = .select [b]) →
        Good (o + (u.length + 1) + 1 + j, 1) (Tg j))) :
    𝐏𝐆 ρ (Cat.wrapOcc ws₀ lg k u v) vb o S Tg := by
  have hlc := leafCount_readsAt_one Cat ws₀ lg u 0 hu
  unfold PlusCatalogue.wrapOcc
  refine paintOK_comp (paintOK_readsAt_good Cat ws₀ lg hemp hbot u 0 hu ρ vb o S _ (fun j => rfl) hGin) ?_
  refine paintOK_comp (W := fun j => SiteColour.push (movesPerm (srcMoves T code act inProgram outP X ws ρ
      (Cat.readsAt ws₀ lg u.length v) (vb + nVars (Cat.readsAt ws₀ lg 0 u) + nVars (CExpr.occ (S := Q.R.signature) k))
      y j))⁻¹ (Tg j))
    (paintOK_occ (fun p hp => by rw [hlc]; exact hGs p hp) (fun p hp => by rw [hlc]; exact hGt p hp) hbot)
    (paintOK_readsAt_good Cat ws₀ lg hemp hbot v u.length hv ρ _ _ _ _ (fun j => by rw [SiteColour.push_push_inv])
      (fun j a hj => by
        rw [hlc]
        simpa [leafCount] using hGout j a hj))

end WrapGood

section FixedHole

theorem runSrc_readsAt_one {Q : PlusData} (Cat : PlusCatalogue Q) (ws₀ ws : WordProgram)
    (lg : ℕ → Letter → CExpr Q.R.signature) :
    ∀ (u : Word) (off o : ℕ), (∀ o a, a ∈ u → PaintLegOne ws (lg o a)) → ∀ (j : ℕ) (a : Letter), u[j]? = some a →
      ((runSrc ws (Cat.readsAt ws₀ lg off u) o)[j]?).map Prod.fst = some (o + j, 0)
  | [], _, _, _, j, a, h => by simp at h
  | b :: rest, off, o, hl, j, a, h => by
      have hb := hl off b List.mem_cons_self
      have hlen : (runSrc ws (lg off b) o).length = 1 := by rw [length_runSrc]; exact paintLegOne_inLen hb
      have hlc : leafCount (lg off b) = 1 := by
        rcases hb with ⟨c, hc⟩ | ⟨c, hc⟩ | ⟨w, hc, -⟩ <;> rw [hc] <;> rfl
      simp only [PlusCatalogue.readsAt, runSrc]
      cases j with
      | zero =>
          rw [List.getElem?_append_left (by omega)]
          rcases hb with ⟨c, hc⟩ | ⟨c, hc⟩ | ⟨w, hc, hw⟩
          · simp [hc, runSrc, lettersAt]
          · simp [hc, runSrc, lettersAt]
          · simp [hc, runSrc, lettersAt, hw]
      | succ j =>
          rw [List.getElem?_append_right (by omega), hlen, show j + 1 - 1 = j by omega]
          simp only [List.getElem?_cons_succ] at h
          rw [runSrc_readsAt_one Cat ws₀ ws lg rest (off + 1) _ (fun o' a' ha => hl o' a' (List.mem_cons_of_mem _ ha))
            j a h, hlc]
          congr 2
          omega

theorem length_runSrc_readsAt_one {Q : PlusData} (Cat : PlusCatalogue Q) (ws₀ ws : WordProgram)
    (lg : ℕ → Letter → CExpr Q.R.signature) (hemp : (portWordAt ws (Cat.emptyAddr ws₀, false)).length = 0) :
    ∀ (u : Word) (off o : ℕ), (∀ o a, a ∈ u → PaintLegOne ws (lg o a)) →
      (runSrc ws (Cat.readsAt ws₀ lg off u) o).length = u.length
  | [], _, _, _ => by simp [PlusCatalogue.readsAt, runSrc, lettersAt, hemp]
  | b :: rest, off, o, hl => by
      simp only [PlusCatalogue.readsAt, runSrc, List.length_append]
      rw [length_runSrc, paintLegOne_inLen (hl off b List.mem_cons_self),
        length_runSrc_readsAt_one Cat ws₀ ws lg hemp rest (off + 1) _ (fun o' a' ha => hl o' a' (List.mem_cons_of_mem _ ha))]
      simp; omega

variable {Q : PlusData} (Cat : PlusCatalogue Q) {RT : RecordDatum Q.L} {H : Type} [Group H]
  {T : LiftedLetters RT Q.R.letters H} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = Q.R.readerCount a}
  {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {couponOutL : H → Fin Q.R.signature.coupons → RT.Perms → TSel Q.R.readerCount → TSel Q.R.readerCount}
  {carries : Fin Q.R.signature.coupons → Bool}
  {X X' : CompressedExpansion Q.R.signature} {ws ws' ws₀ : WordProgram}
  {letterCup : ∀ a : Letter, OExpr Q.R.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {letterCup' : ∀ a : Letter, OExpr Q.R.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)]}
  {tabF tabF' : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel Q.R.readerCount → TSel Q.R.readerCount}
  {y y' t t' : List (Fin d)} {passes passes' : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop}
  {sm : Fin Q.R.letters → Bool} {tabTurns' : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)}
  {K : SiteCtx Q.R.signature} {σ : TSel Q.R.readerCount}

variable (hlo : X'.letterOf = X.letterOf)
  (hM : CtxMatch T hreaders code act couponOutL carries X X' ws ws' letterCup letterCup' tabF tabF' y y' t t' K
    0 0 0 0 1 σ)

set_option hygiene false in
local notation "𝐃" => privColour T code act (inPC T X' ws') (outPC T X' ws') sm X' ws' letterCup' passes' tabTurns' 1
  K.fillR y'

include hlo hM in
/-- **Chains inside a hole holding a fixed tensor from a letter to a boundary letter** (Lemma 14.47; the
hypothesis `hsegS` of `letterChain_splice_start` at the hole): the colours of the input legs are the private colours
of the same legs, those of the output legs the private colours of the letters of the target of the reader layer, so
every chain inside the hole from a letter of the hole to a boundary letter is a chain with share steps of the second
filling from a corresponding start, given the corresponding starts of the legs. -/
theorem hsegS_fixed (hactOne : ∀ t, act t 1 = 1) (StartCorr : ℕ × ℕ → ℕ × ℕ → Prop)
    (lg : ℕ → Letter → CExpr Q.R.signature) (k : Fin Q.R.signature.coupons) (u v : Word)
    (ls : List (Fin Q.R.letters)) {vbE vbE' : ℕ} {ρE : H} {oE oE' : ℕ}
    (hH : CtxHole T X ws K 0 0 1 0 0 (Cat.wrapOcc ws₀ lg k u v)
      (.comp (Cat.readsAt ws₀ lg 0 u) (.comp (.occ k) (.select ls))) vbE vbE' ρE oE oE')
    (hu : ∀ o a, a ∈ u → (∃ b, lg o a = .read b) ∨
      ∃ w, lg o a = .identity w ∧ (portWordAt ws w).length = 1 ∧ (portWordAt ws' w).length = 1)
    (hv : ∀ o a, a ∈ v → PaintLegOne ws (lg o a))
    (hemp : (portWordAt ws (Cat.emptyAddr ws₀, false)).length = 0)
    (hemp' : (portWordAt ws' (Cat.emptyAddr ws₀, false)).length = 0)
    (hSCin : ∀ (j : ℕ) (a : Letter), u[j]? = some a → StartCorr (oE + j, 0) (oE' + j, 0) ∧
      ((∃ b, lg j a = .read b) → StartCorr (oE + j, 1) (oE' + j, 1)))
    (hSCocc : ∀ (p : ℕ) (x' : ℕ × ℕ), StartCorr (oE + (u.length + 1), p) x')
    (hSCout : ∀ (j : ℕ) (z' : ℕ × ℕ),
      holeBnd ws' (.comp (Cat.readsAt ws₀ lg 0 u) (.comp (.occ k) (.select ls))) oE' false j = some z' →
      StartCorr (oE + (u.length + 1) + 1 + j, 0) z' ∧ StartCorr (oE + (u.length + 1) + 1 + j, 1) z') :
    ∀ (x : ℕ × ℕ) (bv : Bool) (jv : ℕ) (z z' : ℕ × ℕ) (s : List (FlowStep × Bool)),
      oE ≤ x.1 → x.1 < oE + leafCount (Cat.wrapOcc ws₀ lg k u v) →
      holeBnd ws (Cat.wrapOcc ws₀ lg k u v) oE bv jv = some z →
      holeBnd ws' (.comp (Cat.readsAt ws₀ lg 0 u) (.comp (.occ k) (.select ls))) oE' bv jv = some z' →
      LetterChainIn (ws := ws) (passes := passes)
        (fun w => oE ≤ w.1 ∧ w.1 < oE + leafCount (Cat.wrapOcc ws₀ lg k u v)) K.fillL x s z →
      ∃ x' s', StartCorr x x' ∧ LetterChainS sm X' ws' letterCup' passes' tabTurns' K.fillR x' s' z' ∧
        (holeCorr T code act X' ws' ρE (.comp (Cat.readsAt ws₀ lg 0 u) (.comp (.occ k) (.select ls))) vbE' y' bv jv)⁻¹ *
          chainTransportS T code act (inPC T X' ws') (outPC T X' ws') X' ws' 1 K.fillR y' s' =
        (holeCorr T code act X ws ρE (Cat.wrapOcc ws₀ lg k u v) vbE y bv jv)⁻¹ *
          chainTransport T code act (inPC T X ws) (outPC T X ws) X ws 1 K.fillL y s := by
  set e := Cat.wrapOcc ws₀ lg k u v with he
  set e' : CExpr Q.R.signature := .comp (Cat.readsAt ws₀ lg 0 u) (.comp (.occ k) (.select ls)) with he'
  have hu1 : ∀ o a, a ∈ u → PaintLegOne ws (lg o a) := fun o a ha => by
    rcases hu o a ha with ⟨b, hb⟩ | ⟨w, hb, hw, -⟩
    · exact Or.inl ⟨b, hb⟩
    · exact Or.inr (Or.inr ⟨w, hb, hw⟩)
  have hu1' : ∀ o a, a ∈ u → PaintLegOne ws' (lg o a) := fun o a ha => by
    rcases hu o a ha with ⟨b, hb⟩ | ⟨w, hb, -, hw⟩
    · exact Or.inl ⟨b, hb⟩
    · exact Or.inr (Or.inr ⟨w, hb, hw⟩)
  obtain ⟨iE, iE', hE, hE'⟩ := posAtL_ctxHole hlo hH hM (PosAtL.refl (outP := outPC T X ws) (ρ := 1) (c := K.fillL))
    (PosAtL.refl (outP := outPC T X' ws') (ρ := 1) (c := K.fillR))
  -- the moves of the legs
  have hM1 : ∀ j, movesPerm (srcMoves T code act (inPC T X ws) (outPC T X ws) X ws ρE (Cat.readsAt ws₀ lg 0 u) vbE y
      j) = 1 := fun j => movesPerm_srcMoves_occFree T code act _ _ X ws hactOne _
    (occFree_readsAt_one Cat ws₀ lg u 0 hu1) ρE vbE y j
  have hM1' : ∀ j, holeCorr T code act X' ws' ρE e' vbE' y' true j = 1 := fun j =>
    movesPerm_srcMoves_occFree T code act _ _ X' ws' hactOne _ (occFree_readsAt_one (ws := ws') Cat ws₀ lg u 0 hu1')
      ρE vbE' y' j
  have hM2 : ∀ j, movesPerm (srcMoves T code act (inPC T X ws) (outPC T X ws) X ws ρE (Cat.readsAt ws₀ lg u.length v)
      (vbE + nVars (Cat.readsAt ws₀ lg 0 u) + nVars (CExpr.occ (S := Q.R.signature) k)) y j) = 1 := fun j =>
    movesPerm_srcMoves_occFree T code act _ _ X ws hactOne _ (occFree_readsAt_one Cat ws₀ lg v _ hv) ρE _ y j
  -- the letters of the source of the second site
  have hxs : ∀ (j : ℕ) (a : Letter), u[j]? = some a → holeBnd ws' e' oE' true j = some (oE' + j, 0) := fun j a h =>
    runSrc_readsAt_one Cat ws₀ ws' lg u 0 oE' hu1' j a h
  have hxn : ∀ j, u.length ≤ j → holeBnd ws' e' oE' true j = none := fun j hj => by
    simp only [he', holeBnd, runSrc]
    rw [List.getElem?_eq_none (by rw [length_runSrc_readsAt_one Cat ws₀ ws' lg hemp' u 0 oE' hu1']; exact hj)]
    rfl
  have hS : ∀ j, holeColoursSrc T code act sm X' ws' letterCup' passes' tabTurns' K.fillR y' e' oE' ρE vbE' j =
      if j < u.length then 𝐃 (oE' + j, 0) else SiteColour.bot := by
    intro j
    by_cases hj : j < u.length
    · obtain ⟨a, ha⟩ : ∃ a, u[j]? = some a := ⟨_, List.getElem?_eq_getElem hj⟩
      simp only [holeColoursSrc, hxs j a ha, hM1', inv_one, SiteColour.push_one, if_pos hj]
    · simp only [holeColoursSrc, hxn j (by omega), if_neg hj]
  -- the reader legs of the second site keep the private colour
  have hrd : ∀ (j : ℕ) (a : Letter) (b : Fin Q.R.letters), u[j]? = some a → lg j a = .read b → 𝐃 (oE' + j, 0) = 𝐃 (oE' + j, 1) := by
    intro j a b ha hb
    have hl := leaf_readsAt (ws := ws') Cat ws₀ lg u 0 oE' hu1' j a ha
    rw [Nat.zero_add, hb] at hl
    have hlG : (oE' + j, CExpr.read b) ∈ leavesFrom K.fillR 0 := by
      refine leavesFrom_posAt hE'.posAt _ ?_
      simp only [he', leavesFrom, List.mem_append]
      exact Or.inl hl
    have hch : LetterChainS sm X' ws' letterCup' passes' tabTurns' K.fillR (oE' + j, 1)
        [(some (.read (oE' + j)), true)] (oE' + j, 0) := ⟨_, ⟨⟨b, Or.inl hlG⟩, rfl, rfl⟩, rfl⟩
    rw [privColour_chain hch]
    simp [chainTransportS, stepPerm, stepMoves, movesPerm, SiteColour.push_one]
  -- the colouring
  have hP := paintOK_wrapOcc_good (Good := fun x C => C = SiteColour.bot ∨ ∃ x', StartCorr x x' ∧ C = 𝐃 x')
    (T := T) (code := code) (act := act) (inProgram := inPC T X ws) (outP := outPC T X ws) (X := X) (passes := passes)
    (y := y) Cat ws₀ lg hemp (fun _ => Or.inl rfl) k u v hu1 hv ρE vbE oE
    (holeColoursSrc T code act sm X' ws' letterCup' passes' tabTurns' K.fillR y' e' oE' ρE vbE')
    (holeColours T code act sm X' ws' letterCup' passes' tabTurns' K.fillR y' e' oE' false)
    (fun j a ha => by
      have hj : j < u.length := (List.getElem?_eq_some_iff.mp ha).1
      rw [hM1, SiteColour.push_one, hS, if_pos hj]
      refine ⟨Or.inr ⟨_, (hSCin j a ha).1, rfl⟩, fun h => ?_⟩
      rw [Nat.zero_add] at h
      rcases hu j a (List.mem_of_getElem? ha) with ⟨b, hb⟩ | ⟨w, hb, -⟩
      · exact Or.inr ⟨_, (hSCin j a ha).2 ⟨b, hb⟩, hrd j a b ha hb⟩
      · rcases h with ⟨c, hc⟩ | ⟨c, hc⟩ <;> rw [hb] at hc <;> cases hc)
    (fun p _ => by
      rw [hM1, SiteColour.push_one, hS]
      split
      · exact Or.inr ⟨_, hSCocc p _, rfl⟩
      · exact Or.inl rfl)
    (fun p _ => by
      rw [hM2, inv_one, SiteColour.push_one]
      unfold holeColours
      split
      · exact Or.inr ⟨_, hSCocc _ _, rfl⟩
      · exact Or.inl rfl)
    (fun j a _ => by
      unfold holeColours
      split
      · rename_i z' hz'
        exact ⟨Or.inr ⟨z', (hSCout j z' hz').1, rfl⟩, fun _ => Or.inr ⟨z', (hSCout j z' hz').2, rfl⟩⟩
      · exact ⟨Or.inl rfl, fun _ => Or.inl rfl⟩)
  obtain ⟨F, ⟨hFt, hFs, hFi⟩, hG⟩ := hP
  refine hsegS_of_colour F (fun b j => holeCorr T code act X ws ρE e vbE y b j)
    (fun b j => holeCorr T code act X' ws' ρE e' vbE' y' b j) StartCorr hE hFi (fun b j x x' hx hx' => ?_) hG
  cases b with
  | false =>
      rw [hFt j x (by simpa [holeBnd] using hx), holeColours_of hx']
      simp only [holeCorr_false, inv_one, mul_one, SiteColour.push_one]
  | true =>
      rw [hFs j x (by simpa [holeBnd] using hx)]
      simp only [holeColoursSrc, hx', holeCorr_true]
      rw [SiteColour.push_push]

end FixedHole

end SymPlGH.Paper.Section14Record
