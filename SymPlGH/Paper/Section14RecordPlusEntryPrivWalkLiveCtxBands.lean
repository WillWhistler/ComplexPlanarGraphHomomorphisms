module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtx

/-!
# The bands of two fillings of a matched context (Section 14.10, Lemma 14.47; proof of Lemma 14.23)

Every band of the first filling of a matched context whose two ends are not in one hole has a band of the second
filling whose ends correspond (`band_ctx`): at a common subterm the same letter in the second filling, at a hole the
letter at the same place of the boundary of the second site. The letter of the source is moved alike, except inside a
hole, where each filling moves it by its own site.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

section Bands

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount}
  {carries : Fin R₀.signature.coupons → Bool}
  {X X' : CompressedExpansion R₀.signature} {ws ws' : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {letterCup' : ∀ a : Letter, OExpr R₀.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)]}
  {tabF tabF' : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount}
  {y y' t t' : List (Fin d)}

variable (hlo : X'.letterOf = X.letterOf)
include hlo

/-- The letters of a target of a matched context correspond at the same place. -/
theorem tgtCorr_runTgt {K : SiteCtx R₀.signature} {vb vb' tb tb' : ℕ} {ρ : H} {σ : TSel R₀.readerCount}
    (hM : CtxMatch T hreaders code act couponOutL carries X X' ws ws' letterCup letterCup' tabF tabF' y y' t t' K
      vb vb' tb tb' ρ σ) (o o' k : ℕ) (x : ℕ × ℕ) (hx : ((runTgt ws K.fillL o).map Prod.fst)[k]? = some x) :
    ∃ x', ((runTgt ws' K.fillR o').map Prod.fst)[k]? = some x' ∧ TgtCorr T X ws ws' K vb vb' ρ o o' x x' := by
  have hl : (runTgt ws' K.fillR o').length = (runTgt ws K.fillL o).length :=
    (length_runTgt_smatch (smatch_of_flowMatch (flowMatch_of_ctxMatch hM)) o o').1
  have hk : k < (runTgt ws K.fillL o).length := by
    have := (List.getElem?_eq_some_iff.mp hx).1; simpa using this
  obtain ⟨zz, hzz⟩ : ∃ zz, (runTgt ws K.fillL o)[k]? = some zz := ⟨_, List.getElem?_eq_getElem hk⟩
  have hzx : zz.1 = x := by
    rw [List.getElem?_map, hzz] at hx; exact Option.some.inj hx
  obtain ⟨x', hx'⟩ : ∃ x', ((runTgt ws' K.fillR o').map Prod.fst)[k]? = some x' :=
    ⟨_, List.getElem?_eq_getElem (by simp [hl, hk])⟩
  refine ⟨x', hx', fun hp => ?_, fun e e' vbE vbE' ρE oE oE' hH h1 h2 => ?_⟩
  · have hc := siteCorr_of_leafIn (leafIn_of_ctxMatch hM (o' := o') hp) x.2
    have := runTgt_corr hc k hx
    rw [hx'] at this
    exact Option.some.inj this
  · obtain ⟨j, hj, hj'⟩ := tgt_ctxHole hlo hH hM k zz hzz (by rw [hzx]; exact h1) (by rw [hzx]; exact h2)
    refine ⟨j, by rw [hj, Option.map_some, hzx], ?_⟩
    rw [← hj', ← List.getElem?_map]
    exact hx'

/-- The letters of a source of a matched context correspond at the same place, with their moves. -/
theorem srcCorr_runSrc {K : SiteCtx R₀.signature} {vb vb' tb tb' : ℕ} {ρ : H} {σ : TSel R₀.readerCount}
    (hM : CtxMatch T hreaders code act couponOutL carries X X' ws ws' letterCup letterCup' tabF tabF' y y' t t' K
      vb vb' tb tb' ρ σ) (o o' k : ℕ) (z : ℕ × ℕ) (hz : ((runSrc ws K.fillL o).map Prod.fst)[k]? = some z) :
    ∃ z', ((runSrc ws' K.fillR o').map Prod.fst)[k]? = some z' ∧
      SrcCorr T code act X X' ws ws' y y' K vb vb' ρ o o' z z'
        (srcMoves T code act (inPC T X ws) (outPC T X ws) X ws ρ K.fillL vb y k)
        (srcMoves T code act (inPC T X' ws') (outPC T X' ws') X' ws' ρ K.fillR vb' y' k) := by
  have hl : (runSrc ws' K.fillR o').length = (runSrc ws K.fillL o).length :=
    (length_runTgt_smatch (smatch_of_flowMatch (flowMatch_of_ctxMatch hM)) o o').2
  have hk : k < (runSrc ws K.fillL o).length := by
    have := (List.getElem?_eq_some_iff.mp hz).1; simpa using this
  obtain ⟨zz, hzz⟩ : ∃ zz, (runSrc ws K.fillL o)[k]? = some zz := ⟨_, List.getElem?_eq_getElem hk⟩
  have hzx : zz.1 = z := by
    rw [List.getElem?_map, hzz] at hz; exact Option.some.inj hz
  obtain ⟨z', hz'⟩ : ∃ z', ((runSrc ws' K.fillR o').map Prod.fst)[k]? = some z' :=
    ⟨_, List.getElem?_eq_getElem (by simp [hl, hk])⟩
  refine ⟨z', hz', fun hp => ?_, fun e e' vbE vbE' ρE oE oE' hH h1 h2 => ?_⟩
  · have hL := leafIn_of_ctxMatch hM (o' := o') hp
    have hc := siteCorr_of_leafIn hL z.2
    have := runSrc_corr hc k hz
    rw [hz'] at this
    refine ⟨Option.some.inj this, ?_⟩
    exact srcMoves_leafIn hlo hL k z.2 (by rw [← List.getElem?_map]; exact hz)
  · obtain ⟨j, hj, hj', A, hA, hA'⟩ :=
      src_ctxHole hlo hH hM k zz hzz (by rw [hzx]; exact h1) (by rw [hzx]; exact h2)
    refine ⟨j, A, by rw [hj, Option.map_some, hzx], ?_, hA, hA'⟩
    rw [← hj', ← List.getElem?_map]
    exact hz'

/-- **A band of the first filling of a matched context whose ends are not in one hole has a band of the second
filling with corresponding ends**, the letter of the source moved alike except inside a hole. -/
theorem band_ctx {K : SiteCtx R₀.signature} {vb vb' tb tb' : ℕ} {ρ : H} {σ : TSel R₀.readerCount}
    (hM : CtxMatch T hreaders code act couponOutL carries X X' ws ws' letterCup letterCup' tabF tabF' y y' t t' K
      vb vb' tb tb' ρ σ) :
    ∀ (o o' i : ℕ) (Tl Sr : List (ℕ × ℕ)) (k : ℕ) (x z : ℕ × ℕ), (compPairs ws K.fillL o)[i]? = some (Tl, Sr) →
      Tl[k]? = some x → Sr[k]? = some z →
      (∀ (e e' : CExpr R₀.signature) (vbE vbE' : ℕ) (ρE : H) (oE oE' : ℕ),
        CtxHole T X ws K vb vb' ρ o o' e e' vbE vbE' ρE oE oE' →
        ¬ (oE ≤ x.1 ∧ x.1 < oE + leafCount e ∧ oE ≤ z.1 ∧ z.1 < oE + leafCount e)) →
      ∃ (i' : ℕ) (Tl' Sr' : List (ℕ × ℕ)) (x' z' : ℕ × ℕ), (compPairs ws' K.fillR o')[i']? = some (Tl', Sr') ∧
        Tl'[k]? = some x' ∧ Sr'[k]? = some z' ∧ TgtCorr T X ws ws' K vb vb' ρ o o' x x' ∧
        SrcCorr T code act X X' ws ws' y y' K vb vb' ρ o o' z z'
          (((compMoves T code act (inPC T X ws) (outPC T X ws) X ws ρ K.fillL vb y).getD i fun _ => []) k)
          (((compMoves T code act (inPC T X' ws') (outPC T X' ws') X' ws' ρ K.fillR vb' y').getD i' fun _ => []) k) := by
  induction hM with
  | @leaf c vb vb' tb tb' ρ σ hs hy ht =>
      intro o o' i Tl Sr k x z hb hT hS _
      have hpe := portsEq_of_sameOK c hs
      refine ⟨i, Tl.map (corrShift o o'), Sr.map (corrShift o o'), corrShift o o' x, corrShift o o' z, ?_, ?_, ?_,
        ⟨fun _ => rfl, fun e e' vbE vbE' ρE oE oE' hH => by cases hH⟩,
        ⟨fun _ => ⟨rfl, ?_⟩, fun e e' vbE vbE' ρE oE oE' hH => by cases hH⟩⟩
      · show (compPairs ws' c o')[i]? = _
        rw [compPairs_shift c o o' hpe, List.getElem?_map]
        simp only [SiteCtx.fillL] at hb
        rw [hb]
        rfl
      · rw [List.getElem?_map, hT]; rfl
      · rw [List.getElem?_map, hS]; rfl
      · show ((compMoves T code act (inPC T X' ws') (outPC T X' ws') X' ws' ρ c vb' y').getD i fun _ => []) k =
          ((compMoves T code act (inPC T X ws) (outPC T X ws) X ws ρ c vb y).getD i fun _ => []) k
        rw [compMoves_sameOK hlo c hs ρ vb vb' y y' hy]
  | @hole e e' vb vb' tb tb' ρ σ _ =>
      intro o o' i Tl Sr k x z hb hT hS hNI
      have h1 := compPairs_range (ws := ws) e o _ (List.mem_of_getElem? hb) x
        (List.mem_append_left _ (List.mem_of_getElem? hT))
      have h2 := compPairs_range (ws := ws) e o _ (List.mem_of_getElem? hb) z
        (List.mem_append_right _ (List.mem_of_getElem? hS))
      exact absurd ⟨h1.1, h1.2, h2.1, h2.2⟩ (hNI e e' vb vb' ρ o o' .here)
  | @comp f g vb vb' tb tb' ρ σ hor hf hg ihf ihg =>
      intro o o' i Tl Sr k x z hb hT hS hNI
      simp only [SiteCtx.fillL, compPairs] at hb
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
          obtain ⟨rfl, rfl⟩ := hb
          obtain ⟨x', hx', hxc⟩ := tgtCorr_runTgt hlo hf o o' k x hT
          obtain ⟨z', hz', hzc⟩ := srcCorr_runSrc hlo hg (o + leafCount f.fillL) (o' + leafCount f.fillR) k z hS
          have hxr : x.1 < o + leafCount f.fillL := by
            obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? hT)
            exact (runTgt_range ws f.fillL o w hw).2
          have hzr : o + leafCount f.fillL ≤ z.1 := by
            obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? hS)
            exact (runSrc_range ws g.fillL _ w hw).1
          refine ⟨0, _, _, x', z', rfl, hx', hz', tgtCorr_compL hxc hxr, ?_⟩
          simp only [SiteCtx.fillL, SiteCtx.fillR, compMoves, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
            Option.getD_some]
          exact srcCorr_compR hzc hzr
      | succ i =>
          rw [List.getElem?_cons_succ] at hb
          have e1 := length_compMoves T code act (inPC T X ws) (outPC T X ws) X ws ρ f.fillL vb y o
          have e2 := length_compMoves T code act (inPC T X' ws') (outPC T X' ws') X' ws' ρ f.fillR vb' y' o'
          by_cases hil : i < (compPairs ws f.fillL o).length
          · rw [List.getElem?_append_left hil] at hb
            have hxr := (compPairs_range f.fillL o _ (List.mem_of_getElem? hb) x
              (List.mem_append_left _ (List.mem_of_getElem? hT))).2
            have hzr := (compPairs_range f.fillL o _ (List.mem_of_getElem? hb) z
              (List.mem_append_right _ (List.mem_of_getElem? hS))).2
            obtain ⟨i', Tl', Sr', x', z', h1, h2, h3, h4, h5⟩ := ihf o o' i Tl Sr k x z hb hT hS
              (fun e e' vbE vbE' ρE oE oE' hH => hNI e e' vbE vbE' ρE oE oE' (.compL hH))
            have hil' : i' < (compPairs ws' f.fillR o').length := (List.getElem?_eq_some_iff.mp h1).1
            refine ⟨i' + 1, Tl', Sr', x', z', ?_, h2, h3, tgtCorr_compL h4 hxr, ?_⟩
            · simp only [SiteCtx.fillR, compPairs, List.getElem?_cons_succ]
              rw [List.getElem?_append_left hil']
              exact h1
            · have e : ∀ {α : Type} (a : α) (l₁ l₂ : List α) (j : ℕ) (hj : j < l₁.length) (dflt : α),
                  (a :: (l₁ ++ l₂)).getD (j + 1) dflt = l₁.getD j dflt := by
                intro α a l₁ l₂ j hj dflt
                simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hj]
              simp only [SiteCtx.fillL, SiteCtx.fillR, compMoves]
              rw [e _ _ _ _ (by rw [e1]; exact hil), e _ _ _ _ (by rw [e2]; exact hil')]
              exact srcCorr_compL h5 hzr
          · rw [List.getElem?_append_right (by omega)] at hb
            have hxr := (compPairs_range g.fillL _ _ (List.mem_of_getElem? hb) x
              (List.mem_append_left _ (List.mem_of_getElem? hT))).1
            have hzr := (compPairs_range g.fillL _ _ (List.mem_of_getElem? hb) z
              (List.mem_append_right _ (List.mem_of_getElem? hS))).1
            obtain ⟨i', Tl', Sr', x', z', h1, h2, h3, h4, h5⟩ := ihg (o + leafCount f.fillL)
              (o' + leafCount f.fillR) _ Tl Sr k x z hb hT hS
              (fun e e' vbE vbE' ρE oE oE' hH => hNI e e' vbE vbE' ρE oE oE' (.compR hH))
            refine ⟨(compPairs ws' f.fillR o').length + i' + 1, Tl', Sr', x', z', ?_, h2, h3,
              tgtCorr_compR h4 hxr, ?_⟩
            · simp only [SiteCtx.fillR, compPairs, List.getElem?_cons_succ]
              rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
              exact h1
            · have e : ∀ {α : Type} (a : α) (l₁ l₂ : List α) (j : ℕ) (dflt : α),
                  (a :: (l₁ ++ l₂)).getD (l₁.length + j + 1) dflt = l₂.getD j dflt := by
                intro α a l₁ l₂ j dflt
                simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]
              have e' := e (fun k => srcMoves T code act (inPC T X ws) (outPC T X ws) X ws ρ g.fillL
                (vb + nVars f.fillL) y k) (compMoves T code act (inPC T X ws) (outPC T X ws) X ws ρ f.fillL vb y)
                (compMoves T code act (inPC T X ws) (outPC T X ws) X ws ρ g.fillL (vb + nVars f.fillL) y)
                (i - (compPairs ws f.fillL o).length) (fun _ => [])
              rw [e1, show (compPairs ws f.fillL o).length + (i - (compPairs ws f.fillL o).length) + 1 = i + 1 by
                omega] at e'
              simp only [SiteCtx.fillL, SiteCtx.fillR, compMoves]
              rw [e', show (compPairs ws' f.fillR o').length + i' + 1 =
                (compMoves T code act (inPC T X' ws') (outPC T X' ws') X' ws' ρ f.fillR vb' y').length + i' + 1 by
                rw [e2], e]
              exact srcCorr_compR h5 hzr
  | @tensor f g vb vb' tb tb' ρ σ hf hg ihf ihg =>
      intro o o' i Tl Sr k x z hb hT hS hNI
      simp only [SiteCtx.fillL, compPairs] at hb
      obtain ⟨-, hgo⟩ := letters_frameMatch hlo (flowMatch_of_ctxMatch hg)
      have hout : outPC T X' ws' g.fillR = outPC T X ws g.fillL := by simp only [outPC, hgo]
      have e1 := length_compMoves T code act (inPC T X ws) (outPC T X ws) X ws (permLift (outPC T X ws g.fillL) ρ)
        f.fillL vb y o
      have e2 := length_compMoves T code act (inPC T X' ws') (outPC T X' ws') X' ws'
        (permLift (outPC T X ws g.fillL) ρ) f.fillR vb' y' o'
      by_cases hil : i < (compPairs ws f.fillL o).length
      · rw [List.getElem?_append_left hil] at hb
        have hxr := (compPairs_range f.fillL o _ (List.mem_of_getElem? hb) x
          (List.mem_append_left _ (List.mem_of_getElem? hT))).2
        have hzr := (compPairs_range f.fillL o _ (List.mem_of_getElem? hb) z
          (List.mem_append_right _ (List.mem_of_getElem? hS))).2
        obtain ⟨i', Tl', Sr', x', z', h1, h2, h3, h4, h5⟩ := ihf o o' i Tl Sr k x z hb hT hS
          (fun e e' vbE vbE' ρE oE oE' hH => hNI e e' vbE vbE' ρE oE oE' (.tensorL hH))
        have hil' : i' < (compPairs ws' f.fillR o').length := (List.getElem?_eq_some_iff.mp h1).1
        refine ⟨i', Tl', Sr', x', z', ?_, h2, h3, tgtCorr_tensorL h4 hxr, ?_⟩
        · simp only [SiteCtx.fillR, compPairs]
          rw [List.getElem?_append_left hil']
          exact h1
        · simp only [SiteCtx.fillL, SiteCtx.fillR, compMoves, hout, List.getD_eq_getElem?_getD]
          rw [List.getElem?_append_left (show i < _ by rw [e1]; exact hil),
            List.getElem?_append_left (show i' < _ by rw [e2]; exact hil')]
          have := srcCorr_tensorL h5 hzr
          simpa [List.getD_eq_getElem?_getD] using this
      · rw [List.getElem?_append_right (by omega)] at hb
        have hxr := (compPairs_range g.fillL _ _ (List.mem_of_getElem? hb) x
          (List.mem_append_left _ (List.mem_of_getElem? hT))).1
        have hzr := (compPairs_range g.fillL _ _ (List.mem_of_getElem? hb) z
          (List.mem_append_right _ (List.mem_of_getElem? hS))).1
        obtain ⟨i', Tl', Sr', x', z', h1, h2, h3, h4, h5⟩ := ihg (o + leafCount f.fillL)
          (o' + leafCount f.fillR) _ Tl Sr k x z hb hT hS
          (fun e e' vbE vbE' ρE oE oE' hH => hNI e e' vbE vbE' ρE oE oE' (.tensorR hH))
        refine ⟨(compPairs ws' f.fillR o').length + i', Tl', Sr', x', z', ?_, h2, h3, tgtCorr_tensorR h4 hxr, ?_⟩
        · simp only [SiteCtx.fillR, compPairs]
          rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
          exact h1
        · simp only [SiteCtx.fillL, SiteCtx.fillR, compMoves, hout, List.getD_eq_getElem?_getD]
          rw [List.getElem?_append_right (show _ ≤ i by rw [e1]; omega),
            List.getElem?_append_right (show _ ≤ _ by rw [e2]; omega), e1, e2, Nat.add_sub_cancel_left]
          have := srcCorr_tensorR h5 hzr
          simpa [List.getD_eq_getElem?_getD] using this

end Bands

end SymPlGH.Paper.Section14Record
