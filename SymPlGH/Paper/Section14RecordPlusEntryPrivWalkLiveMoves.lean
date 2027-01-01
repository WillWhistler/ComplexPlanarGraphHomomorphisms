module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveMatch

/-!
# The moves of corresponding bands agree (Section 14.10, Lemma 14.47; proof of Lemma 14.23)

The move of a band is the list of moves of the letter of the source of the second arm of its composite on its way
down to its leaf: at every tensor product into whose first arm it passes, the top label of the second arm and its
typed letter (`srcMoves`, `compMoves`). Off the sites of two expressions matched along the public flow these agree:
subterms agreeing off the sites have the same moves (`srcMoves_sameOK`, `compMoves_sameOK`), and along a letter off the
sites the top labels of the second arms of matched tensor products agree (`topCL_frameMatch`), so the letter of a leaf
off the sites has the same moves (`srcMoves_leafIn`) and the band ending at it has a corresponding band with the same
moves (`compMoves_leafIn`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

section Same

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {X X' : CompressedExpansion R₀.signature} {ws ws' : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {letterCup' : ∀ a : Letter, OExpr R₀.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)]}
  {tabF tabF' : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount}

variable (hlo : X'.letterOf = X.letterOf)
include hlo

/-- **Subterms agreeing off the sites move the letters of their sources alike.** -/
theorem srcMoves_sameOK : ∀ (c : CExpr R₀.signature), SameOK X X' ws ws' letterCup letterCup' tabF tabF' c →
    ∀ (ρ : H) (vb vb' : ℕ) (y y' : List (Fin d)), (y.drop vb).take (nVars c) = (y'.drop vb').take (nVars c) →
    ∀ k, srcMoves T code act (inPC T X' ws') (outPC T X' ws') X' ws' ρ c vb' y' k =
      srcMoves T code act (inPC T X ws) (outPC T X ws) X ws ρ c vb y k
  | .comp f g, hs, ρ, vb, vb', y, y', hy, k => by
      have hnv := nVars_comp f g
      have hf : (y.drop vb).take (nVars f) = (y'.drop vb').take (nVars f) := by
        rw [← loc_take y vb f g _ hnv, ← loc_take y' vb' f g _ hnv, hy]
      exact srcMoves_sameOK f hs.1 ρ vb vb' y y' hf k
  | .tensor f g, hs, ρ, vb, vb', y, y', hy, k => by
      have hnv := nVars_tensor f g
      have hf : (y.drop vb).take (nVars f) = (y'.drop vb').take (nVars f) := by
        rw [← loc_take y vb f g _ hnv, ← loc_take y' vb' f g _ hnv, hy]
      have hg : (y.drop (vb + nVars f)).take (nVars g) = (y'.drop (vb' + nVars f)).take (nVars g) := by
        rw [← loc_drop y vb f g _ hnv, ← loc_drop y' vb' f g _ hnv, hy]
      obtain ⟨hfi, -, hfl, -⟩ := sameOK_letters hlo f hs.1
      obtain ⟨-, hgo, -, -⟩ := sameOK_letters hlo g hs.2
      have htop := sameOK_topCL (T := T) (code := code) (act := act) hlo g hs.2
        ((y.drop (vb + nVars f)).take (nVars g)) ρ
      have hin : inPC T X' ws' f = inPC T X ws f := by simp only [inPC, hfi]
      have hout : outPC T X' ws' g = outPC T X ws g := by simp only [outPC, hgo]
      simp only [srcMoves, hfl]
      split
      · rw [← hg, htop, hfi, hin, hout, srcMoves_sameOK f hs.1 _ vb vb' y y' hf k]
      · exact srcMoves_sameOK g hs.2 ρ _ _ y y' hg _
  | .occ _, _, _, _, _, _, _, _, _ | .read _, _, _, _, _, _, _, _, _ | .select _, _, _, _, _, _, _, _, _
  | .table _ _ _, _, _, _, _, _, _, _, _ | .identity _, _, _, _, _, _, _, _, _ | .cup _, _, _, _, _, _, _, _, _
  | .cap _, _, _, _, _, _, _, _, _ => rfl

/-- **Subterms agreeing off the sites move the letters of their bands alike.** -/
theorem compMoves_sameOK : ∀ (c : CExpr R₀.signature), SameOK X X' ws ws' letterCup letterCup' tabF tabF' c →
    ∀ (ρ : H) (vb vb' : ℕ) (y y' : List (Fin d)), (y.drop vb).take (nVars c) = (y'.drop vb').take (nVars c) →
    compMoves T code act (inPC T X' ws') (outPC T X' ws') X' ws' ρ c vb' y' =
      compMoves T code act (inPC T X ws) (outPC T X ws) X ws ρ c vb y
  | .comp f g, hs, ρ, vb, vb', y, y', hy => by
      have hnv := nVars_comp f g
      have hf : (y.drop vb).take (nVars f) = (y'.drop vb').take (nVars f) := by
        rw [← loc_take y vb f g _ hnv, ← loc_take y' vb' f g _ hnv, hy]
      have hg : (y.drop (vb + nVars f)).take (nVars g) = (y'.drop (vb' + nVars f)).take (nVars g) := by
        rw [← loc_drop y vb f g _ hnv, ← loc_drop y' vb' f g _ hnv, hy]
      simp only [compMoves]
      rw [compMoves_sameOK f hs.1 ρ vb vb' y y' hf, compMoves_sameOK g hs.2 ρ _ _ y y' hg]
      congr 1
      funext k
      exact srcMoves_sameOK hlo g hs.2 ρ _ _ y y' hg k
  | .tensor f g, hs, ρ, vb, vb', y, y', hy => by
      have hnv := nVars_tensor f g
      have hf : (y.drop vb).take (nVars f) = (y'.drop vb').take (nVars f) := by
        rw [← loc_take y vb f g _ hnv, ← loc_take y' vb' f g _ hnv, hy]
      have hg : (y.drop (vb + nVars f)).take (nVars g) = (y'.drop (vb' + nVars f)).take (nVars g) := by
        rw [← loc_drop y vb f g _ hnv, ← loc_drop y' vb' f g _ hnv, hy]
      obtain ⟨-, hgo, -, -⟩ := sameOK_letters hlo g hs.2
      have hout : outPC T X' ws' g = outPC T X ws g := by simp only [outPC, hgo]
      simp only [compMoves, hout]
      rw [compMoves_sameOK f hs.1 _ vb vb' y y' hf, compMoves_sameOK g hs.2 ρ _ _ y y' hg]
  | .occ _, _, _, _, _, _, _, _ | .read _, _, _, _, _, _, _, _ | .select _, _, _, _, _, _, _, _
  | .table _ _ _, _, _, _, _, _, _, _ | .identity _, _, _, _, _, _, _, _ | .cup _, _, _, _, _, _, _, _
  | .cap _, _, _, _, _, _, _, _ => rfl

end Same

section Leaves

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

omit hlo in
theorem fst_lt_of_runSrc {c : CExpr R₀.signature} {o k : ℕ} {x : ℕ × ℕ}
    (h : ((runSrc ws c o)[k]?).map Prod.fst = some x) : o ≤ x.1 ∧ x.1 < o + leafCount c := by
  obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp h
  exact runSrc_range ws c o z (List.mem_of_getElem? hz)

/-- **The letter of the source at a leaf off the sites is moved alike on its way to its leaf.** -/
theorem srcMoves_leafIn {c c' : CExpr R₀.signature} {vb vb' tb tb' o o' p p' : ℕ} {ρ : H}
    {σ : TSel R₀.readerCount}
    (h : FrameLeafIn T hreaders code act couponOutL carries X X' ws ws' letterCup letterCup' tabF tabF' y y' t t' c c'
      vb vb' tb tb' ρ σ o o' p p') :
    ∀ k k₁, ((runSrc ws c o)[k]?).map Prod.fst = some (p, k₁) →
      srcMoves T code act (inPC T X' ws') (outPC T X' ws') X' ws' ρ c' vb' y' k =
        srcMoves T code act (inPC T X ws) (outPC T X ws) X ws ρ c vb y k := by
  induction h with
  | same hs hy _ _ => exact fun k _ _ => srcMoves_sameOK hlo _ hs _ _ _ _ _ hy k
  | compL _ _ _ ih => exact fun k k₁ hk => ih k k₁ hk
  | @compR f g f' g' vb vb' tb tb' ρ σ o o' p p' _ _ hg _ =>
      intro k k₁ hk
      have h1 := fst_lt_of_runSrc (c := f) hk
      have h2 := hg.range
      simp only at h1
      omega
  | @tensorL f g f' g' vb vb' tb tb' ρ σ o o' p p' hf hg ih =>
      intro k k₁ hk
      have hr := hf.range
      have hkl : k < (runSrc ws f o).length := by
        by_contra hc
        simp only [runSrc] at hk
        rw [List.getElem?_append_right (by omega)] at hk
        have := fst_lt_of_runSrc (c := g) hk
        simp only at this
        omega
      simp only [runSrc] at hk
      rw [List.getElem?_append_left hkl] at hk
      obtain ⟨hfi, -⟩ := letters_frameMatch hlo hf.flowMatch
      obtain ⟨-, hgo⟩ := letters_frameMatch hlo hg
      have hlen : inLen ws' f' = inLen ws f := by
        rw [← length_inLettersC X', ← length_inLettersC X, hfi]
      have hk1 : k < inLen ws f := by rw [← length_runSrc ws f o]; exact hkl
      have hin : inPC T X' ws' f' = inPC T X ws f := by simp only [inPC, hfi]
      have hout : outPC T X' ws' g' = outPC T X ws g := by simp only [outPC, hgo]
      have htop := topCL_frameMatch hlo hg
      simp only [srcMoves, hlen, hk1, ↓reduceIte]
      rw [htop, hfi, hin, hout, ih k k₁ hk]
  | @tensorR f g f' g' vb vb' tb tb' ρ σ o o' p p' hf hg ih =>
      intro k k₁ hk
      have hr := hg.range
      have hkl : (runSrc ws f o).length ≤ k := by
        by_contra hc
        simp only [runSrc] at hk
        rw [List.getElem?_append_left (by omega)] at hk
        have := fst_lt_of_runSrc (c := f) hk
        simp only at this
        omega
      simp only [runSrc] at hk
      rw [List.getElem?_append_right hkl] at hk
      obtain ⟨hfi, -⟩ := letters_frameMatch hlo hf
      have hlen : inLen ws' f' = inLen ws f := by
        rw [← length_inLettersC X', ← length_inLettersC X, hfi]
      have hk1 : ¬ k < inLen ws f := by rw [← length_runSrc ws f o]; omega
      simp only [srcMoves, hlen, hk1, ↓reduceIte]
      rw [length_runSrc] at hk
      exact ih _ k₁ hk

/-- **The band ending at the letter of a leaf off the sites has a corresponding band with the same moves**, ending at
the corresponding letter, and starting at the letter corresponding to its start when that is off the sites. -/
theorem compMoves_leafIn {c c' : CExpr R₀.signature} {vb vb' tb tb' o o' p p' : ℕ} {ρ : H}
    {σ : TSel R₀.readerCount}
    (h : FrameLeafIn T hreaders code act couponOutL carries X X' ws ws' letterCup letterCup' tabF tabF' y y' t t' c c'
      vb vb' tb tb' ρ σ o o' p p') :
    ∀ (i : ℕ) (Tl Sr : List (ℕ × ℕ)) (k k₁ : ℕ), (compPairs ws c o)[i]? = some (Tl, Sr) → Sr[k]? = some (p, k₁) →
      ∃ (i' : ℕ) (Tl' Sr' : List (ℕ × ℕ)), (compPairs ws' c' o')[i']? = some (Tl', Sr') ∧ Sr'[k]? = some (p', k₁) ∧
        ((compMoves T code act (inPC T X' ws') (outPC T X' ws') X' ws' ρ c' vb' y').getD i' fun _ => []) k =
          ((compMoves T code act (inPC T X ws) (outPC T X ws) X ws ρ c vb y).getD i fun _ => []) k ∧
        ∀ x x', SiteCorr ws ws' c c' o o' x x' → Tl[k]? = some x → Tl'[k]? = some x' := by
  induction h with
  | @same c vb vb' tb tb' ρ σ o o' i₀ hs hy _ hi =>
      intro i Tl Sr k k₁ hb hS
      have hpe := portsEq_of_sameOK c hs
      refine ⟨i, Tl.map (corrShift o o'), Sr.map (corrShift o o'), ?_, ?_, ?_, ?_⟩
      · rw [compPairs_shift c o o' hpe, List.getElem?_map, hb]
        rfl
      · rw [List.getElem?_map, hS]
        simp only [Option.map_some, corrShift, Option.some.injEq, Prod.mk.injEq, and_true]
        omega
      · rw [compMoves_sameOK hlo c hs ρ vb vb' y y' hy]
      · intro x x' hx hT
        rw [List.getElem?_map, hT, hx.self_shift rfl]
        rfl
  | @compL f g f' g' vb vb' tb tb' ρ σ o o' p p' _ hf hg ih =>
      intro i Tl Sr k k₁ hb hS
      have hr := hf.range
      simp only [compPairs] at hb
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
          obtain ⟨rfl, rfl⟩ := hb
          obtain ⟨z, hz, hz'⟩ := Option.map_eq_some_iff.mp (show ((runSrc ws g (o + leafCount f))[k]?).map Prod.fst =
            some (p, k₁) by rw [← List.getElem?_map]; exact hS)
          have := runSrc_range ws g _ z (List.mem_of_getElem? hz)
          rw [hz'] at this
          simp only at this
          omega
      | succ i =>
          rw [List.getElem?_cons_succ] at hb
          have hil : i < (compPairs ws f o).length := by
            by_contra hc
            rw [List.getElem?_append_right (by omega)] at hb
            have := (compPairs_range g _ _ (List.mem_of_getElem? hb) _
              (List.mem_append_right _ (List.mem_of_getElem? hS))).1
            simp only at this
            omega
          rw [List.getElem?_append_left hil] at hb
          obtain ⟨i', Tl', Sr', h1, h2, h3, h4⟩ := ih i Tl Sr k k₁ hb hS
          have hil' : i' < (compPairs ws' f' o').length := (List.getElem?_eq_some_iff.mp h1).1
          refine ⟨i' + 1, Tl', Sr', ?_, h2, ?_, ?_⟩
          · simp only [compPairs, List.getElem?_cons_succ]
            rw [List.getElem?_append_left hil']
            exact h1
          · have e1 := length_compMoves T code act (inPC T X ws) (outPC T X ws) X ws ρ f vb y o
            have e2 := length_compMoves T code act (inPC T X' ws') (outPC T X' ws') X' ws' ρ f' vb' y' o'
            simp only [compMoves, List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
              List.getElem?_append_left (show i < _ by rw [e1]; exact hil),
              List.getElem?_append_left (show i' < _ by rw [e2]; exact hil')]
            simpa [List.getD_eq_getElem?_getD] using h3
          · intro x x' hx hT
            have hxr := (compPairs_range f o _ (List.mem_of_getElem? hb) x
              (List.mem_append_left _ (List.mem_of_getElem? hT))).2
            exact h4 x x' (SiteCorr.descendL (Or.inl fun _ _ h1 h2 => by subst h1; subst h2; exact hx) hxr) hT
  | @compR f g f' g' vb vb' tb tb' ρ σ o o' p p' _ hf hg ih =>
      intro i Tl Sr k k₁ hb hS
      have hr := hg.range
      simp only [compPairs] at hb
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
          obtain ⟨rfl, rfl⟩ := hb
          have hS' : ((runSrc ws g (o + leafCount f))[k]?).map Prod.fst = some (p, k₁) := by
            rw [← List.getElem?_map]; exact hS
          have hc := siteCorr_of_leafIn hg k₁
          refine ⟨0, _, _, rfl, ?_, ?_, ?_⟩
          · have := runSrc_corr hc k (by rw [List.getElem?_map]; exact hS')
            rw [List.getElem?_map] at this ⊢
            exact this
          · simp only [compMoves, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]
            exact srcMoves_leafIn hlo hg k k₁ hS'
          · intro x x' hx hT
            obtain ⟨z, hz, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? hT)
            have hxr := (runTgt_range ws f o z hz).2
            exact runTgt_corr (SiteCorr.descendL (Or.inl fun _ _ h1 h2 => by subst h1; subst h2; exact hx) hxr) k hT
      | succ i =>
          rw [List.getElem?_cons_succ] at hb
          have hil : (compPairs ws f o).length ≤ i := by
            by_contra hc
            rw [List.getElem?_append_left (by omega)] at hb
            have := (compPairs_range f o _ (List.mem_of_getElem? hb) _
              (List.mem_append_right _ (List.mem_of_getElem? hS))).2
            simp only at this
            omega
          rw [List.getElem?_append_right hil] at hb
          obtain ⟨i', Tl', Sr', h1, h2, h3, h4⟩ := ih _ Tl Sr k k₁ hb hS
          have e1 := length_compMoves T code act (inPC T X ws) (outPC T X ws) X ws ρ f vb y o
          have e2 := length_compMoves T code act (inPC T X' ws') (outPC T X' ws') X' ws' ρ f' vb' y' o'
          refine ⟨(compPairs ws' f' o').length + i' + 1, Tl', Sr', ?_, h2, ?_, ?_⟩
          · simp only [compPairs, List.getElem?_cons_succ]
            rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
            exact h1
          · simp only [compMoves, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
            rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), e1, e2,
              Nat.add_sub_cancel_left]
            simpa [List.getD_eq_getElem?_getD] using h3
          · intro x x' hx hT
            have hxr := (compPairs_range g _ _ (List.mem_of_getElem? hb) x
              (List.mem_append_left _ (List.mem_of_getElem? hT))).1
            exact h4 x x' (SiteCorr.descendR (smatch_of_flowMatch hf)
              (Or.inl fun _ _ h1 h2 => by subst h1; subst h2; exact hx) hxr) hT
  | @tensorL f g f' g' vb vb' tb tb' ρ σ o o' p p' hf hg ih =>
      intro i Tl Sr k k₁ hb hS
      have hr := hf.range
      simp only [compPairs] at hb
      have hil : i < (compPairs ws f o).length := by
        by_contra hc
        rw [List.getElem?_append_right (by omega)] at hb
        have := (compPairs_range g _ _ (List.mem_of_getElem? hb) _
          (List.mem_append_right _ (List.mem_of_getElem? hS))).1
        simp only at this
        omega
      rw [List.getElem?_append_left hil] at hb
      obtain ⟨i', Tl', Sr', h1, h2, h3, h4⟩ := ih i Tl Sr k k₁ hb hS
      have hil' : i' < (compPairs ws' f' o').length := (List.getElem?_eq_some_iff.mp h1).1
      obtain ⟨-, hgo⟩ := letters_frameMatch hlo hg
      have hout : outPC T X' ws' g' = outPC T X ws g := by simp only [outPC, hgo]
      have e1 := length_compMoves T code act (inPC T X ws) (outPC T X ws) X ws (permLift (outPC T X ws g) ρ) f vb y o
      have e2 := length_compMoves T code act (inPC T X' ws') (outPC T X' ws') X' ws'
        (permLift (outPC T X ws g) ρ) f' vb' y' o'
      refine ⟨i', Tl', Sr', ?_, h2, ?_, ?_⟩
      · simp only [compPairs]
        rw [List.getElem?_append_left hil']
        exact h1
      · simp only [compMoves, hout, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_left (show i < _ by rw [e1]; exact hil),
          List.getElem?_append_left (show i' < _ by rw [e2]; exact hil')]
        simpa [List.getD_eq_getElem?_getD] using h3
      · intro x x' hx hT
        have hxr := (compPairs_range f o _ (List.mem_of_getElem? hb) x
          (List.mem_append_left _ (List.mem_of_getElem? hT))).2
        exact h4 x x' (SiteCorr.descendL (Or.inr fun _ _ h1 h2 => by subst h1; subst h2; exact hx) hxr) hT
  | @tensorR f g f' g' vb vb' tb tb' ρ σ o o' p p' hf hg ih =>
      intro i Tl Sr k k₁ hb hS
      have hr := hg.range
      simp only [compPairs] at hb
      have hil : (compPairs ws f o).length ≤ i := by
        by_contra hc
        rw [List.getElem?_append_left (by omega)] at hb
        have := (compPairs_range f o _ (List.mem_of_getElem? hb) _
          (List.mem_append_right _ (List.mem_of_getElem? hS))).2
        simp only at this
        omega
      rw [List.getElem?_append_right hil] at hb
      obtain ⟨i', Tl', Sr', h1, h2, h3, h4⟩ := ih _ Tl Sr k k₁ hb hS
      obtain ⟨-, hgo⟩ := letters_frameMatch hlo hg.flowMatch
      have hout : outPC T X' ws' g' = outPC T X ws g := by simp only [outPC, hgo]
      have e1 := length_compMoves T code act (inPC T X ws) (outPC T X ws) X ws (permLift (outPC T X ws g) ρ) f vb y o
      have e2 := length_compMoves T code act (inPC T X' ws') (outPC T X' ws') X' ws'
        (permLift (outPC T X ws g) ρ) f' vb' y' o'
      refine ⟨(compPairs ws' f' o').length + i', Tl', Sr', ?_, h2, ?_, ?_⟩
      · simp only [compPairs]
        rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
        exact h1
      · simp only [compMoves, hout, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), e1, e2,
          Nat.add_sub_cancel_left]
        simpa [List.getD_eq_getElem?_getD] using h3
      · intro x x' hx hT
        have hxr := (compPairs_range g _ _ (List.mem_of_getElem? hb) x
          (List.mem_append_left _ (List.mem_of_getElem? hT))).1
        exact h4 x x' (SiteCorr.descendR (smatch_of_flowMatch hf)
          (Or.inr fun _ _ h1 h2 => by subst h1; subst h2; exact hx) hxr) hT

end Leaves

section Transfer

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount}
  {carries : Fin R₀.signature.coupons → Bool}
  {X X' : CompressedExpansion R₀.signature} {ws ws' : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {letterCup' : ∀ a : Letter, OExpr R₀.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)]}
  {tabF tabF' : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount}
  {y y' t t' : List (Fin d)} {passes passes' : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop}
  {c c' : CExpr R₀.signature} {ρ : H} {σ : TSel R₀.readerCount}

variable (hlo : X'.letterOf = X.letterOf)
include hlo

/-- **A step of the flow between letters of leaves off the sites is a step of the second expression with the same
moves**, between the corresponding letters, when the crossings off the sites pass the same letters and the free
selection of the arriving letter stays free. -/
theorem stepJoins_moves_corr
    (hcross : ∀ (o : ℕ) (l : ℕ) (s t : ℕ × Bool) (j : ℕ), (o, CExpr.table l s t) ∈ leavesFrom c 0 →
      PortsEq ws ws' (CExpr.table l s t : CExpr R₀.signature) → passes l s t j →
      passes' l s t j ∧ tableCont ws' s (portWordAt ws' s).length j = tableCont ws s (portWordAt ws s).length j)
    {st : FlowStep} {x z : ℕ × ℕ} {px pz : ℕ}
    (hx : FrameLeafIn T hreaders code act couponOutL carries X X' ws ws' letterCup letterCup' tabF tabF' y y' t t' c c'
      0 0 0 0 ρ σ 0 0 x.1 px)
    (hz : FrameLeafIn T hreaders code act couponOutL carries X X' ws ws' letterCup letterCup' tabF tabF' y y' t t' c c'
      0 0 0 0 ρ σ 0 0 z.1 pz)
    (hfree : ∀ a : Fin R₀.letters, (z.1, CExpr.select [a]) ∈ freeSelects c 0 → (pz, CExpr.select [a]) ∈ freeSelects c' 0)
    (hs : StepJoins ws passes c st x z) :
    ∃ st', StepJoins ws' passes' c' st' (px, x.2) (pz, z.2) ∧
      stepMoves T code act (inPC T X' ws') (outPC T X' ws') X' ws' ρ c' y' st' =
        stepMoves T code act (inPC T X ws) (outPC T X ws) X ws ρ c y st := by
  have hcx := siteCorr_of_leafIn hx x.2
  have hcz := siteCorr_of_leafIn hz z.2
  obtain ⟨x1, x2⟩ := x
  obtain ⟨z1, z2⟩ := z
  cases st with
  | band i k =>
      obtain ⟨Tl, Sr, hi, hT, hS⟩ := hs
      obtain ⟨i', Tl', Sr', h1, h2, h3, h4⟩ := compMoves_leafIn hlo hz i Tl Sr k z2 hi hS
      exact ⟨.band i' k, ⟨Tl', Sr', h1, h4 _ _ hcx hT, h2⟩, h3⟩
  | cross o j =>
      obtain ⟨l, s, t, hm, hj, hp, hx1, hz1⟩ := hs
      simp only [Prod.mk.injEq] at hx1 hz1
      obtain ⟨rfl, rfl⟩ := hz1
      obtain ⟨hxo, rfl⟩ := hx1
      obtain ⟨hm', hpe⟩ := hcz.leaf _ hm
      have hpe' : portWordAt ws' s = portWordAt ws s ∧ portWordAt ws' t = portWordAt ws t := hpe
      obtain ⟨hp', hc⟩ := hcross z1 l s t j hm hpe hp
      have hf := hcx.fst_eq hcz hxo
      refine ⟨.cross pz j, ⟨l, s, t, hm', by rw [hpe'.2]; exact hj, hp', ?_, ?_⟩, rfl⟩
      · exact Prod.ext hf (by simp only [hc])
      · simp only [hpe'.1]
  | read o =>
      obtain ⟨⟨a, ha⟩, hx1, hz1⟩ := hs
      simp only [Prod.mk.injEq] at hx1 hz1
      obtain ⟨rfl, rfl⟩ := hz1
      obtain ⟨hxo, rfl⟩ := hx1
      have hf := hcx.fst_eq hcz hxo
      refine ⟨.read pz, ⟨⟨a, ?_⟩, Prod.ext hf rfl, rfl⟩, rfl⟩
      rcases ha with ha | ha
      · exact Or.inl (hcz.leaf _ ha).1
      · exact Or.inr (hfree a ha)

/-- **A chain of letters through letters of leaves off the sites is a chain of letters of the second expression with
the same move** (Lemma 14.47), through the corresponding letters, when the crossings off the sites pass the same
letters and the free selections of the letters off the sites stay free. -/
theorem letterChain_transfer (μ : ℕ × ℕ → ℕ)
    (hcross : ∀ (o : ℕ) (l : ℕ) (s t : ℕ × Bool) (j : ℕ), (o, CExpr.table l s t) ∈ leavesFrom c 0 →
      PortsEq ws ws' (CExpr.table l s t : CExpr R₀.signature) → passes l s t j →
      passes' l s t j ∧ tableCont ws' s (portWordAt ws' s).length j = tableCont ws s (portWordAt ws s).length j)
    (Off : ℕ × ℕ → Prop)
    (hOff : ∀ z, Off z → FrameLeafIn T hreaders code act couponOutL carries X X' ws ws' letterCup letterCup' tabF tabF' y y'
      t t' c c' 0 0 0 0 ρ σ 0 0 z.1 (μ z))
    (hfree : ∀ (z : ℕ × ℕ) (a : Fin R₀.letters), Off z → (z.1, CExpr.select [a]) ∈ freeSelects c 0 →
      (μ z, CExpr.select [a]) ∈ freeSelects c' 0) :
    ∀ (s : List (FlowStep × Bool)) (x z : ℕ × ℕ), Off x → LetterChainIn (ws := ws) (passes := passes) Off c x s z →
      ∃ s' : List (FlowStep × Bool), LetterChainOK ws' passes' c' (μ x, x.2) s' (μ z, z.2) ∧
        chainTransport T code act (inPC T X' ws') (outPC T X' ws') X' ws' ρ c' y' s' =
          chainTransport T code act (inPC T X ws) (outPC T X ws) X ws ρ c y s
  | [], x, z, _, h => ⟨[], by
      have e : x = z := h
      subst e
      rfl, rfl⟩
  | (st, true) :: rest, x, z, hx, h => by
      obtain ⟨u, hu, hs, hr⟩ := h
      obtain ⟨st', hst', hm⟩ := stepJoins_moves_corr hlo hcross (hOff x hx) (hOff u hu) (hfree u · hu) hs
      obtain ⟨s', hs', ht⟩ := letterChain_transfer μ hcross Off hOff hfree rest u z hu hr
      refine ⟨(st', true) :: s', ⟨_, hst', hs'⟩, ?_⟩
      simp only [chainTransport, stepPerm, ↓reduceIte, hm, ht]
  | (st, false) :: rest, x, z, hx, h => by
      obtain ⟨u, hu, hs, hr⟩ := h
      obtain ⟨st', hst', hm⟩ := stepJoins_moves_corr hlo hcross (hOff u hu) (hOff x hx) (hfree x · hx) hs
      obtain ⟨s', hs', ht⟩ := letterChain_transfer μ hcross Off hOff hfree rest u z hu hr
      refine ⟨(st', false) :: s', ⟨_, hst', hs'⟩, ?_⟩
      simp only [chainTransport, stepPerm, Bool.false_eq_true, ↓reduceIte, hm, ht]

end Transfer

end SymPlGH.Paper.Section14Record
