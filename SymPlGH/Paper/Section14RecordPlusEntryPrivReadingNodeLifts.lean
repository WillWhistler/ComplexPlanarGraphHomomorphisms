module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingMatch

/-!
# The lifts of the turn coordinates at the aligned word nodes (Section 14.10; proof of Lemma 14.23)

Expressions related with their tags have the same source and target letters (`letters_tsited`) when their equal parts
agree off the sites at their word nodes and the sites keep their letters. The lifts of the turn coordinates of the
word nodes of an expression (`slotLiftsC`) split along a reached pair as the oracle does (`slotLifts_reachT`); at a
reached equal subterm whose word nodes expand alike in both readings, they are the same in both readings
(`slotLiftsC_congr`). So the turn slots of a reached equal subterm agree as soon as the two oracles, read at the lifts
of the public word node, have the same slots at a word node and its image under the site map
(`turnSlice_refl_lifts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

section Letters

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] {d : ℕ}
  {X X' : CompressedExpansion R₀.signature} {ws ws' : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {letterCup' : ∀ a : Letter, OExpr R₀.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)]}
  {tabF tabF' : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount}
  {spec : ℕ → Bool} {Site : CExpr R₀.signature → CExpr R₀.signature → Prop}

/-- **Expressions related with their tags have the same letters**, their equal parts agreeing off the sites at their
word nodes and the sites keeping their letters. -/
theorem letters_tsited (hlo : X'.letterOf = X.letterOf)
    (hsiteL : ∀ e e', Site e e' → inLettersC X' ws' e' = inLettersC X ws e ∧ outLettersC X' ws' e' = outLettersC X ws e)
    {c c' : CExpr R₀.signature} {A A' : List CToken} (h : TSited spec Site c A c' A') :
    ∀ (off o : ℕ), (∀ e ∈ wordNodesFrom c off o, SameOK X X' ws ws' letterCup letterCup' tabF tabF' e.2.2) →
      inLettersC X' ws' c' = inLettersC X ws c ∧ outLettersC X' ws' c' = outLettersC X ws c := by
  induction h with
  | refl _ _ =>
      intro off o hw
      obtain ⟨h1, h2, -, -⟩ := sameOK_letters hlo _ (sameOK_of_wordNodes _ off o hw)
      exact ⟨h1, h2⟩
  | @comp f g f' g' Af Ag Af' Ag' τ τ' hf hg ihf ihg =>
      intro off o hw
      exact ⟨(ihf off o fun e he => hw e (List.mem_append_left _ he)).1,
        (ihg _ _ fun e he => hw e (List.mem_append_right _ he)).2⟩
  | @tensor f g f' g' Af Ag Af' Ag' τ τ' hf hg ihf ihg =>
      intro off o hw
      obtain ⟨a1, a2⟩ := ihf off o fun e he => hw e (List.mem_append_left _ he)
      obtain ⟨b1, b2⟩ := ihg _ _ fun e he => hw e (List.mem_append_right _ he)
      refine ⟨?_, ?_⟩
      · show inLettersC X' ws' f' ++ inLettersC X' ws' g' = inLettersC X ws f ++ inLettersC X ws g
        rw [a1, b1]
      · show outLettersC X' ws' f' ++ outLettersC X' ws' g' = outLettersC X ws f ++ outLettersC X ws g
        rw [a2, b2]
  | site hs _ _ => exact fun _ _ _ => hsiteL _ _ hs

end Letters

section Lifts

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount}
  {X X' : CompressedExpansion R₀.signature} {ws ws' : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {letterCup' : ∀ a : Letter, OExpr R₀.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)]}
  {tabF tabF' : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount}
  {y t : List (Fin d)} {spec : ℕ → Bool} {Site : CExpr R₀.signature → CExpr R₀.signature → Prop}

/-- **The lifts of the turn coordinates split along a reached pair**, the public ones at the public right lifts, the
private ones at the same right lifts when the related arms of the reached tensor products have the same target
letters. -/
theorem slotLifts_reachT (wp wp' : CExpr R₀.signature → List ℕ) {c₀ c₀' : CExpr R₀.signature}
    {G G' : List CToken} {ρ₀ : H} {σ₀ : TSel R₀.readerCount}
    (hout : ∀ {f g f' g' : CExpr R₀.signature} {Af Ag Af' Ag' : List CToken} {τ τ' : CToken}
        {vb vb' tb tb' ob ob' lo lo' : ℕ} {ρ : H} {σ : TSel R₀.readerCount},
      PairReachT T hreaders code act couponOutL X X' ws ws' letterCup letterCup' tabF y t spec Site c₀ G c₀' G' ρ₀ σ₀
        (.tensor f g) (Af ++ Ag ++ [τ]) (.tensor f' g') (Af' ++ Ag' ++ [τ']) vb vb' tb tb' ob ob' lo lo' ρ σ →
      TSited spec Site g Ag g' Ag' → outLettersC X' ws' g' = outLettersC X ws g)
    {c c' : CExpr R₀.signature} {A A' : List CToken} {vb vb' tb tb' ob ob' lo lo' : ℕ} {ρ : H}
    {σ : TSel R₀.readerCount}
    (h : PairReachT T hreaders code act couponOutL X X' ws ws' letterCup letterCup' tabF y t spec Site c₀ G c₀' G' ρ₀ σ₀
      c A c' A' vb vb' tb tb' ob ob' lo lo' ρ σ) :
    (∃ r, (slotLiftsC T X ws wp (outPC T X ws) ρ₀ c₀).drop ob = slotLiftsC T X ws wp (outPC T X ws) ρ c ++ r) ∧
      ∃ r', (slotLiftsC T X' ws' wp' (outPC T X' ws') ρ₀ c₀').drop ob' =
        slotLiftsC T X' ws' wp' (outPC T X' ws') ρ c' ++ r' := by
  induction h with
  | root => exact ⟨⟨[], by simp⟩, ⟨[], by simp⟩⟩
  | @compL f g f' g' Af Ag Af' Ag' τ τ' vb vb' tb tb' ob ob' lo lo' ρ σ _ hf hg ih =>
      obtain ⟨⟨r, hr⟩, ⟨r', hr'⟩⟩ := ih
      refine ⟨⟨slotLiftsC T X ws wp (outPC T X ws) ρ g ++ r, ?_⟩,
        ⟨slotLiftsC T X' ws' wp' (outPC T X' ws') ρ g' ++ r', ?_⟩⟩
      · rw [hr, slotLiftsC, List.append_assoc]
      · rw [hr', slotLiftsC, List.append_assoc]
  | @compR f g f' g' Af Ag Af' Ag' τ τ' vb vb' tb tb' ob ob' lo lo' ρ σ _ hf hg ih =>
      obtain ⟨⟨r, hr⟩, ⟨r', hr'⟩⟩ := ih
      refine ⟨⟨r, ?_⟩, ⟨r', ?_⟩⟩
      · rw [← List.drop_drop, hr, slotLiftsC, List.append_assoc, ← length_slotLiftsC T X ws wp (outPC T X ws) ρ f,
          List.drop_left]
      · rw [← List.drop_drop, hr', slotLiftsC, List.append_assoc,
          ← length_slotLiftsC T X' ws' wp' (outPC T X' ws') ρ f', List.drop_left]
  | @tensorL f g f' g' Af Ag Af' Ag' τ τ' vb vb' tb tb' ob ob' lo lo' ρ σ hp hf hg ih =>
      obtain ⟨⟨r, hr⟩, ⟨r', hr'⟩⟩ := ih
      have ho : outPC T X' ws' g' = outPC T X ws g := by simp only [outPC, hout hp hg]
      refine ⟨⟨slotLiftsC T X ws wp (outPC T X ws) ρ g ++ r, ?_⟩,
        ⟨slotLiftsC T X' ws' wp' (outPC T X' ws') ρ g' ++ r', ?_⟩⟩
      · rw [hr, slotLiftsC, List.append_assoc]; rfl
      · rw [hr', slotLiftsC, List.append_assoc, ho]; rfl
  | @tensorR f g f' g' Af Ag Af' Ag' τ τ' vb vb' tb tb' ob ob' lo lo' ρ σ _ hf hg ih =>
      obtain ⟨⟨r, hr⟩, ⟨r', hr'⟩⟩ := ih
      refine ⟨⟨r, ?_⟩, ⟨r', ?_⟩⟩
      · rw [← List.drop_drop, hr, slotLiftsC, List.append_assoc,
          ← length_slotLiftsC T X ws wp (outPC T X ws) _ f, List.drop_left]
      · rw [← List.drop_drop, hr', slotLiftsC, List.append_assoc,
          ← length_slotLiftsC T X' ws' wp' (outPC T X' ws') _ f', List.drop_left]

/-- **An expression has the same lifts of its turn coordinates in two readings** whose word nodes agree off the sites
and expand alike with the same turn coordinates. -/
theorem slotLiftsC_congr (hlo : X'.letterOf = X.letterOf) (wp wp' : CExpr R₀.signature → List ℕ) :
    ∀ (c : CExpr R₀.signature) (off o : ℕ) (ρ : H),
      (∀ e ∈ wordNodesFrom c off o, SameOK X X' ws ws' letterCup letterCup' tabF tabF' e.2.2 ∧
        CExpr.expandVars X' ws' e.2.2 = CExpr.expandVars X ws e.2.2 ∧ wp' e.2.2 = wp e.2.2) →
      slotLiftsC T X' ws' wp' (outPC T X' ws') ρ c = slotLiftsC T X ws wp (outPC T X ws) ρ c
  | .comp f g, off, o, ρ, h => by
      simp only [slotLiftsC]
      rw [slotLiftsC_congr hlo wp wp' f off o ρ fun e he => h e (List.mem_append_left _ he),
        slotLiftsC_congr hlo wp wp' g _ _ ρ fun e he => h e (List.mem_append_right _ he)]
  | .tensor f g, off, o, ρ, h => by
      have hg := sameOK_of_wordNodes (letterCup := letterCup) (letterCup' := letterCup') g (off + nWord f)
        (o + leafCount f) fun e he => (h e (List.mem_append_right _ he)).1
      have ho : outPC T X' ws' g = outPC T X ws g := by simp only [outPC, (sameOK_letters hlo g hg).2.1]
      simp only [slotLiftsC]
      rw [ho, slotLiftsC_congr hlo wp wp' f off o _ fun e he => h e (List.mem_append_left _ he),
        slotLiftsC_congr hlo wp wp' g _ _ ρ fun e he => h e (List.mem_append_right _ he)]
  | .table l s t, off, o, ρ, h => by
      obtain ⟨-, h1, h2⟩ := h (off, o, .table l s t) (by simp [wordNodesFrom])
      simp only [slotLiftsC, nodeSlotLifts, h1, h2]
  | .identity q, off, o, ρ, h => by
      obtain ⟨-, h1, h2⟩ := h (off, o, .identity q) (by simp [wordNodesFrom])
      simp only [slotLiftsC, nodeSlotLifts, h1, h2]
  | .cup q, off, o, ρ, h => by
      obtain ⟨-, h1, h2⟩ := h (off, o, .cup q) (by simp [wordNodesFrom])
      simp only [slotLiftsC, nodeSlotLifts, h1, h2]
  | .cap q, off, o, ρ, h => by
      obtain ⟨-, h1, h2⟩ := h (off, o, .cap q) (by simp [wordNodesFrom])
      simp only [slotLiftsC, nodeSlotLifts, h1, h2]
  | .occ _, _, _, _, _ => rfl
  | .read _, _, _, _, _ => rfl
  | .select _, _, _, _, _ => rfl

end Lifts

section Slices

variable {P : PlusData} (Cat : PlusCatalogue P) (Ev : EvalData (P := P)) (K : RecordKit)
  (starts : ℕ → ℕ → ℕ → Bool)
variable {RT : RecordDatum P.L} {H : Type} [Group H]
  {T : LiftedLetters RT P.R.letters H} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = P.R.readerCount a}
  {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {couponOutL : H → Fin P.R.signature.coupons → RT.Perms → TSel P.R.readerCount → TSel P.R.readerCount}
  {X X' : CompressedExpansion P.R.signature} {ws ws' : WordProgram}
  {letterCup : ∀ a : Letter, OExpr P.R.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {letterCup' : ∀ a : Letter, OExpr P.R.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)]}
  {tabF tabF' : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel P.R.readerCount → TSel P.R.readerCount}
  {y t t' : List (Fin d)} {Site : CExpr P.R.signature → CExpr P.R.signature → Prop}

/-- **The turn slots of a reached equal subterm agree** (the turn clause of `hrefl`), the two oracles read at the lifts
of the turn coordinates of their roots: when the word nodes of `D⁺` expand alike in both readings, the related arms of
the reached tensor products have the same target letters, and the two oracles read at the lifts of a public word node
have the same slots at a word node of the evaluation expression and at its image under the site map. -/
theorem turnSlice_refl_lifts (r : Record) (hlo : X'.letterOf = X.letterOf) (hnd : (Record.pubTags Cat K r).Nodup)
    (h₀ : TSited (Record.specNode r) Site (Record.plusD Cat K r) (Record.pubTags Cat K r)
      (Record.evalWith Cat Ev K starts r).2 (Record.privTags Cat Ev K starts r))
    {RA RA' : RecordDatum P.L} {hr : ∀ a, RA.readerCount a ≤ d} {hr' : ∀ a, RA'.readerCount a ≤ d}
    {A : SelAlg RA} {A' : SelAlg RA'} {O : ℕ → A.Sel} {O' : ℕ → A'.Sel}
    {Q : CExpr P.R.signature → A.Sel → Prop} {Q' : CExpr P.R.signature → A'.Sel → Prop}
    (wp wp' : CExpr P.R.signature → List ℕ) (F : ℕ → List H → A.Sel) (F' : ℕ → List H → A'.Sel) (ρ₀ : H)
    (hO : ∀ off, O off = F off ((slotLiftsC T X ws wp (outPC T X ws) ρ₀ (Record.plusD Cat K r)).getD off []))
    (hO' : ∀ off, O' off =
      F' off ((slotLiftsC T X' ws' wp' (outPC T X' ws') ρ₀ (Record.evalWith Cat Ev K starts r).2).getD off []))
    (ht : t = oracleTurns hr A O (Record.plusD Cat K r) 0)
    (ht' : t' = oracleTurns hr' A' O' (Record.evalWith Cat Ev K starts r).2 0)
    (hfit : OracleFits (turnCoords X letterCup ws) A O Q (Record.plusD Cat K r) 0)
    (hfit' : OracleFits (turnCoords X' letterCup' ws') A' O' Q' (Record.evalWith Cat Ev K starts r).2 0)
    (hexp : ∀ e ∈ wordNodesFrom (Record.plusD Cat K r) 0 0,
      SameOK X X' ws ws' letterCup letterCup' tabF tabF' e.2.2 ∧
        CExpr.expandVars X' ws' e.2.2 = CExpr.expandVars X ws e.2.2 ∧ wp' e.2.2 = wp e.2.2)
    {σ₀ : TSel P.R.readerCount}
    (hout : ∀ {f g f' g' : CExpr P.R.signature} {Af Ag Af' Ag' : List CToken} {τ τ' : CToken}
        {vb vb' tb tb' ob ob' lo lo' : ℕ} {ρ : H} {σ : TSel P.R.readerCount},
      PairReachT T hreaders code act couponOutL X X' ws ws' letterCup letterCup' tabF y t (Record.specNode r) Site
        (Record.plusD Cat K r) (Record.pubTags Cat K r) (Record.evalWith Cat Ev K starts r).2
        (Record.privTags Cat Ev K starts r) ρ₀ σ₀
        (.tensor f g) (Af ++ Ag ++ [τ]) (.tensor f' g') (Af' ++ Ag' ++ [τ']) vb vb' tb tb' ob ob' lo lo' ρ σ →
      TSited (Record.specNode r) Site g Ag g' Ag' → outLettersC X' ws' g' = outLettersC X ws g)
    (hnodeL : ∀ e' e, e' ∈ wordNodesFrom (Record.evalWith Cat Ev K starts r).2 0 0 →
      Record.privSiteMap Cat Ev K starts r e' = some e →
      selTurns hr' (A'.den (F' e'.1 ((slotLiftsC T X ws wp (outPC T X ws) ρ₀ (Record.plusD Cat K r)).getD e.1 []))) =
        selTurns hr (A.den (F e.1 ((slotLiftsC T X ws wp (outPC T X ws) ρ₀ (Record.plusD Cat K r)).getD e.1 []))))
    {c : CExpr P.R.signature} {Ac : List CToken}
    {vb vb' tb tb' ob ob' lo lo' : ℕ} {ρ : H} {σ : TSel P.R.readerCount}
    (h : PairReachT T hreaders code act couponOutL X X' ws ws' letterCup letterCup' tabF y t (Record.specNode r) Site
      (Record.plusD Cat K r) (Record.pubTags Cat K r) (Record.evalWith Cat Ev K starts r).2
      (Record.privTags Cat Ev K starts r) ρ₀ σ₀ c Ac c Ac vb vb' tb tb' ob ob' lo lo' ρ σ)
    (hA : ∀ τ ∈ Ac, Record.specNode r τ.1 = false) :
    (t.drop tb).take (nTurns X ws letterCup c) = (t'.drop tb').take (nTurns X' ws' letterCup' c) := by
  obtain ⟨⟨e1, -⟩, ⟨e2, -⟩⟩ := turnSlice_reach (t' := t') ht ht' hfit hfit' h.reach
  obtain ⟨⟨r1, hr1⟩, ⟨r2, hr2⟩⟩ := slotLifts_reachT wp wp' hout h
  have hcong := slotLiftsC_congr (T := T) (letterCup := letterCup) (letterCup' := letterCup') (tabF := tabF)
    (tabF' := tabF') hlo wp wp' c ob lo ρ fun e he => hexp e ((wordNodes_reach h.reach).1 e he)
  rw [e1, e2, oracleTurns_eq_flatMap hr A O c ob lo, oracleTurns_eq_flatMap hr' A' O' c ob' lo',
    wordNodesFrom_shift c ob lo, wordNodesFrom_shift c ob' lo', List.flatMap_map, List.flatMap_map]
  refine List.flatMap_congr fun e he => ?_
  obtain ⟨k, o, N⟩ := e
  obtain ⟨hm1, hm2, hmap⟩ := privSiteMap_reach Cat Ev K starts r hnd h₀ h hA he
  have hkl : k < nWord c := by
    have := lt_of_mem_wordNodesFrom c 0 0 he
    simpa using this
  have hls : (slotLiftsC T X' ws' wp' (outPC T X' ws') ρ₀ (Record.evalWith Cat Ev K starts r).2).getD (ob' + k) [] =
      (slotLiftsC T X ws wp (outPC T X ws) ρ₀ (Record.plusD Cat K r)).getD (ob + k) [] := by
    have hk1 : k < (slotLiftsC T X ws wp (outPC T X ws) ρ c).length := by rw [length_slotLiftsC]; exact hkl
    have a1 := congrArg (fun l => l.getD k []) hr1
    have a2 := congrArg (fun l => l.getD k []) hr2
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop] at a1 a2
    rw [List.getElem?_append_left hk1] at a1
    rw [hcong, List.getElem?_append_left hk1] at a2
    simp only [List.getD_eq_getElem?_getD]
    rw [a1, a2]
  have := hnodeL _ _ hm2 hmap
  simp only at this
  simp only [hO, hO', Nat.add_comm k ob, Nat.add_comm k ob'] at this ⊢
  rw [hls]
  exact this.symm

end Slices

section PrivSub

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount}
  {X X' : CompressedExpansion R₀.signature} {ws ws' : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {letterCup' : ∀ a : Letter, OExpr R₀.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)]}
  {tabF tabF' : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount}
  {y y' t t' : List (Fin d)} {spec : ℕ → Bool} {Site : CExpr R₀.signature → CExpr R₀.signature → Prop}
  {carries' : Fin R₀.signature.coupons → Bool}

/-- **The private subterm of a reached pair is reached along the private flow** at the same right lift, variables and
turn slots, at some input, when the related arms of the reached tensor products have the same target letters and the
reached private composites are not local tensors read at once. -/
theorem privSubFlow_reachT {c₀ c₀' : CExpr R₀.signature} {G G' : List CToken} {ρ₀ : H} {σ₀ : TSel R₀.readerCount}
    (hout : ∀ {f g f' g' : CExpr R₀.signature} {Af Ag Af' Ag' : List CToken} {τ τ' : CToken}
        {vb vb' tb tb' ob ob' lo lo' : ℕ} {ρ : H} {σ : TSel R₀.readerCount},
      PairReachT T hreaders code act couponOutL X X' ws ws' letterCup letterCup' tabF y t spec Site c₀ G c₀' G' ρ₀ σ₀
        (.tensor f g) (Af ++ Ag ++ [τ]) (.tensor f' g') (Af' ++ Ag' ++ [τ']) vb vb' tb tb' ob ob' lo lo' ρ σ →
      TSited spec Site g Ag g' Ag' → outLettersC X' ws' g' = outLettersC X ws g)
    (hnt : ∀ {f g f' g' : CExpr R₀.signature} {Af Ag Af' Ag' : List CToken} {τ τ' : CToken}
        {vb vb' tb tb' ob ob' lo lo' : ℕ} {ρ : H} {σ : TSel R₀.readerCount},
      PairReachT T hreaders code act couponOutL X X' ws ws' letterCup letterCup' tabF y t spec Site c₀ G c₀' G' ρ₀ σ₀
        (.comp f g) (Af ++ Ag ++ [τ]) (.comp f' g') (Af' ++ Ag' ++ [τ']) vb vb' tb tb' ob ob' lo lo' ρ σ →
      (occReadNode carries' f' g' || occReadLeg carries' f' g') = false)
    {c c' : CExpr R₀.signature} {A A' : List CToken} {vb vb' tb tb' ob ob' lo lo' : ℕ} {ρ : H}
    {σ : TSel R₀.readerCount}
    (h : PairReachT T hreaders code act couponOutL X X' ws ws' letterCup letterCup' tabF y t spec Site c₀ G c₀' G' ρ₀ σ₀
      c A c' A' vb vb' tb tb' ob ob' lo lo' ρ σ) :
    ∃ σ' : TSel R₀.readerCount, SubFlow T hreaders code act (inPC T X' ws') (outPC T X' ws') X' ws' letterCup'
      couponOutL tabF' carries' y' t' c' vb' tb' lo' ρ σ' c₀' 0 0 0 ρ₀ σ₀ := by
  induction h with
  | root => exact ⟨σ₀, .here⟩
  | @compL f g f' g' Af Ag Af' Ag' τ τ' vb vb' tb tb' ob ob' lo lo' ρ σ hp hf hg ih =>
      obtain ⟨σ', hs⟩ := ih
      exact ⟨σ', SubFlow.trans (.compL (hnt hp) .here) hs⟩
  | @compR f g f' g' Af Ag Af' Ag' τ τ' vb vb' tb tb' ob ob' lo lo' ρ σ hp hf hg ih =>
      obtain ⟨σ', hs⟩ := ih
      exact ⟨_, SubFlow.trans (.compR (hnt hp) .here) hs⟩
  | @tensorL f g f' g' Af Ag Af' Ag' τ τ' vb vb' tb tb' ob ob' lo lo' ρ σ hp hf hg ih =>
      obtain ⟨σ', hs⟩ := ih
      have ho : outPC T X' ws' g' = outPC T X ws g := by simp only [outPC, hout hp hg]
      show ∃ σ', SubFlow T hreaders code act (inPC T X' ws') (outPC T X' ws') X' ws' letterCup' couponOutL tabF' carries'
        y' t' f' vb' tb' lo' (permLift (outPC T X ws g) ρ) σ' c₀' 0 0 0 ρ₀ σ₀
      rw [← ho]
      exact ⟨_, SubFlow.trans (.tensorL .here) hs⟩
  | @tensorR f g f' g' Af Ag Af' Ag' τ τ' vb vb' tb tb' ob ob' lo lo' ρ σ hp hf hg ih =>
      obtain ⟨σ', hs⟩ := ih
      exact ⟨_, SubFlow.trans (.tensorR .here) hs⟩

end PrivSub

end SymPlGH.Paper.Section14Record
