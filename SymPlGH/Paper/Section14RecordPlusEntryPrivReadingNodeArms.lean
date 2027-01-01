module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingNodeLifts

/-!
# The letters of the reached arms (Section 14.10; proof of Lemma 14.23)

Along related expressions read from their roots, every reached pair related with its tags has the same source and
target letters in the two readings (`letters_reachT`), when the word nodes of the public root agree off the sites and
the reached sites keep their letters (the first two components of `SiteAt`). In particular the related arms of a
reached tensor product have the same target letters (`outLetters_tensorR_reachT`). So the lifts of the turn
coordinates split along a reached pair in both readings (`slotLifts_reachT_arms`), the turn slots of a reached equal
subterm agree (`turnSlice_refl_sites`), and the private subterm of a reached pair is reached along the private flow
(`privSubFlow_reachT_sites`), with the reached sites keeping their letters in place of the hypothesis on the arms.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

section Arms

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount}
  {X X' : CompressedExpansion R₀.signature} {ws ws' : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {letterCup' : ∀ a : Letter, OExpr R₀.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)]}
  {tabF tabF' : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount}
  {y t : List (Fin d)} {spec : ℕ → Bool} {Site : CExpr R₀.signature → CExpr R₀.signature → Prop}
  {c₀ c₀' : CExpr R₀.signature} {G G' : List CToken} {ρ₀ : H} {σ₀ : TSel R₀.readerCount}

/-- **A reached pair related with its tags has the same letters in the two readings**, when the word nodes of the
public root agree off the sites and every reached site keeps its letters. -/
theorem letters_reachT (hlo : X'.letterOf = X.letterOf)
    (hroot : ∀ e ∈ wordNodesFrom c₀ 0 0, SameOK X X' ws ws' letterCup letterCup' tabF tabF' e.2.2)
    (hsiteL : ∀ {e e' : CExpr R₀.signature} {Ae Ae' : List CToken} {vb vb' tb tb' ob ob' lo lo' : ℕ} {ρ : H}
        {σ : TSel R₀.readerCount},
      PairReachT T hreaders code act couponOutL X X' ws ws' letterCup letterCup' tabF y t spec Site c₀ G c₀' G' ρ₀ σ₀
        e Ae e' Ae' vb vb' tb tb' ob ob' lo lo' ρ σ →
      Site e e' → inLettersC X' ws' e' = inLettersC X ws e ∧ outLettersC X' ws' e' = outLettersC X ws e)
    {c c' : CExpr R₀.signature} {A A' : List CToken} (hs : TSited spec Site c A c' A') :
    ∀ {vb vb' tb tb' ob ob' lo lo' : ℕ} {ρ : H} {σ : TSel R₀.readerCount},
      PairReachT T hreaders code act couponOutL X X' ws ws' letterCup letterCup' tabF y t spec Site c₀ G c₀' G' ρ₀ σ₀
        c A c' A' vb vb' tb tb' ob ob' lo lo' ρ σ →
      inLettersC X' ws' c' = inLettersC X ws c ∧ outLettersC X' ws' c' = outLettersC X ws c := by
  induction hs with
  | @refl c A _ _ =>
      intro vb vb' tb tb' ob ob' lo lo' ρ σ h
      have hw : ∀ e ∈ wordNodesFrom c ob lo, SameOK X X' ws ws' letterCup letterCup' tabF tabF' e.2.2 :=
        fun e he => hroot e ((wordNodes_reach h.reach).1 e he)
      obtain ⟨h1, h2, -, -⟩ := sameOK_letters hlo _ (sameOK_of_wordNodes _ ob lo hw)
      exact ⟨h1, h2⟩
  | comp τ τ' hf hg ihf ihg =>
      intro vb vb' tb tb' ob ob' lo lo' ρ σ h
      exact ⟨(ihf (PairReachT.compL h hf hg)).1, (ihg (PairReachT.compR h hf hg)).2⟩
  | tensor τ τ' hf hg ihf ihg =>
      intro vb vb' tb tb' ob ob' lo lo' ρ σ h
      obtain ⟨a1, a2⟩ := ihf (PairReachT.tensorL h hf hg)
      obtain ⟨b1, b2⟩ := ihg (PairReachT.tensorR h hf hg)
      refine ⟨?_, ?_⟩
      · show inLettersC X' ws' _ ++ inLettersC X' ws' _ = inLettersC X ws _ ++ inLettersC X ws _
        rw [a1, b1]
      · show outLettersC X' ws' _ ++ outLettersC X' ws' _ = outLettersC X ws _ ++ outLettersC X ws _
        rw [a2, b2]
  | site hs _ _ =>
      intro vb vb' tb tb' ob ob' lo lo' ρ σ h
      exact hsiteL h hs

/-- **The related arms of a reached tensor product have the same target letters**, under the hypotheses of
`letters_reachT`. -/
theorem outLetters_tensorR_reachT (hlo : X'.letterOf = X.letterOf)
    (hroot : ∀ e ∈ wordNodesFrom c₀ 0 0, SameOK X X' ws ws' letterCup letterCup' tabF tabF' e.2.2)
    (hsiteL : ∀ {e e' : CExpr R₀.signature} {Ae Ae' : List CToken} {vb vb' tb tb' ob ob' lo lo' : ℕ} {ρ : H}
        {σ : TSel R₀.readerCount},
      PairReachT T hreaders code act couponOutL X X' ws ws' letterCup letterCup' tabF y t spec Site c₀ G c₀' G' ρ₀ σ₀
        e Ae e' Ae' vb vb' tb tb' ob ob' lo lo' ρ σ →
      Site e e' → inLettersC X' ws' e' = inLettersC X ws e ∧ outLettersC X' ws' e' = outLettersC X ws e)
    {f g f' g' : CExpr R₀.signature} {Af Ag Af' Ag' : List CToken} {τ τ' : CToken}
    {vb vb' tb tb' ob ob' lo lo' : ℕ} {ρ : H} {σ : TSel R₀.readerCount}
    (hp : PairReachT T hreaders code act couponOutL X X' ws ws' letterCup letterCup' tabF y t spec Site c₀ G c₀' G' ρ₀
      σ₀ (.tensor f g) (Af ++ Ag ++ [τ]) (.tensor f' g') (Af' ++ Ag' ++ [τ']) vb vb' tb tb' ob ob' lo lo' ρ σ)
    (hf : TSited spec Site f Af f' Af') (hg : TSited spec Site g Ag g' Ag') :
    outLettersC X' ws' g' = outLettersC X ws g :=
  (letters_reachT hlo hroot hsiteL hg (PairReachT.tensorR hp hf hg)).2

/-- **The lifts of the turn coordinates split along a reached pair** (as `slotLifts_reachT`), when the related arms of
every reached tensor product have the same target letters. -/
theorem slotLifts_reachT_arms (wp wp' : CExpr R₀.signature → List ℕ)
    (hout : ∀ {f g f' g' : CExpr R₀.signature} {Af Ag Af' Ag' : List CToken} {τ τ' : CToken}
        {vb vb' tb tb' ob ob' lo lo' : ℕ} {ρ : H} {σ : TSel R₀.readerCount},
      PairReachT T hreaders code act couponOutL X X' ws ws' letterCup letterCup' tabF y t spec Site c₀ G c₀' G' ρ₀ σ₀
        (.tensor f g) (Af ++ Ag ++ [τ]) (.tensor f' g') (Af' ++ Ag' ++ [τ']) vb vb' tb tb' ob ob' lo lo' ρ σ →
      TSited spec Site f Af f' Af' → TSited spec Site g Ag g' Ag' → outLettersC X' ws' g' = outLettersC X ws g)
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
      have ho : outPC T X' ws' g' = outPC T X ws g := by simp only [outPC, hout hp hf hg]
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

end Arms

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

/-- **The private subterm of a reached pair is reached along the private flow** (as `privSubFlow_reachT`), when the
related arms of every reached tensor product have the same target letters. -/
theorem privSubFlow_reachT_arms {c₀ c₀' : CExpr R₀.signature} {G G' : List CToken} {ρ₀ : H}
    {σ₀ : TSel R₀.readerCount}
    (hout : ∀ {f g f' g' : CExpr R₀.signature} {Af Ag Af' Ag' : List CToken} {τ τ' : CToken}
        {vb vb' tb tb' ob ob' lo lo' : ℕ} {ρ : H} {σ : TSel R₀.readerCount},
      PairReachT T hreaders code act couponOutL X X' ws ws' letterCup letterCup' tabF y t spec Site c₀ G c₀' G' ρ₀ σ₀
        (.tensor f g) (Af ++ Ag ++ [τ]) (.tensor f' g') (Af' ++ Ag' ++ [τ']) vb vb' tb tb' ob ob' lo lo' ρ σ →
      TSited spec Site f Af f' Af' → TSited spec Site g Ag g' Ag' → outLettersC X' ws' g' = outLettersC X ws g)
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
      have ho : outPC T X' ws' g' = outPC T X ws g := by simp only [outPC, hout hp hf hg]
      show ∃ σ', SubFlow T hreaders code act (inPC T X' ws') (outPC T X' ws') X' ws' letterCup' couponOutL tabF' carries'
        y' t' f' vb' tb' lo' (permLift (outPC T X ws g) ρ) σ' c₀' 0 0 0 ρ₀ σ₀
      rw [← ho]
      exact ⟨_, SubFlow.trans (.tensorL .here) hs⟩
  | @tensorR f g f' g' Af Ag Af' Ag' τ τ' vb vb' tb tb' ob ob' lo lo' ρ σ hp hf hg ih =>
      obtain ⟨σ', hs⟩ := ih
      exact ⟨_, SubFlow.trans (.tensorR .here) hs⟩

/-- **The private subterm of a reached pair is reached along the private flow**, when the word nodes of the public
root agree off the sites, the reached sites keep their letters and the reached private composites are not local
tensors read at once. -/
theorem privSubFlow_reachT_sites {c₀ c₀' : CExpr R₀.signature} {G G' : List CToken} {ρ₀ : H}
    {σ₀ : TSel R₀.readerCount} (hlo : X'.letterOf = X.letterOf)
    (hroot : ∀ e ∈ wordNodesFrom c₀ 0 0, SameOK X X' ws ws' letterCup letterCup' tabF tabF' e.2.2)
    (hsiteL : ∀ {e e' : CExpr R₀.signature} {Ae Ae' : List CToken} {vb vb' tb tb' ob ob' lo lo' : ℕ} {ρ : H}
        {σ : TSel R₀.readerCount},
      PairReachT T hreaders code act couponOutL X X' ws ws' letterCup letterCup' tabF y t spec Site c₀ G c₀' G' ρ₀ σ₀
        e Ae e' Ae' vb vb' tb tb' ob ob' lo lo' ρ σ →
      Site e e' → inLettersC X' ws' e' = inLettersC X ws e ∧ outLettersC X' ws' e' = outLettersC X ws e)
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
      couponOutL tabF' carries' y' t' c' vb' tb' lo' ρ σ' c₀' 0 0 0 ρ₀ σ₀ :=
  privSubFlow_reachT_arms (fun hp hf hg => outLetters_tensorR_reachT hlo hroot hsiteL hp hf hg) hnt h

end PrivSub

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

/-- **The turn slots of a reached equal subterm agree** (the turn clause of `hrefl`, as `turnSlice_refl_lifts`), the
reached sites keeping their letters in place of the hypothesis on the arms of the reached tensor products. -/
theorem turnSlice_refl_sites (r : Record) (hlo : X'.letterOf = X.letterOf) (hnd : (Record.pubTags Cat K r).Nodup)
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
    (hsiteL : ∀ {e e' : CExpr P.R.signature} {Ae Ae' : List CToken} {vb vb' tb tb' ob ob' lo lo' : ℕ} {ρ : H}
        {σ : TSel P.R.readerCount},
      PairReachT T hreaders code act couponOutL X X' ws ws' letterCup letterCup' tabF y t (Record.specNode r) Site
        (Record.plusD Cat K r) (Record.pubTags Cat K r) (Record.evalWith Cat Ev K starts r).2
        (Record.privTags Cat Ev K starts r) ρ₀ σ₀ e Ae e' Ae' vb vb' tb tb' ob ob' lo lo' ρ σ →
      Site e e' → inLettersC X' ws' e' = inLettersC X ws e ∧ outLettersC X' ws' e' = outLettersC X ws e)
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
  obtain ⟨⟨r1, hr1⟩, ⟨r2, hr2⟩⟩ := slotLifts_reachT_arms wp wp'
    (fun hp hf hg => outLetters_tensorR_reachT hlo (fun e he => (hexp e he).1) hsiteL hp hf hg) h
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

end SymPlGH.Paper.Section14Record
