module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingTurnSlices

/-!
# `D⁺` and the evaluation expression are matched along the public flow (Section 14.10; proof of Lemma 14.23)

`D⁺` and the evaluation expression, related with the tags of their tokens (`tsited_root`), read from their roots along
the public flow, are matched (`flowMatch_plus_eval`): at every reached equal subterm they agree off the sites
(`sameOK_reachT`), at the same variables (`varsInv_reach`, `varsInv_refl`) and at the same turn slots
(`turnSlice_refl_siteMap`, the tags of `D⁺` distinct by `nodup_pubTags`); so every leaf carried through no site lies
off the sites (`leafIn_plus_eval`). The remaining facts are the reached composites (not a local tensor read at once)
and the flows on the reached sites.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

variable {P : PlusData} (Cat : PlusCatalogue P) (Ev : EvalData (P := P)) (K : RecordKit)
  (starts : ℕ → ℕ → ℕ → Bool)
variable {RT : RecordDatum P.L} {H : Type} [Group H]
  {T : LiftedLetters RT P.R.letters H} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = P.R.readerCount a}
  {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {couponOutL : H → Fin P.R.signature.coupons → RT.Perms → TSel P.R.readerCount → TSel P.R.readerCount}
  {carries : Fin P.R.signature.coupons → Bool}
  {X X' : CompressedExpansion P.R.signature} {ws ws' : WordProgram}
  {letterCup : ∀ a : Letter, OExpr P.R.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {letterCup' : ∀ a : Letter, OExpr P.R.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)]}
  {tabF tabF' : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel P.R.readerCount → TSel P.R.readerCount}
  {y y' t t' : List (Fin d)}

/-- **The reached equal subterms of `D⁺` and the evaluation expression agree off the sites at the same variables and
turn slots** (the hypothesis `hrefl` of `flowMatch_treach`), when the word nodes of `D⁺` agree off the sites, the
variable invariant holds at the roots, the tags of `D⁺` are distinct and the two oracles have the same slots at every
word node of the evaluation expression and its image under the site map. -/
theorem hrefl_plus_eval (r : Record) {Site : CExpr P.R.signature → CExpr P.R.signature → Prop}
    (hnd : (Record.pubTags Cat K r).Nodup)
    (h₀ : TSited (Record.specNode r) Site (Record.plusD Cat K r) (Record.pubTags Cat K r)
      (Record.evalWith Cat Ev K starts r).2 (Record.privTags Cat Ev K starts r))
    (hroot : ∀ e ∈ wordNodesFrom (Record.plusD Cat K r) 0 0,
      SameOK X X' ws ws' letterCup letterCup' tabF tabF' e.2.2)
    {Lt : ℕ → Prop} {special : CExpr P.R.signature → CExpr P.R.signature → List (Option ℕ) × List (Option (Fin d))}
    (hSiteT : ∀ e e' l s t, Site e e' → e' = .table l s t → Lt l)
    (hV : VarsInv X ws Lt special y y' (Record.plusD Cat K r) (Record.evalWith Cat Ev K starts r).2 0 0)
    {RA RA' : RecordDatum P.L} {hr : ∀ a, RA.readerCount a ≤ d} {hr' : ∀ a, RA'.readerCount a ≤ d}
    {A : SelAlg RA} {A' : SelAlg RA'} {O : ℕ → A.Sel} {O' : ℕ → A'.Sel}
    {Q : CExpr P.R.signature → A.Sel → Prop} {Q' : CExpr P.R.signature → A'.Sel → Prop}
    (ht : t = oracleTurns hr A O (Record.plusD Cat K r) 0)
    (ht' : t' = oracleTurns hr' A' O' (Record.evalWith Cat Ev K starts r).2 0)
    (hfit : OracleFits (turnCoords X letterCup ws) A O Q (Record.plusD Cat K r) 0)
    (hfit' : OracleFits (turnCoords X' letterCup' ws') A' O' Q' (Record.evalWith Cat Ev K starts r).2 0)
    (hnode : ∀ e' e, e' ∈ wordNodesFrom (Record.evalWith Cat Ev K starts r).2 0 0 →
      Record.privSiteMap Cat Ev K starts r e' = some e →
      selTurns hr' (A'.den (O' e'.1)) = selTurns hr (A.den (O e.1)))
    {ρ₀ : H} {σ₀ : TSel P.R.readerCount} {c : CExpr P.R.signature} {Ac : List CToken}
    {vb vb' tb tb' ob ob' lo lo' : ℕ} {ρ : H} {σ : TSel P.R.readerCount}
    (h : PairReachT T hreaders code act couponOutL X X' ws ws' letterCup letterCup' tabF y t (Record.specNode r) Site
      (Record.plusD Cat K r) (Record.pubTags Cat K r) (Record.evalWith Cat Ev K starts r).2
      (Record.privTags Cat Ev K starts r) ρ₀ σ₀ c Ac c Ac vb vb' tb tb' ob ob' lo lo' ρ σ)
    (hA : ∀ τ ∈ Ac, Record.specNode r τ.1 = false) :
    SameOK X X' ws ws' letterCup letterCup' tabF tabF' c ∧
      (y.drop vb).take (nVars c) = (y'.drop vb').take (nVars c) ∧
      (t.drop tb).take (nTurns X ws letterCup c) = (t'.drop tb').take (nTurns X' ws' letterCup' c) :=
  ⟨sameOK_reachT hroot h, varsInv_refl (varsInv_reach hSiteT hV h.reach),
    turnSlice_refl_siteMap Cat Ev K starts r hnd h₀ ht ht' hfit hfit' hnode h hA⟩

/-- **`D⁺` and the evaluation expression are matched along the public flow** from the root lift and input, when
every reached composite is not a local tensor read at once and the two flows agree on every reached site, under the
hypotheses of `tsited_root`, `nodup_pubTags` and `hrefl_plus_eval`. -/
theorem flowMatch_plus_eval (r : Record) (hst : starts = Record.runStarts Cat K r)
    (hsome : ∀ i, Record.specNode r i = true →
      ((Cat.nodePlus r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) K (r.exprLegs K) (fun _ => none)
          i (r.exprs.getD i (.cup 0))).isSome ↔
        (evalNode Cat Ev K (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) r (r.exprLegs K) (fun _ => none) i
          (r.exprs.getD i (.cup 0))).isSome))
    (hsP : ((evalFrom Cat Ev K (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) r (r.exprLegs K) 0 []
      r.exprs).getD r.rootNode none).isSome)
    (hsQ : ((Cat.plusFrom r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) K
      (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome)
    (hbelow : (r.below (r.exprs.length + 1) r.rootNode).Nodup)
    (hroot : ∀ e ∈ wordNodesFrom (Record.plusD Cat K r) 0 0,
      SameOK X X' ws ws' letterCup letterCup' tabF tabF' e.2.2)
    {Lt : ℕ → Prop} {special : CExpr P.R.signature → CExpr P.R.signature → List (Option ℕ) × List (Option (Fin d))}
    (hSiteT : ∀ e e' l s t, Record.SpecSite Cat (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) K Ev r e e' →
      e' = .table l s t → Lt l)
    (hV : VarsInv X ws Lt special y y' (Record.plusD Cat K r) (Record.evalWith Cat Ev K starts r).2 0 0)
    {RA RA' : RecordDatum P.L} {hr : ∀ a, RA.readerCount a ≤ d} {hr' : ∀ a, RA'.readerCount a ≤ d}
    {A : SelAlg RA} {A' : SelAlg RA'} {O : ℕ → A.Sel} {O' : ℕ → A'.Sel}
    {Q : CExpr P.R.signature → A.Sel → Prop} {Q' : CExpr P.R.signature → A'.Sel → Prop}
    (ht : t = oracleTurns hr A O (Record.plusD Cat K r) 0)
    (ht' : t' = oracleTurns hr' A' O' (Record.evalWith Cat Ev K starts r).2 0)
    (hfit : OracleFits (turnCoords X letterCup ws) A O Q (Record.plusD Cat K r) 0)
    (hfit' : OracleFits (turnCoords X' letterCup' ws') A' O' Q' (Record.evalWith Cat Ev K starts r).2 0)
    (hnode : ∀ e' e, e' ∈ wordNodesFrom (Record.evalWith Cat Ev K starts r).2 0 0 →
      Record.privSiteMap Cat Ev K starts r e' = some e →
      selTurns hr' (A'.den (O' e'.1)) = selTurns hr (A.den (O e.1)))
    {ρ₀ : H} {σ₀ : TSel P.R.readerCount}
    (hocc : ∀ {f g f' g' : CExpr P.R.signature} {Af Ag Af' Ag' : List CToken} {τ τ' : CToken}
        {vb vb' tb tb' ob ob' lo lo' : ℕ} {ρ : H} {σ : TSel P.R.readerCount},
      PairReachT T hreaders code act couponOutL X X' ws ws' letterCup letterCup' tabF y t (Record.specNode r)
        (Record.SpecSite Cat (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) K Ev r)
        (Record.plusD Cat K r) (Record.pubTags Cat K r) (Record.evalWith Cat Ev K starts r).2
        (Record.privTags Cat Ev K starts r) ρ₀ σ₀
        (.comp f g) (Af ++ Ag ++ [τ]) (.comp f' g') (Af' ++ Ag' ++ [τ']) vb vb' tb tb' ob ob' lo lo' ρ σ →
      TSited (Record.specNode r) (Record.SpecSite Cat (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) K Ev r)
        f Af f' Af' →
      TSited (Record.specNode r) (Record.SpecSite Cat (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) K Ev r)
        g Ag g' Ag' →
      (occReadNode carries f g || occReadLeg carries f g) = false)
    (hsite : ∀ {e e' : CExpr P.R.signature} {Ae Ae' : List CToken} {vb vb' tb tb' ob ob' lo lo' : ℕ} {ρ : H}
        {σ : TSel P.R.readerCount},
      PairReachT T hreaders code act couponOutL X X' ws ws' letterCup letterCup' tabF y t (Record.specNode r)
        (Record.SpecSite Cat (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) K Ev r)
        (Record.plusD Cat K r) (Record.pubTags Cat K r) (Record.evalWith Cat Ev K starts r).2
        (Record.privTags Cat Ev K starts r) ρ₀ σ₀ e Ae e' Ae' vb vb' tb tb' ob ob' lo lo' ρ σ →
      Record.SpecSite Cat (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) K Ev r e e' →
      SiteAt T hreaders code act couponOutL X X' ws ws' letterCup letterCup' tabF tabF' e e'
        ((y.drop vb).take (nVars e)) ((y'.drop vb').take (nVars e'))
        ((t.drop tb).take (nTurns X ws letterCup e)) ((t'.drop tb').take (nTurns X' ws' letterCup' e')) ρ σ) :
    FlowMatch T hreaders code act couponOutL carries X X' ws ws' letterCup letterCup' tabF tabF' y y' t t'
      (Record.plusD Cat K r) (Record.evalWith Cat Ev K starts r).2 0 0 0 0 ρ₀ σ₀ := by
  have h₀ := tsited_root Cat Ev K starts r hst hsome hsP hsQ
  have hnd := nodup_pubTags Cat K r hbelow
  exact flowMatch_treach hocc
    (fun hr' hA => hrefl_plus_eval Cat Ev K starts r hnd h₀ hroot hSiteT hV ht ht' hfit hfit' hnode hr' hA)
    hsite h₀

/-- **A leaf of `D⁺` carried through no site lies off the sites** of `D⁺` and the evaluation expression (`LeafIn`),
under the hypotheses of `flowMatch_plus_eval`. -/
theorem leafIn_plus_eval (r : Record) (hst : starts = Record.runStarts Cat K r)
    (hsome : ∀ i, Record.specNode r i = true →
      ((Cat.nodePlus r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) K (r.exprLegs K) (fun _ => none)
          i (r.exprs.getD i (.cup 0))).isSome ↔
        (evalNode Cat Ev K (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) r (r.exprLegs K) (fun _ => none) i
          (r.exprs.getD i (.cup 0))).isSome))
    (hsP : ((evalFrom Cat Ev K (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) r (r.exprLegs K) 0 []
      r.exprs).getD r.rootNode none).isSome)
    (hsQ : ((Cat.plusFrom r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) K
      (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome)
    (hbelow : (r.below (r.exprs.length + 1) r.rootNode).Nodup)
    (hroot : ∀ e ∈ wordNodesFrom (Record.plusD Cat K r) 0 0,
      SameOK X X' ws ws' letterCup letterCup' tabF tabF' e.2.2)
    {Lt : ℕ → Prop} {special : CExpr P.R.signature → CExpr P.R.signature → List (Option ℕ) × List (Option (Fin d))}
    (hSiteT : ∀ e e' l s t, Record.SpecSite Cat (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) K Ev r e e' →
      e' = .table l s t → Lt l)
    (hV : VarsInv X ws Lt special y y' (Record.plusD Cat K r) (Record.evalWith Cat Ev K starts r).2 0 0)
    {RA RA' : RecordDatum P.L} {hr : ∀ a, RA.readerCount a ≤ d} {hr' : ∀ a, RA'.readerCount a ≤ d}
    {A : SelAlg RA} {A' : SelAlg RA'} {O : ℕ → A.Sel} {O' : ℕ → A'.Sel}
    {Q : CExpr P.R.signature → A.Sel → Prop} {Q' : CExpr P.R.signature → A'.Sel → Prop}
    (ht : t = oracleTurns hr A O (Record.plusD Cat K r) 0)
    (ht' : t' = oracleTurns hr' A' O' (Record.evalWith Cat Ev K starts r).2 0)
    (hfit : OracleFits (turnCoords X letterCup ws) A O Q (Record.plusD Cat K r) 0)
    (hfit' : OracleFits (turnCoords X' letterCup' ws') A' O' Q' (Record.evalWith Cat Ev K starts r).2 0)
    (hnode : ∀ e' e, e' ∈ wordNodesFrom (Record.evalWith Cat Ev K starts r).2 0 0 →
      Record.privSiteMap Cat Ev K starts r e' = some e →
      selTurns hr' (A'.den (O' e'.1)) = selTurns hr (A.den (O e.1)))
    {ρ₀ : H} {σ₀ : TSel P.R.readerCount}
    (hocc : ∀ {f g f' g' : CExpr P.R.signature} {Af Ag Af' Ag' : List CToken} {τ τ' : CToken}
        {vb vb' tb tb' ob ob' lo lo' : ℕ} {ρ : H} {σ : TSel P.R.readerCount},
      PairReachT T hreaders code act couponOutL X X' ws ws' letterCup letterCup' tabF y t (Record.specNode r)
        (Record.SpecSite Cat (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) K Ev r)
        (Record.plusD Cat K r) (Record.pubTags Cat K r) (Record.evalWith Cat Ev K starts r).2
        (Record.privTags Cat Ev K starts r) ρ₀ σ₀
        (.comp f g) (Af ++ Ag ++ [τ]) (.comp f' g') (Af' ++ Ag' ++ [τ']) vb vb' tb tb' ob ob' lo lo' ρ σ →
      TSited (Record.specNode r) (Record.SpecSite Cat (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) K Ev r)
        f Af f' Af' →
      TSited (Record.specNode r) (Record.SpecSite Cat (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) K Ev r)
        g Ag g' Ag' →
      (occReadNode carries f g || occReadLeg carries f g) = false)
    (hsite : ∀ {e e' : CExpr P.R.signature} {Ae Ae' : List CToken} {vb vb' tb tb' ob ob' lo lo' : ℕ} {ρ : H}
        {σ : TSel P.R.readerCount},
      PairReachT T hreaders code act couponOutL X X' ws ws' letterCup letterCup' tabF y t (Record.specNode r)
        (Record.SpecSite Cat (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) K Ev r)
        (Record.plusD Cat K r) (Record.pubTags Cat K r) (Record.evalWith Cat Ev K starts r).2
        (Record.privTags Cat Ev K starts r) ρ₀ σ₀ e Ae e' Ae' vb vb' tb tb' ob ob' lo lo' ρ σ →
      Record.SpecSite Cat (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) K Ev r e e' →
      SiteAt T hreaders code act couponOutL X X' ws ws' letterCup letterCup' tabF tabF' e e'
        ((y.drop vb).take (nVars e)) ((y'.drop vb').take (nVars e'))
        ((t.drop tb).take (nTurns X ws letterCup e)) ((t'.drop tb').take (nTurns X' ws' letterCup' e')) ρ σ)
    {o o' p p' : ℕ} (hp : LeafPath (Record.SpecSite Cat (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) K Ev r)
      (Record.plusD Cat K r) (Record.evalWith Cat Ev K starts r).2 o o' p p') :
    LeafIn T hreaders code act couponOutL carries X X' ws ws' letterCup letterCup' tabF tabF' y y' t t'
      (Record.plusD Cat K r) (Record.evalWith Cat Ev K starts r).2 0 0 0 0 ρ₀ σ₀ o o' p p' := by
  have h₀ := tsited_root Cat Ev K starts r hst hsome hsP hsQ
  have hnd := nodup_pubTags Cat K r hbelow
  exact leafIn_treach_at hocc
    (fun hr' hA => hrefl_plus_eval Cat Ev K starts r hnd h₀ hroot hSiteT hV ht ht' hfit hfit' hnode hr' hA)
    hsite h₀ .root hp

end SymPlGH.Paper.Section14Record
