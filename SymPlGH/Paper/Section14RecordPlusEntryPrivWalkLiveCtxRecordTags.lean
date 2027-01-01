module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxRecordRail

/-!
# The context of the sites of a record with the tags of its holes (Section 14.10; proof of Lemma 14.23)

`ctx_plus_eval` with the tags of the holes of the context kept (`ctx_plus_eval_tags`): the holes of the context carry
the tags of `D⁺` and of the evaluation expression (`CtxTags`), as `ctxAt_plus_eval` gives them at the roots, and at the record kit over the expansion with unread rail caps
(`ctx_plus_eval_kitRail_tags`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

section CtxRecord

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

set_option hygiene false in
local notation "𝐒𝐒" => Record.SpecSite Cat (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) K Ev r
set_option hygiene false in
local notation "𝐒𝐊" => Record.SpecSiteK Cat Ev K (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) r

/-- **`D⁺` and the evaluation expression are the fillings of a context of the sites matched along the public flow**
(proof of Lemma 14.23): under the hypotheses of `flowMatch_plus_eval` and with the nodes below the root listed once,
there is a context whose fillings are `D⁺` and the evaluation expression, whose holes carry the sites of the record and
are the blocks of special nodes (`Record.StripSiteCtx`), matched along the public flow from the roots, on whose common
subterms the site map is the leaf map, and whose holes carry the tags of the two expressions (`CtxTags`). -/
theorem ctx_plus_eval_tags (r : Record) (hst : starts = Record.runStarts Cat K r)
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
    (hSiteT : ∀ e e' l s t, 𝐒𝐒 e e' → e' = .table l s t → Lt l)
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
      PairReachT T hreaders code act couponOutL X X' ws ws' letterCup letterCup' tabF y t (Record.specNode r) (𝐒𝐒)
        (Record.plusD Cat K r) (Record.pubTags Cat K r) (Record.evalWith Cat Ev K starts r).2
        (Record.privTags Cat Ev K starts r) ρ₀ σ₀
        (.comp f g) (Af ++ Ag ++ [τ]) (.comp f' g') (Af' ++ Ag' ++ [τ']) vb vb' tb tb' ob ob' lo lo' ρ σ →
      TSited (Record.specNode r) (𝐒𝐒) f Af f' Af' → TSited (Record.specNode r) (𝐒𝐒) g Ag g' Ag' →
      (occReadNode carries f g || occReadLeg carries f g) = false)
    (hsite : ∀ {e e' : CExpr P.R.signature} {Ae Ae' : List CToken} {vb vb' tb tb' ob ob' lo lo' : ℕ} {ρ : H}
        {σ : TSel P.R.readerCount},
      PairReachT T hreaders code act couponOutL X X' ws ws' letterCup letterCup' tabF y t (Record.specNode r) (𝐒𝐒)
        (Record.plusD Cat K r) (Record.pubTags Cat K r) (Record.evalWith Cat Ev K starts r).2
        (Record.privTags Cat Ev K starts r) ρ₀ σ₀ e Ae e' Ae' vb vb' tb tb' ob ob' lo lo' ρ σ → 𝐒𝐒 e e' →
      SiteFrameAt T hreaders code act couponOutL X X' ws ws' letterCup letterCup' tabF tabF' e e'
        ((y.drop vb).take (nVars e)) ((y'.drop vb').take (nVars e'))
        ((t.drop tb).take (nTurns X ws letterCup e)) ((t'.drop tb').take (nTurns X' ws' letterCup' e')) ρ σ) :
    ∃ Kc : SiteCtx P.R.signature, Kc.fillL = Record.plusD Cat K r ∧
      Kc.fillR = (Record.evalWith Cat Ev K starts r).2 ∧ Kc.HolesOK (𝐒𝐒) ∧ Record.StripSiteCtx Cat Ev K starts r Kc ∧
      CtxMatch T hreaders code act couponOutL carries X X' ws ws' letterCup letterCup' tabF tabF' y y' t t' Kc
        0 0 0 0 ρ₀ σ₀ ∧
      (∀ (k o : ℕ) (N : CExpr P.R.signature), (k, o, N) ∈ wordNodesFrom (Record.evalWith Cat Ev K starts r).2 0 0 →
        Kc.OffAtR 0 o → ∃ k', (k', Kc.offMapR 0 0 o, N) ∈ wordNodesFrom (Record.plusD Cat K r) 0 0 ∧
          Record.privSiteMap Cat Ev K starts r (k, o, N) = some (k', Kc.offMapR 0 0 o, N)) ∧
      CtxTags (Record.specNode r) (𝐒𝐊) Kc (Record.pubTags Cat K r) (Record.privTags Cat Ev K starts r) := by
  have h₀ := tsited_root Cat Ev K starts r hst hsome hsP hsQ
  have h₀K := tsitedK_root Cat Ev K starts r hst hsome hsP hsQ
  have hnd := nodup_pubTags Cat K r hbelow
  obtain ⟨Kc, h1, h2, h3, h4, h5⟩ := ctxAt_plus_eval Cat Ev K starts (carries := carries) (y' := y') (t' := t')
    (tabF' := tabF') r hnd h₀ (ρ₀ := ρ₀) (σ₀ := σ₀) hocc
    (fun hr' hA => hrefl_plus_eval Cat Ev K starts r hnd h₀ hroot hSiteT hV ht ht' hfit hfit' hnode hr' hA)
    hsite h₀K .root
  refine ⟨Kc, h1, h2, SiteCtx.HolesOK.mono (fun d d' ⟨B, B', h⟩ => h.specSite) h3.holesOK, ?_, h4, h5, h3⟩
  intro e e' oE oE' wE wE' hH
  obtain ⟨B, B', hs, -, -, ⟨l, rr, hw, hl⟩, ⟨l', rr', hw', hl'⟩, hm, hm'⟩ := CtxTags.hole_tags hH h3
  obtain ⟨i, hsi, hp, hq, rfl, rfl⟩ := hs
  rw [h1] at hw hm
  rw [h2] at hw' hm'
  simp only [Nat.zero_add] at hl hl'
  subst hl hl'
  have hokP := (privTags_tagOK Cat Ev K starts r hsP).1
  have hokQ := (pubTags_tagOK Cat K r hsQ).1
  refine ⟨i, hsi, hp, hq, fun k oo N hk => hm' k oo N hk, fun k oo N hk => hm k oo N hk, ?_, ?_⟩
  · refine tags_block_iff _ _ _ hokP (nodup_privTags Cat Ev K starts r hbelow) i e' ?_ l' rr' hw'
    rw [privTm_spec Cat Ev K starts r hsi, hq]; rfl
  · refine tags_block_iff _ _ _ hokQ (nodup_pubTags Cat K r hbelow) i e ?_ l rr hw
    subst hst
    rw [pubTm_spec Cat K r hsi, hp]; rfl

/-- **`D⁺` and the evaluation expression are the fillings of a context of the sites matched along the public flow, at the
empty turn tuples**
(proof of Lemma 14.23): under the hypotheses of `flowMatch_plus_eval` and with the nodes below the root listed once,
there is a context whose fillings are `D⁺` and the evaluation expression, whose holes carry the sites of the record and
are the blocks of special nodes (`Record.StripSiteCtx`), matched along the public flow from the roots at the empty
turn tuples (as `ctx_plus_eval_tags`, with no oracle), on whose common
subterms the site map is the leaf map, and whose holes carry the tags of the two expressions (`CtxTags`). -/
theorem ctx_plus_eval_tags_nil (r : Record) (hst : starts = Record.runStarts Cat K r)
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
    (hSiteT : ∀ e e' l s t, 𝐒𝐒 e e' → e' = .table l s t → Lt l)
    (hV : VarsInv X ws Lt special y y' (Record.plusD Cat K r) (Record.evalWith Cat Ev K starts r).2 0 0)
    {ρ₀ : H} {σ₀ : TSel P.R.readerCount}
    (hocc : ∀ {f g f' g' : CExpr P.R.signature} {Af Ag Af' Ag' : List CToken} {τ τ' : CToken}
        {vb vb' tb tb' ob ob' lo lo' : ℕ} {ρ : H} {σ : TSel P.R.readerCount},
      PairReachT T hreaders code act couponOutL X X' ws ws' letterCup letterCup' tabF y [] (Record.specNode r) (𝐒𝐒)
        (Record.plusD Cat K r) (Record.pubTags Cat K r) (Record.evalWith Cat Ev K starts r).2
        (Record.privTags Cat Ev K starts r) ρ₀ σ₀
        (.comp f g) (Af ++ Ag ++ [τ]) (.comp f' g') (Af' ++ Ag' ++ [τ']) vb vb' tb tb' ob ob' lo lo' ρ σ →
      TSited (Record.specNode r) (𝐒𝐒) f Af f' Af' → TSited (Record.specNode r) (𝐒𝐒) g Ag g' Ag' →
      (occReadNode carries f g || occReadLeg carries f g) = false)
    (hsite : ∀ {e e' : CExpr P.R.signature} {Ae Ae' : List CToken} {vb vb' tb tb' ob ob' lo lo' : ℕ} {ρ : H}
        {σ : TSel P.R.readerCount},
      PairReachT T hreaders code act couponOutL X X' ws ws' letterCup letterCup' tabF y [] (Record.specNode r) (𝐒𝐒)
        (Record.plusD Cat K r) (Record.pubTags Cat K r) (Record.evalWith Cat Ev K starts r).2
        (Record.privTags Cat Ev K starts r) ρ₀ σ₀ e Ae e' Ae' vb vb' tb tb' ob ob' lo lo' ρ σ → 𝐒𝐒 e e' →
      SiteFrameAt T hreaders code act couponOutL X X' ws ws' letterCup letterCup' tabF tabF' e e'
        ((y.drop vb).take (nVars e)) ((y'.drop vb').take (nVars e'))
        (([].drop tb).take (nTurns X ws letterCup e)) (([].drop tb').take (nTurns X' ws' letterCup' e')) ρ σ) :
    ∃ Kc : SiteCtx P.R.signature, Kc.fillL = Record.plusD Cat K r ∧
      Kc.fillR = (Record.evalWith Cat Ev K starts r).2 ∧ Kc.HolesOK (𝐒𝐒) ∧ Record.StripSiteCtx Cat Ev K starts r Kc ∧
      CtxMatch T hreaders code act couponOutL carries X X' ws ws' letterCup letterCup' tabF tabF' y y' [] [] Kc
        0 0 0 0 ρ₀ σ₀ ∧
      (∀ (k o : ℕ) (N : CExpr P.R.signature), (k, o, N) ∈ wordNodesFrom (Record.evalWith Cat Ev K starts r).2 0 0 →
        Kc.OffAtR 0 o → ∃ k', (k', Kc.offMapR 0 0 o, N) ∈ wordNodesFrom (Record.plusD Cat K r) 0 0 ∧
          Record.privSiteMap Cat Ev K starts r (k, o, N) = some (k', Kc.offMapR 0 0 o, N)) ∧
      CtxTags (Record.specNode r) (𝐒𝐊) Kc (Record.pubTags Cat K r) (Record.privTags Cat Ev K starts r) := by
  have h₀ := tsited_root Cat Ev K starts r hst hsome hsP hsQ
  have h₀K := tsitedK_root Cat Ev K starts r hst hsome hsP hsQ
  have hnd := nodup_pubTags Cat K r hbelow
  obtain ⟨Kc, h1, h2, h3, h4, h5⟩ := ctxAt_plus_eval Cat Ev K starts (carries := carries) (y' := y') (t := []) (t' := [])
    (tabF' := tabF') r hnd h₀ (ρ₀ := ρ₀) (σ₀ := σ₀) hocc
    (fun hr' _ => ⟨sameOK_reachT hroot hr', varsInv_refl (varsInv_reach hSiteT hV hr'.reach), by simp⟩)
    hsite h₀K .root
  refine ⟨Kc, h1, h2, SiteCtx.HolesOK.mono (fun d d' ⟨B, B', h⟩ => h.specSite) h3.holesOK, ?_, h4, h5, h3⟩
  intro e e' oE oE' wE wE' hH
  obtain ⟨B, B', hs, -, -, ⟨l, rr, hw, hl⟩, ⟨l', rr', hw', hl'⟩, hm, hm'⟩ := CtxTags.hole_tags hH h3
  obtain ⟨i, hsi, hp, hq, rfl, rfl⟩ := hs
  rw [h1] at hw hm
  rw [h2] at hw' hm'
  simp only [Nat.zero_add] at hl hl'
  subst hl hl'
  have hokP := (privTags_tagOK Cat Ev K starts r hsP).1
  have hokQ := (pubTags_tagOK Cat K r hsQ).1
  refine ⟨i, hsi, hp, hq, fun k oo N hk => hm' k oo N hk, fun k oo N hk => hm k oo N hk, ?_, ?_⟩
  · refine tags_block_iff _ _ _ hokP (nodup_privTags Cat Ev K starts r hbelow) i e' ?_ l' rr' hw'
    rw [privTm_spec Cat Ev K starts r hsi, hq]; rfl
  · refine tags_block_iff _ _ _ hokQ (nodup_pubTags Cat K r hbelow) i e ?_ l rr hw
    subst hst
    rw [pubTm_spec Cat K r hsi, hp]; rfl

end CtxRecord

section Kit

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.Paper.Section14RecordKit
open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation
  SymPlGH.UnitEquation

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option hygiene false in
local notation "𝐁" => routeBlocks X
set_option hygiene false in
local notation "𝐕" => routeBanks X
set_option hygiene false in
local notation "𝐱" => kitExtra X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐑" => routeTyping X
set_option hygiene false in
local notation "𝐂" => plusCatalogue X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐐" => plusDataKit X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐄" => kitEvalData X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐭𝐛𝐥" => plusEvalTableT X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))
  (kitIslandTable X (routeBlocks X) (routeBanks X))
set_option hygiene false in
local notation "𝐢𝐬𝐥" => islandSitesB (kitForced X (routeBlocks X) (routeBanks X))
  ((plusDataKit X (routeBlocks X) (routeBanks X)).code
    (1 : (plusTDatum X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).Perms))
set_option hygiene false in
local notation "𝐋𝐭" => (fun l : ℕ => l = plusTrLabel X (routeTyping X))


set_option hygiene false in
local notation "𝐬𝐭" => Record.runStarts (plusCatalogue X (routeBlocks X) (routeBanks X)) (recordKit X r') r
set_option hygiene false in
local notation "𝐞𝐯" => (Record.evalWith (plusCatalogue X (routeBlocks X) (routeBanks X))
  (kitEvalData X (routeBlocks X) (routeBanks X)) (recordKit X r')
  (Record.runStarts (plusCatalogue X (routeBlocks X) (routeBanks X)) (recordKit X r') r) r).2
set_option hygiene false in
local notation "𝐰𝐬" => Record.tws (plusCatalogue X (routeBlocks X) (routeBanks X)) (recordKit X r') r
set_option hygiene false in
local notation "𝐰𝐬𝐩" => (Record.evalWith (plusCatalogue X (routeBlocks X) (routeBanks X))
  (kitEvalData X (routeBlocks X) (routeBanks X)) (recordKit X r')
  (Record.runStarts (plusCatalogue X (routeBlocks X) (routeBanks X)) (recordKit X r') r) r).1
set_option hygiene false in
local notation "𝐗𝐩" => { (plusDataKit X (routeBlocks X) (routeBanks X)).X with
  table := plusEvalTableT X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))
    (kitIslandTable X (routeBlocks X) (routeBanks X)) }
set_option hygiene false in
local notation "𝐭𝐅" => T.liftTabF I laws hreaders (plusDataKit X (routeBlocks X) (routeBanks X)).X
  (Record.tws (plusCatalogue X (routeBlocks X) (routeBanks X)) (recordKit X r') r) couponOutL
set_option hygiene false in
local notation "𝐗𝐫" => datumExpansionAt (plusLo X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X)))
  ((plusCore X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).lo_dual_datum
    (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)) (routeRail X)
  (plusIslandTableI X (routeBlocks X) (routeBanks X))
set_option hygiene false in
local notation "𝐭𝐅𝐫" => T.liftTabF I laws hreaders (𝐗𝐫) (𝐰𝐬𝐩) couponOutL
set_option hygiene false in
local notation "𝐒𝐒" => Record.SpecSite (plusCatalogue X (routeBlocks X) (routeBanks X))
  ((plusCatalogue X (routeBlocks X) (routeBanks X)).stdLegS r.program
    (Record.fwdOut (plusCatalogue X (routeBlocks X) (routeBanks X)) (recordKit X r') r) (𝐬𝐭))
  (recordKit X r') (kitEvalData X (routeBlocks X) (routeBanks X)) r
set_option hygiene false in
local notation "𝐲𝐩" =>
  fillTuple dflt (siteFrom (plusDataKit X (routeBlocks X) (routeBanks X)).X (𝐰𝐬)
    (fun l : ℕ => l = plusTrLabel X (routeTyping X))
    (islandSitesB (kitForced X (routeBlocks X) (routeBanks X))
      ((plusDataKit X (routeBlocks X) (routeBanks X)).code
        (1 : (plusTDatum X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).Perms)))
    (Record.plusD (plusCatalogue X (routeBlocks X) (routeBanks X)) (recordKit X r') r) (𝐞𝐯)).1 y w

/-- **At the closed record at the end of the run `D⁺` and the evaluation expression are the two fillings of a
context, with the tags of its holes, of the sites matched along the public flow over the expansion with unread rail caps** and the island table of
the probes at the record kit (proof of Lemma 14.23): the holes of the context carry the sites of the record and are the
blocks of special nodes, the context is matched from the roots at the unit lift and the empty input, the private tuple
the public tuple converted on the sites of the comparison, the turn slots read from two oracles fitting the two
expressions, and on the common subterms the site map is the leaf map of the context; when the oracles have the same
turns at the word nodes related by the site map and the two flows agree on every reached site. -/
theorem ctx_plus_eval_kitRail_tags (r' : ℕ) {r : Record} {root : ℕ} (h : RunInv (recordKit X r') r)
    (hp : PlusInv 𝐂 (recordKit X r') r) (hcl : r.IsClosed root) {RT : RecordDatum (𝐐).L} {H : Type} [Group H]
    (T : LiftedLetters RT (𝐐).R.letters H)
    {mat : ∀ k, Matrix (WordIdx T.dim ((𝐐).R.signature.output k)) (WordIdx T.dim ((𝐐).R.signature.input k)) (𝐐).L.K}
    (I : T.CouponImage mat) (laws : RT.Laws) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = (𝐐).R.readerCount a)
    (couponOutL : H → Fin (𝐐).R.signature.coupons → RT.Perms → TSel (𝐐).R.readerCount → TSel (𝐐).R.readerCount)
    (code : RT.Perms ↪ Fin (𝐐).labels) (act : H → RT.Perms → RT.Perms) (carries : Fin (𝐐).R.signature.coupons → Bool)
    (letterCup : ∀ a : Letter, OExpr (𝐐).R.signature [] [(𝐐).X.letterOf a, (𝐐).X.letterOf (dualLetter a)])
    (letterCup' : ∀ a : Letter, OExpr (𝐐).R.signature [] [(𝐗𝐫).letterOf a, (𝐗𝐫).letterOf (dualLetter a)])
    (dflt : Fin (𝐐).labels) (y w : List (Fin (𝐐).labels))
    (hy : y.length = nVars (Record.plusD 𝐂 (recordKit X r') r))
    {RA RA' : RecordDatum (𝐐).L} {hr : ∀ a, RA.readerCount a ≤ (𝐐).labels} {hr' : ∀ a, RA'.readerCount a ≤ (𝐐).labels}
    (A : SelAlg RA) (A' : SelAlg RA') (O : ℕ → A.Sel) (O' : ℕ → A'.Sel)
    (Q : CExpr (𝐐).R.signature → A.Sel → Prop) (Q' : CExpr (𝐐).R.signature → A'.Sel → Prop)
    (hfit : OracleFits (turnCoords (𝐐).X letterCup (𝐰𝐬)) A O Q (Record.plusD 𝐂 (recordKit X r') r) 0)
    (hfit' : OracleFits (turnCoords (𝐗𝐫) letterCup' (𝐰𝐬𝐩)) A' O' Q' (𝐞𝐯) 0)
    (hnode : ∀ e' e, e' ∈ wordNodesFrom (𝐞𝐯) 0 0 →
      Record.privSiteMap 𝐂 𝐄 (recordKit X r') (𝐬𝐭) r e' = some e →
      selTurns hr' (A'.den (O' e'.1)) = selTurns hr (A.den (O e.1)))
    (hsite : ∀ {e e' : CExpr (𝐐).R.signature} {Ae Ae' : List CToken} {vb vb' tb tb' ob ob' lo lo' : ℕ} {ρ : H}
        {σ : TSel (𝐐).R.readerCount},
      PairReachT T hreaders code act couponOutL (𝐐).X (𝐗𝐫) (𝐰𝐬) (𝐰𝐬𝐩) letterCup letterCup' (𝐭𝐅) y
        (oracleTurns hr A O (Record.plusD 𝐂 (recordKit X r') r) 0) (Record.specNode r) (𝐒𝐒)
        (Record.plusD 𝐂 (recordKit X r') r) (Record.pubTags 𝐂 (recordKit X r') r) (𝐞𝐯)
        (Record.privTags 𝐂 𝐄 (recordKit X r') (𝐬𝐭) r) 1 [] e Ae e' Ae' vb vb' tb tb' ob ob' lo lo' ρ σ →
      𝐒𝐒 e e' →
      SiteFrameAt T hreaders code act couponOutL (𝐐).X (𝐗𝐫) (𝐰𝐬) (𝐰𝐬𝐩) letterCup letterCup' (𝐭𝐅) (𝐭𝐅𝐫) e e'
        ((y.drop vb).take (nVars e)) (((𝐲𝐩).drop vb').take (nVars e'))
        (((oracleTurns hr A O (Record.plusD 𝐂 (recordKit X r') r) 0).drop tb).take (nTurns (𝐐).X (𝐰𝐬) letterCup e))
        (((oracleTurns hr' A' O' (𝐞𝐯) 0).drop tb').take (nTurns (𝐗𝐫) (𝐰𝐬𝐩) letterCup' e')) ρ σ) :
    ∃ Kc : SiteCtx (𝐐).R.signature, Kc.fillL = Record.plusD 𝐂 (recordKit X r') r ∧ Kc.fillR = (𝐞𝐯) ∧
      Kc.HolesOK (𝐒𝐒) ∧ Record.StripSiteCtx 𝐂 𝐄 (recordKit X r') (𝐬𝐭) r Kc ∧
      CtxMatch T hreaders code act couponOutL carries (𝐐).X (𝐗𝐫) (𝐰𝐬) (𝐰𝐬𝐩) letterCup letterCup' (𝐭𝐅) (𝐭𝐅𝐫) y
        (𝐲𝐩) (oracleTurns hr A O (Record.plusD 𝐂 (recordKit X r') r) 0) (oracleTurns hr' A' O' (𝐞𝐯) 0) Kc 0 0 0 0 1 [] ∧
      (∀ (k o : ℕ) (N : CExpr (𝐐).R.signature), (k, o, N) ∈ wordNodesFrom (𝐞𝐯) 0 0 → Kc.OffAtR 0 o →
        ∃ k', (k', Kc.offMapR 0 0 o, N) ∈ wordNodesFrom (Record.plusD 𝐂 (recordKit X r') r) 0 0 ∧
          Record.privSiteMap 𝐂 𝐄 (recordKit X r') (𝐬𝐭) r (k, o, N) = some (k', Kc.offMapR 0 0 o, N)) ∧
      CtxTags (Record.specNode r) (Record.SpecSiteK 𝐂 𝐄 (recordKit X r')
        (𝐂.stdLegS r.program (Record.fwdOut 𝐂 (recordKit X r') r) (𝐬𝐭)) r) Kc
        (Record.pubTags 𝐂 (recordKit X r') r) (Record.privTags 𝐂 𝐄 (recordKit X r') (𝐬𝐭) r) :=
  ctx_plus_eval_tags 𝐂 𝐄 (recordKit X r') (𝐬𝐭) r rfl (T := T) (hreaders := hreaders) (code := code)
    (act := act) (couponOutL := couponOutL) (carries := carries) (RA := RA) (RA' := RA') (hr := hr) (hr' := hr')
    (A := A) (A' := A') (O := O) (O' := O') (Q := Q) (Q' := Q') (ρ₀ := (1 : H)) (σ₀ := [])
    (specSome_outcome X r' h hp hcl) (evalRoot_outcome X r' h hp hcl) (plusRoot_outcome X r' h hp hcl)
    (below_nodup_outcome X r' h hcl)
    (sameOK_root_outcome_rail X r' h hp hcl T I laws hreaders couponOutL letterCup letterCup')
    (fun e e' l s t hS he => specSite_not_table 𝐂 𝐄 (recordKit X r') r _ 𝐋𝐭 e e' l s t hS he)
    (varsInv_root_outcome X r' h hp hcl dflt y w hy) rfl rfl hfit hfit' hnode
    (fun hrc hf _ => occRead_plus_eval_outcome X r' h hp hcl (𝐬𝐭) carries hrc hf) hsite

/-- **At the closed record at the end of the run `D⁺` and the evaluation expression are the two fillings of a
context, with the tags of its holes, of the sites matched along the public flow over the expansion with unread rail caps** and the island table of
the probes at the record kit (proof of Lemma 14.23): the holes of the context carry the sites of the record and are the
blocks of special nodes, the context is matched from the roots at the unit lift and the empty input, the private tuple
the public tuple converted on the sites of the comparison, the empty turn tuples, and on the common subterms the site
map is the leaf map of the context; when the two flows agree on every reached site. -/
theorem ctx_plus_eval_kitRail_tags_nil (r' : ℕ) {r : Record} {root : ℕ} (h : RunInv (recordKit X r') r)
    (hp : PlusInv 𝐂 (recordKit X r') r) (hcl : r.IsClosed root) {RT : RecordDatum (𝐐).L} {H : Type} [Group H]
    (T : LiftedLetters RT (𝐐).R.letters H)
    {mat : ∀ k, Matrix (WordIdx T.dim ((𝐐).R.signature.output k)) (WordIdx T.dim ((𝐐).R.signature.input k)) (𝐐).L.K}
    (I : T.CouponImage mat) (laws : RT.Laws) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = (𝐐).R.readerCount a)
    (couponOutL : H → Fin (𝐐).R.signature.coupons → RT.Perms → TSel (𝐐).R.readerCount → TSel (𝐐).R.readerCount)
    (code : RT.Perms ↪ Fin (𝐐).labels) (act : H → RT.Perms → RT.Perms) (carries : Fin (𝐐).R.signature.coupons → Bool)
    (letterCup : ∀ a : Letter, OExpr (𝐐).R.signature [] [(𝐐).X.letterOf a, (𝐐).X.letterOf (dualLetter a)])
    (letterCup' : ∀ a : Letter, OExpr (𝐐).R.signature [] [(𝐗𝐫).letterOf a, (𝐗𝐫).letterOf (dualLetter a)])
    (dflt : Fin (𝐐).labels) (y w : List (Fin (𝐐).labels))
    (hy : y.length = nVars (Record.plusD 𝐂 (recordKit X r') r))
    (hsite : ∀ {e e' : CExpr (𝐐).R.signature} {Ae Ae' : List CToken} {vb vb' tb tb' ob ob' lo lo' : ℕ} {ρ : H}
        {σ : TSel (𝐐).R.readerCount},
      PairReachT T hreaders code act couponOutL (𝐐).X (𝐗𝐫) (𝐰𝐬) (𝐰𝐬𝐩) letterCup letterCup' (𝐭𝐅) y
        [] (Record.specNode r) (𝐒𝐒)
        (Record.plusD 𝐂 (recordKit X r') r) (Record.pubTags 𝐂 (recordKit X r') r) (𝐞𝐯)
        (Record.privTags 𝐂 𝐄 (recordKit X r') (𝐬𝐭) r) 1 [] e Ae e' Ae' vb vb' tb tb' ob ob' lo lo' ρ σ →
      𝐒𝐒 e e' →
      SiteFrameAt T hreaders code act couponOutL (𝐐).X (𝐗𝐫) (𝐰𝐬) (𝐰𝐬𝐩) letterCup letterCup' (𝐭𝐅) (𝐭𝐅𝐫) e e'
        ((y.drop vb).take (nVars e)) (((𝐲𝐩).drop vb').take (nVars e'))
        (([].drop tb).take (nTurns (𝐐).X (𝐰𝐬) letterCup e))
        (([].drop tb').take (nTurns (𝐗𝐫) (𝐰𝐬𝐩) letterCup' e')) ρ σ) :
    ∃ Kc : SiteCtx (𝐐).R.signature, Kc.fillL = Record.plusD 𝐂 (recordKit X r') r ∧ Kc.fillR = (𝐞𝐯) ∧
      Kc.HolesOK (𝐒𝐒) ∧ Record.StripSiteCtx 𝐂 𝐄 (recordKit X r') (𝐬𝐭) r Kc ∧
      CtxMatch T hreaders code act couponOutL carries (𝐐).X (𝐗𝐫) (𝐰𝐬) (𝐰𝐬𝐩) letterCup letterCup' (𝐭𝐅) (𝐭𝐅𝐫) y
        (𝐲𝐩) [] [] Kc 0 0 0 0 1 [] ∧
      (∀ (k o : ℕ) (N : CExpr (𝐐).R.signature), (k, o, N) ∈ wordNodesFrom (𝐞𝐯) 0 0 → Kc.OffAtR 0 o →
        ∃ k', (k', Kc.offMapR 0 0 o, N) ∈ wordNodesFrom (Record.plusD 𝐂 (recordKit X r') r) 0 0 ∧
          Record.privSiteMap 𝐂 𝐄 (recordKit X r') (𝐬𝐭) r (k, o, N) = some (k', Kc.offMapR 0 0 o, N)) ∧
      CtxTags (Record.specNode r) (Record.SpecSiteK 𝐂 𝐄 (recordKit X r')
        (𝐂.stdLegS r.program (Record.fwdOut 𝐂 (recordKit X r') r) (𝐬𝐭)) r) Kc
        (Record.pubTags 𝐂 (recordKit X r') r) (Record.privTags 𝐂 𝐄 (recordKit X r') (𝐬𝐭) r) :=
  ctx_plus_eval_tags_nil 𝐂 𝐄 (recordKit X r') (𝐬𝐭) r rfl (T := T) (hreaders := hreaders) (code := code)
    (act := act) (couponOutL := couponOutL) (carries := carries)
    (ρ₀ := (1 : H)) (σ₀ := [])
    (specSome_outcome X r' h hp hcl) (evalRoot_outcome X r' h hp hcl) (plusRoot_outcome X r' h hp hcl)
    (below_nodup_outcome X r' h hcl)
    (sameOK_root_outcome_rail X r' h hp hcl T I laws hreaders couponOutL letterCup letterCup')
    (fun e e' l s t hS he => specSite_not_table 𝐂 𝐄 (recordKit X r') r _ 𝐋𝐭 e e' l s t hS he)
    (varsInv_root_outcome X r' h hp hcl dflt y w hy)
    (fun hrc hf _ => occRead_plus_eval_outcome X r' h hp hcl (𝐬𝐭) carries hrc hf) hsite

end Kit

end SymPlGH.Paper.Section14Record
