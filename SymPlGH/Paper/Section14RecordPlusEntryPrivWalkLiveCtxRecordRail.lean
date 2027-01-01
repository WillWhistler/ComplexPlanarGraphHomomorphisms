module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingMatchRail
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxRecord

/-!
# The context of the sites of the closed record matched along the public flow over the expansion with unread rail
caps (Section 14.10; proof of Lemma 14.23)

At the closed record of the run at the record kit, `D⁺` and the evaluation expression are the two fillings of a
context of the sites matched along the public flow over the private expansion of the probes, with unread caps at the
rail words and the island table of the probes (`ctx_plus_eval_kitRail`): the facts at the roots are those of
`flowMatch_plus_eval_kitRail` (`sameOK_root_outcome_rail` among them), fed to `ctx_plus_eval`. This is the match
`CtxMatch` that the private root kit reads (`privRoot_hO_ctx`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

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
context of the sites matched along the public flow over the expansion with unread rail caps** and the island table of
the probes at the record kit (proof of Lemma 14.23): the holes of the context carry the sites of the record and are the
blocks of special nodes, the context is matched from the roots at the unit lift and the empty input, the private tuple
the public tuple converted on the sites of the comparison, the turn slots read from two oracles fitting the two
expressions, and on the common subterms the site map is the leaf map of the context; when the oracles have the same
turns at the word nodes related by the site map and the two flows agree on every reached site. -/
theorem ctx_plus_eval_kitRail (r' : ℕ) {r : Record} {root : ℕ} (h : RunInv (recordKit X r') r)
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
      ∀ (k o : ℕ) (N : CExpr (𝐐).R.signature), (k, o, N) ∈ wordNodesFrom (𝐞𝐯) 0 0 → Kc.OffAtR 0 o →
        ∃ k', (k', Kc.offMapR 0 0 o, N) ∈ wordNodesFrom (Record.plusD 𝐂 (recordKit X r') r) 0 0 ∧
          Record.privSiteMap 𝐂 𝐄 (recordKit X r') (𝐬𝐭) r (k, o, N) = some (k', Kc.offMapR 0 0 o, N) :=
  ctx_plus_eval 𝐂 𝐄 (recordKit X r') (𝐬𝐭) r rfl (T := T) (hreaders := hreaders) (code := code)
    (act := act) (couponOutL := couponOutL) (carries := carries) (RA := RA) (RA' := RA') (hr := hr) (hr' := hr')
    (A := A) (A' := A') (O := O) (O' := O') (Q := Q) (Q' := Q') (ρ₀ := (1 : H)) (σ₀ := [])
    (specSome_outcome X r' h hp hcl) (evalRoot_outcome X r' h hp hcl) (plusRoot_outcome X r' h hp hcl)
    (below_nodup_outcome X r' h hcl)
    (sameOK_root_outcome_rail X r' h hp hcl T I laws hreaders couponOutL letterCup letterCup')
    (fun e e' l s t hS he => specSite_not_table 𝐂 𝐄 (recordKit X r') r _ 𝐋𝐭 e e' l s t hS he)
    (varsInv_root_outcome X r' h hp hcl dflt y w hy) rfl rfl hfit hfit' hnode
    (fun hrc hf _ => occRead_plus_eval_outcome X r' h hp hcl (𝐬𝐭) carries hrc hf) hsite

end Kit

end SymPlGH.Paper.Section14Record
