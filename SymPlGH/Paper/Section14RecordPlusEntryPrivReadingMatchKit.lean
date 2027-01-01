module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingOccRead

/-!
# `D⁺` and the evaluation expression matched along the public flow at the closed record (Section 14.10; proof of
Lemma 14.23)

At the closed record at the end of the run at the record kit, with readers at the starts of the runs, `D⁺` and its
evaluation expression read from their roots at the unit lift and the empty input are matched along the public flow
(`flowMatch_plus_eval_kit`), and every leaf of `D⁺` carried through no site lies off the sites (`leafIn_plus_eval_kit`):
the facts at the roots hold there (`specSome_outcome`, `evalRoot_outcome`, `plusRoot_outcome`, `below_nodup_outcome`,
`sameOK_root_outcome`, `varsInv_root_outcome`), no site has a bare table as its evaluation (`specSite_not_table`) and
no reached composite is a local tensor read at once (`occRead_plus_eval_outcome`), the variables of the evaluation
expression the public tuple converted on the sites of the comparison, the turn slots read from two oracles fitting the
two expressions; the remaining facts are the two oracles with the same turns at the word nodes related by the site map
and the flows on the reached sites.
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
local notation "𝐭𝐅𝐩" => T.liftTabF I laws hreaders (𝐗𝐩) (𝐰𝐬𝐩) couponOutL
set_option hygiene false in
local notation "𝐒𝐒" => Record.SpecSite (plusCatalogue X (routeBlocks X) (routeBanks X))
  ((plusCatalogue X (routeBlocks X) (routeBanks X)).stdLegS r.program
    (Record.fwdOut (plusCatalogue X (routeBlocks X) (routeBanks X)) (recordKit X r') r) (𝐬𝐭))
  (recordKit X r') (kitEvalData X (routeBlocks X) (routeBanks X)) r
set_option hygiene false in
local notation "𝐲𝐩" =>
  fillTuple dflt (siteFrom (plusDataKit X (routeBlocks X) (routeBanks X)).X (𝐰𝐬) (fun l : ℕ => l = plusTrLabel X (routeTyping X))
    (islandSitesB (kitForced X (routeBlocks X) (routeBanks X))
      ((plusDataKit X (routeBlocks X) (routeBanks X)).code
        (1 : (plusTDatum X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).Perms)))
    (Record.plusD (plusCatalogue X (routeBlocks X) (routeBanks X)) (recordKit X r') r) (𝐞𝐯)).1 y w

/-- **At the closed record at the end of the run `D⁺` and the evaluation expression are matched along the public
flow** at the record kit, from the unit lift and the empty input, the private tuple the public tuple converted on the
sites of the comparison, the turn slots read from two oracles fitting the two expressions, when the oracles have the
same turns at the word nodes related by the site map and the two flows agree on every reached site. -/
theorem flowMatch_plus_eval_kit (r' : ℕ) {r : Record} {root : ℕ} (h : RunInv (recordKit X r') r)
    (hp : PlusInv 𝐂 (recordKit X r') r) (hcl : r.IsClosed root) {RT : RecordDatum (𝐐).L} {H : Type} [Group H]
    (T : LiftedLetters RT (𝐐).R.letters H)
    {mat : ∀ k, Matrix (WordIdx T.dim ((𝐐).R.signature.output k)) (WordIdx T.dim ((𝐐).R.signature.input k)) (𝐐).L.K}
    (I : T.CouponImage mat) (laws : RT.Laws) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = (𝐐).R.readerCount a)
    (couponOutL : H → Fin (𝐐).R.signature.coupons → RT.Perms → TSel (𝐐).R.readerCount → TSel (𝐐).R.readerCount)
    (code : RT.Perms ↪ Fin (𝐐).labels) (act : H → RT.Perms → RT.Perms) (carries : Fin (𝐐).R.signature.coupons → Bool)
    (letterCup : ∀ a : Letter, OExpr (𝐐).R.signature [] [(𝐐).X.letterOf a, (𝐐).X.letterOf (dualLetter a)])
    (dflt : Fin (𝐐).labels) (y w : List (Fin (𝐐).labels))
    (hy : y.length = nVars (Record.plusD 𝐂 (recordKit X r') r))
    {RA RA' : RecordDatum (𝐐).L} {hr : ∀ a, RA.readerCount a ≤ (𝐐).labels} {hr' : ∀ a, RA'.readerCount a ≤ (𝐐).labels}
    (A : SelAlg RA) (A' : SelAlg RA') (O : ℕ → A.Sel) (O' : ℕ → A'.Sel)
    (Q : CExpr (𝐐).R.signature → A.Sel → Prop) (Q' : CExpr (𝐐).R.signature → A'.Sel → Prop)
    (hfit : OracleFits (turnCoords (𝐐).X letterCup (𝐰𝐬)) A O Q (Record.plusD 𝐂 (recordKit X r') r) 0)
    (hfit' : OracleFits (turnCoords (𝐗𝐩) letterCup (𝐰𝐬𝐩)) A' O' Q' (𝐞𝐯) 0)
    (hnode : ∀ e' e, e' ∈ wordNodesFrom (𝐞𝐯) 0 0 →
      Record.privSiteMap 𝐂 𝐄 (recordKit X r') (𝐬𝐭) r e' = some e →
      selTurns hr' (A'.den (O' e'.1)) = selTurns hr (A.den (O e.1)))
    (hsite : ∀ {e e' : CExpr (𝐐).R.signature} {Ae Ae' : List CToken} {vb vb' tb tb' ob ob' lo lo' : ℕ} {ρ : H}
        {σ : TSel (𝐐).R.readerCount},
      PairReachT T hreaders code act couponOutL (𝐐).X (𝐗𝐩) (𝐰𝐬) (𝐰𝐬𝐩) letterCup letterCup (𝐭𝐅) y
        (oracleTurns hr A O (Record.plusD 𝐂 (recordKit X r') r) 0) (Record.specNode r) (𝐒𝐒)
        (Record.plusD 𝐂 (recordKit X r') r) (Record.pubTags 𝐂 (recordKit X r') r) (𝐞𝐯)
        (Record.privTags 𝐂 𝐄 (recordKit X r') (𝐬𝐭) r) 1 [] e Ae e' Ae' vb vb' tb tb' ob ob' lo lo' ρ σ →
      𝐒𝐒 e e' →
      SiteAt T hreaders code act couponOutL (𝐐).X (𝐗𝐩) (𝐰𝐬) (𝐰𝐬𝐩) letterCup letterCup (𝐭𝐅) (𝐭𝐅𝐩) e e'
        ((y.drop vb).take (nVars e)) (((𝐲𝐩).drop vb').take (nVars e'))
        (((oracleTurns hr A O (Record.plusD 𝐂 (recordKit X r') r) 0).drop tb).take (nTurns (𝐐).X (𝐰𝐬) letterCup e))
        (((oracleTurns hr' A' O' (𝐞𝐯) 0).drop tb').take (nTurns (𝐗𝐩) (𝐰𝐬𝐩) letterCup e')) ρ σ) :
    FlowMatch T hreaders code act couponOutL carries (𝐐).X (𝐗𝐩) (𝐰𝐬) (𝐰𝐬𝐩) letterCup letterCup (𝐭𝐅) (𝐭𝐅𝐩) y
      (𝐲𝐩) (oracleTurns hr A O (Record.plusD 𝐂 (recordKit X r') r) 0) (oracleTurns hr' A' O' (𝐞𝐯) 0)
      (Record.plusD 𝐂 (recordKit X r') r) (𝐞𝐯) 0 0 0 0 1 [] :=
  flowMatch_plus_eval 𝐂 𝐄 (recordKit X r') (𝐬𝐭) r rfl (T := T) (hreaders := hreaders) (code := code)
    (act := act) (couponOutL := couponOutL) (carries := carries) (RA := RA) (RA' := RA') (hr := hr) (hr' := hr')
    (A := A) (A' := A') (O := O) (O' := O') (Q := Q) (Q' := Q') (ρ₀ := (1 : H)) (σ₀ := [])
    (specSome_outcome X r' h hp hcl) (evalRoot_outcome X r' h hp hcl) (plusRoot_outcome X r' h hp hcl)
    (below_nodup_outcome X r' h hcl) (sameOK_root_outcome X r' h hp hcl T I laws hreaders couponOutL letterCup)
    (fun e e' l s t hS he => specSite_not_table 𝐂 𝐄 (recordKit X r') r _ 𝐋𝐭 e e' l s t hS he)
    (varsInv_root_outcome X r' h hp hcl dflt y w hy) rfl rfl hfit hfit' hnode
    (fun hrc hf _ => occRead_plus_eval_outcome X r' h hp hcl (𝐬𝐭) carries hrc hf) hsite

/-- **At the closed record at the end of the run every leaf of `D⁺` carried through no site lies off the sites** of
`D⁺` and the evaluation expression at the record kit, under the hypotheses of `flowMatch_plus_eval_kit`. -/
theorem leafIn_plus_eval_kit (r' : ℕ) {r : Record} {root : ℕ} (h : RunInv (recordKit X r') r)
    (hp : PlusInv 𝐂 (recordKit X r') r) (hcl : r.IsClosed root) {RT : RecordDatum (𝐐).L} {H : Type} [Group H]
    (T : LiftedLetters RT (𝐐).R.letters H)
    {mat : ∀ k, Matrix (WordIdx T.dim ((𝐐).R.signature.output k)) (WordIdx T.dim ((𝐐).R.signature.input k)) (𝐐).L.K}
    (I : T.CouponImage mat) (laws : RT.Laws) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = (𝐐).R.readerCount a)
    (couponOutL : H → Fin (𝐐).R.signature.coupons → RT.Perms → TSel (𝐐).R.readerCount → TSel (𝐐).R.readerCount)
    (code : RT.Perms ↪ Fin (𝐐).labels) (act : H → RT.Perms → RT.Perms) (carries : Fin (𝐐).R.signature.coupons → Bool)
    (letterCup : ∀ a : Letter, OExpr (𝐐).R.signature [] [(𝐐).X.letterOf a, (𝐐).X.letterOf (dualLetter a)])
    (dflt : Fin (𝐐).labels) (y w : List (Fin (𝐐).labels))
    (hy : y.length = nVars (Record.plusD 𝐂 (recordKit X r') r))
    {RA RA' : RecordDatum (𝐐).L} {hr : ∀ a, RA.readerCount a ≤ (𝐐).labels} {hr' : ∀ a, RA'.readerCount a ≤ (𝐐).labels}
    (A : SelAlg RA) (A' : SelAlg RA') (O : ℕ → A.Sel) (O' : ℕ → A'.Sel)
    (Q : CExpr (𝐐).R.signature → A.Sel → Prop) (Q' : CExpr (𝐐).R.signature → A'.Sel → Prop)
    (hfit : OracleFits (turnCoords (𝐐).X letterCup (𝐰𝐬)) A O Q (Record.plusD 𝐂 (recordKit X r') r) 0)
    (hfit' : OracleFits (turnCoords (𝐗𝐩) letterCup (𝐰𝐬𝐩)) A' O' Q' (𝐞𝐯) 0)
    (hnode : ∀ e' e, e' ∈ wordNodesFrom (𝐞𝐯) 0 0 →
      Record.privSiteMap 𝐂 𝐄 (recordKit X r') (𝐬𝐭) r e' = some e →
      selTurns hr' (A'.den (O' e'.1)) = selTurns hr (A.den (O e.1)))
    (hsite : ∀ {e e' : CExpr (𝐐).R.signature} {Ae Ae' : List CToken} {vb vb' tb tb' ob ob' lo lo' : ℕ} {ρ : H}
        {σ : TSel (𝐐).R.readerCount},
      PairReachT T hreaders code act couponOutL (𝐐).X (𝐗𝐩) (𝐰𝐬) (𝐰𝐬𝐩) letterCup letterCup (𝐭𝐅) y
        (oracleTurns hr A O (Record.plusD 𝐂 (recordKit X r') r) 0) (Record.specNode r) (𝐒𝐒)
        (Record.plusD 𝐂 (recordKit X r') r) (Record.pubTags 𝐂 (recordKit X r') r) (𝐞𝐯)
        (Record.privTags 𝐂 𝐄 (recordKit X r') (𝐬𝐭) r) 1 [] e Ae e' Ae' vb vb' tb tb' ob ob' lo lo' ρ σ →
      𝐒𝐒 e e' →
      SiteAt T hreaders code act couponOutL (𝐐).X (𝐗𝐩) (𝐰𝐬) (𝐰𝐬𝐩) letterCup letterCup (𝐭𝐅) (𝐭𝐅𝐩) e e'
        ((y.drop vb).take (nVars e)) (((𝐲𝐩).drop vb').take (nVars e'))
        (((oracleTurns hr A O (Record.plusD 𝐂 (recordKit X r') r) 0).drop tb).take (nTurns (𝐐).X (𝐰𝐬) letterCup e))
        (((oracleTurns hr' A' O' (𝐞𝐯) 0).drop tb').take (nTurns (𝐗𝐩) (𝐰𝐬𝐩) letterCup e')) ρ σ)
    {o o' p p' : ℕ} (hpath : LeafPath (𝐒𝐒) (Record.plusD 𝐂 (recordKit X r') r) (𝐞𝐯) o o' p p') :
    LeafIn T hreaders code act couponOutL carries (𝐐).X (𝐗𝐩) (𝐰𝐬) (𝐰𝐬𝐩) letterCup letterCup (𝐭𝐅) (𝐭𝐅𝐩) y
      (𝐲𝐩) (oracleTurns hr A O (Record.plusD 𝐂 (recordKit X r') r) 0) (oracleTurns hr' A' O' (𝐞𝐯) 0)
      (Record.plusD 𝐂 (recordKit X r') r) (𝐞𝐯) 0 0 0 0 1 [] o o' p p' :=
  leafIn_plus_eval 𝐂 𝐄 (recordKit X r') (𝐬𝐭) r rfl (T := T) (hreaders := hreaders) (code := code)
    (act := act) (couponOutL := couponOutL) (carries := carries) (RA := RA) (RA' := RA') (hr := hr) (hr' := hr')
    (A := A) (A' := A') (O := O) (O' := O') (Q := Q) (Q' := Q') (ρ₀ := (1 : H)) (σ₀ := [])
    (specSome_outcome X r' h hp hcl) (evalRoot_outcome X r' h hp hcl) (plusRoot_outcome X r' h hp hcl)
    (below_nodup_outcome X r' h hcl) (sameOK_root_outcome X r' h hp hcl T I laws hreaders couponOutL letterCup)
    (fun e e' l s t hS he => specSite_not_table 𝐂 𝐄 (recordKit X r') r _ 𝐋𝐭 e e' l s t hS he)
    (varsInv_root_outcome X r' h hp hcl dflt y w hy) rfl rfl hfit hfit' hnode
    (fun hrc hf _ => occRead_plus_eval_outcome X r' h hp hcl (𝐬𝐭) carries hrc hf) hsite hpath

end Kit

end SymPlGH.Paper.Section14Record
