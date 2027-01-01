module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingMatchKit
public import SymPlGH.Paper.Section14RecordPlusCapsOldWords
public import SymPlGH.Paper.Section14RecordPlusEntryPrivEvalShapeKit
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkIslandsForced
public import SymPlGH.Paper.Section14RecordPlusDatumWords

/-!
# `D⁺` and the evaluation expression matched along the public flow over the expansion with unread rail caps (Section
14.10; proof of Lemma 14.23)

The private expansion of the probes reads the caps of the rail words unread (`datumExpansionAt` at the rails of the
route) and has the island table of the probes (`plusIslandTableI`). The comparison of `D⁺` with the evaluation
expression at the closed record of the run at the record kit holds over it as over the expansion with read caps and
the island table of the evaluation: the facts at the roots read only the tables of `D⁺`, which are transports, where
the two island tables agree, and the caps of `D⁺`, which close words of old letters (`capsOld_plusWith`) and so no
rail word (`sameOK_root_outcome_rail`). So `D⁺` and the evaluation expression are matched along the public flow
(`flowMatch_plus_eval_kitRail`) and every leaf carried through no site lies off the sites (`leafIn_plus_eval_kitRail`)
over this expansion.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

section Cases

variable {n : ℕ} {S : CouponSignature n}

/-- **A word node of an expression is a table with a label in `L`, an identity, a cup or a cap**, when the tables
of the expression have labels in `L`. -/
theorem wordNodes_tablesIn_cases {L : ℕ → Prop} :
    ∀ (c : CExpr S), c.TablesIn L → ∀ (off o : ℕ), ∀ e ∈ wordNodesFrom c off o,
      (∃ l s t, e.2.2 = .table l s t ∧ L l) ∨ (∃ q, e.2.2 = .identity q) ∨ (∃ q, e.2.2 = .cup q) ∨
        (∃ q, e.2.2 = .cap q)
  | .comp f g, h, off, o, e, he => by
      rcases List.mem_append.mp he with he | he
      · exact wordNodes_tablesIn_cases f h.1 _ _ e he
      · exact wordNodes_tablesIn_cases g h.2 _ _ e he
  | .tensor f g, h, off, o, e, he => by
      rcases List.mem_append.mp he with he | he
      · exact wordNodes_tablesIn_cases f h.1 _ _ e he
      · exact wordNodes_tablesIn_cases g h.2 _ _ e he
  | .table l s t, h, off, o, e, he => by
      simp only [wordNodesFrom, List.mem_singleton] at he; subst he; exact Or.inl ⟨l, s, t, rfl, h⟩
  | .identity q, _, off, o, e, he => by
      simp only [wordNodesFrom, List.mem_singleton] at he; subst he; exact Or.inr (Or.inl ⟨q, rfl⟩)
  | .cup q, _, off, o, e, he => by
      simp only [wordNodesFrom, List.mem_singleton] at he; subst he; exact Or.inr (Or.inr (Or.inl ⟨q, rfl⟩))
  | .cap q, _, off, o, e, he => by
      simp only [wordNodesFrom, List.mem_singleton] at he; subst he; exact Or.inr (Or.inr (Or.inr ⟨q, rfl⟩))
  | .occ _, _, _, _, e, he => by simp [wordNodesFrom] at he
  | .read _, _, _, _, e, he => by simp [wordNodesFrom] at he
  | .select _, _, _, _, e, he => by simp [wordNodesFrom] at he

end Cases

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

/-- **At the closed record at the end of the run the word nodes of `D⁺` agree off the sites with the evaluation
expression over the expansion with unread rail caps** and the island table of the probes at the record kit (the
hypothesis `hroot` of `flowMatch_plus_eval` and `ctx_plus_eval`): every table of `D⁺` is a transport, where the two
island tables agree, and every cap of `D⁺` closes a word of old letters, which is no rail word, so its cap is read in
both expansions. -/
theorem sameOK_root_outcome_rail (r' : ℕ) {r : Record} {root : ℕ} (h : RunInv (recordKit X r') r)
    (hp : PlusInv 𝐂 (recordKit X r') r) (hcl : r.IsClosed root) {RT : RecordDatum (𝐐).L} {H : Type} [Group H]
    (T : LiftedLetters RT (𝐐).R.letters H)
    {mat : ∀ k, Matrix (WordIdx T.dim ((𝐐).R.signature.output k)) (WordIdx T.dim ((𝐐).R.signature.input k)) (𝐐).L.K}
    (I : T.CouponImage mat) (laws : RT.Laws) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = (𝐐).R.readerCount a)
    (couponOutL : H → Fin (𝐐).R.signature.coupons → RT.Perms → TSel (𝐐).R.readerCount → TSel (𝐐).R.readerCount)
    {d : ℕ} (letterCup : ∀ a : Letter, OExpr (𝐐).R.signature [] [(𝐐).X.letterOf a, (𝐐).X.letterOf (dualLetter a)])
    (letterCup' : ∀ a : Letter, OExpr (𝐐).R.signature [] [(𝐗𝐫).letterOf a, (𝐗𝐫).letterOf (dualLetter a)]) :
    ∀ e ∈ wordNodesFrom (Record.plusD 𝐂 (recordKit X r') r) 0 0,
      SameOK (𝐐).X (𝐗𝐫) (𝐰𝐬) (𝐰𝐬𝐩) letterCup letterCup'
        (T.liftTabF I laws hreaders (𝐐).X (𝐰𝐬) couponOutL (d := d)) (𝐭𝐅𝐫) e.2.2 := by
  intro e he
  have h0 := sameOK_root_outcome X r' h hp hcl T I laws hreaders couponOutL (d := d) letterCup e he
  obtain ⟨hwt, hcov, -⟩ := outcome_facts 𝐂 (recordKit X r') h hp hcl
  obtain ⟨more, hmore⟩ := evalProgram_eq_append 𝐂 𝐄 (recordKit X r') r
  have hws : (𝐰𝐬𝐩) = (𝐰𝐬) ++ more := hmore
  have hpb := portsBelow_of_mem_wordNodes _ _ 0 0
    (Record.plusWith_portsBelow 𝐂 _ (recordKit X r') r hwt hcov) e he
  have hcap := capsOld_plusWith 𝐂 (recordKit X r') r hwt hcov (plusCatalogue_oldWords X 𝐁 𝐕 r.program)
    (kitWiresOld X 𝐁 𝐕) (Record.fwdOut 𝐂 (recordKit X r') r) (Record.runStarts 𝐂 (recordKit X r') r) 0 0 e he
  rcases wordNodes_tablesIn_cases _ (tablesIn_plusD_outcome X r' h hp hcl) 0 0 e he with
    ⟨l, s, t, hJ, hl⟩ | ⟨q, hJ⟩ | ⟨q, hJ⟩ | ⟨q, hJ⟩
  · rw [hJ] at h0 ⊢
    subst hl
    refine ⟨?_, h0.2.1, h0.2.2.1, ?_⟩
    · rw [← h0.1]
      funext ρ τ tu
      simp only [LiftedLetters.liftTabF, datumExpansionAt, plusEvalTableT_tr]
      rfl
    · refine Eq.trans ?_ h0.2.2.2
      simp only [nTurns, wordCoords, turnCoords, datumExpansionAt, plusEvalTableT_tr]
      split <;> rfl
  · rw [hJ] at h0 ⊢
    exact ⟨h0.1, by simp only [nTurns, wordCoords, turnCoords]⟩
  · rw [hJ] at h0 ⊢
    refine ⟨h0.1, Eq.trans ?_ h0.2⟩
    simp only [nTurns, wordCoords, turnCoords, List.length_map]
    rfl
  · have hok := hcap q hJ
    rw [hJ] at h0 hpb ⊢
    have hr : railWord (routeRail X) (portWordAt (𝐰𝐬𝐩) q) = false := by
      rw [hws, portWordAt_append (𝐰𝐬) more hpb]
      exact railWord_eq_false_of_forall fun a ha => routeRail_oldName X 𝐁 𝐕 a (hok.2 a ha)
    refine ⟨h0.1, Eq.trans ?_ h0.2⟩
    simp only [nTurns, wordCoords, turnCoords, datumExpansionAt, wordCapAt, hr, Bool.false_eq_true, ite_false]
    split
    · rename_i e₂ h₂
      cases h₂
      rw [wordCapAt_of_not_railWord (railWord_noRail _)]
      rfl
    · rename_i h₂
      cases h₂

/-- **At the closed record at the end of the run `D⁺` and the evaluation expression are matched along the public
flow** at the record kit over the expansion with unread rail caps and the island table of the probes, from the
unit lift and the empty input, the private tuple the public tuple converted on the sites of the comparison, the turn
slots read from two oracles fitting the two expressions, when the oracles have the same turns at the word nodes related
by the site map and the two flows agree on every reached site. -/
theorem flowMatch_plus_eval_kitRail (r' : ℕ) {r : Record} {root : ℕ} (h : RunInv (recordKit X r') r)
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
      SiteAt T hreaders code act couponOutL (𝐐).X (𝐗𝐫) (𝐰𝐬) (𝐰𝐬𝐩) letterCup letterCup' (𝐭𝐅) (𝐭𝐅𝐫) e e'
        ((y.drop vb).take (nVars e)) (((𝐲𝐩).drop vb').take (nVars e'))
        (((oracleTurns hr A O (Record.plusD 𝐂 (recordKit X r') r) 0).drop tb).take (nTurns (𝐐).X (𝐰𝐬) letterCup e))
        (((oracleTurns hr' A' O' (𝐞𝐯) 0).drop tb').take (nTurns (𝐗𝐫) (𝐰𝐬𝐩) letterCup' e')) ρ σ) :
    FlowMatch T hreaders code act couponOutL carries (𝐐).X (𝐗𝐫) (𝐰𝐬) (𝐰𝐬𝐩) letterCup letterCup' (𝐭𝐅) (𝐭𝐅𝐫) y
      (𝐲𝐩) (oracleTurns hr A O (Record.plusD 𝐂 (recordKit X r') r) 0) (oracleTurns hr' A' O' (𝐞𝐯) 0)
      (Record.plusD 𝐂 (recordKit X r') r) (𝐞𝐯) 0 0 0 0 1 [] :=
  flowMatch_plus_eval 𝐂 𝐄 (recordKit X r') (𝐬𝐭) r rfl (T := T) (hreaders := hreaders) (code := code)
    (act := act) (couponOutL := couponOutL) (carries := carries) (RA := RA) (RA' := RA') (hr := hr) (hr' := hr')
    (A := A) (A' := A') (O := O) (O' := O') (Q := Q) (Q' := Q') (ρ₀ := (1 : H)) (σ₀ := [])
    (specSome_outcome X r' h hp hcl) (evalRoot_outcome X r' h hp hcl) (plusRoot_outcome X r' h hp hcl)
    (below_nodup_outcome X r' h hcl)
    (sameOK_root_outcome_rail X r' h hp hcl T I laws hreaders couponOutL letterCup letterCup')
    (fun e e' l s t hS he => specSite_not_table 𝐂 𝐄 (recordKit X r') r _ 𝐋𝐭 e e' l s t hS he)
    (varsInv_root_outcome X r' h hp hcl dflt y w hy) rfl rfl hfit hfit' hnode
    (fun hrc hf _ => occRead_plus_eval_outcome X r' h hp hcl (𝐬𝐭) carries hrc hf) hsite

/-- **At the closed record at the end of the run every leaf of `D⁺` carried through no site lies off the sites** of
`D⁺` and the evaluation expression at the record kit, under the hypotheses of `flowMatch_plus_eval_kit`. -/
theorem leafIn_plus_eval_kitRail (r' : ℕ) {r : Record} {root : ℕ} (h : RunInv (recordKit X r') r)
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
      SiteAt T hreaders code act couponOutL (𝐐).X (𝐗𝐫) (𝐰𝐬) (𝐰𝐬𝐩) letterCup letterCup' (𝐭𝐅) (𝐭𝐅𝐫) e e'
        ((y.drop vb).take (nVars e)) (((𝐲𝐩).drop vb').take (nVars e'))
        (((oracleTurns hr A O (Record.plusD 𝐂 (recordKit X r') r) 0).drop tb).take (nTurns (𝐐).X (𝐰𝐬) letterCup e))
        (((oracleTurns hr' A' O' (𝐞𝐯) 0).drop tb').take (nTurns (𝐗𝐫) (𝐰𝐬𝐩) letterCup' e')) ρ σ)
    {o o' p p' : ℕ} (hpath : LeafPath (𝐒𝐒) (Record.plusD 𝐂 (recordKit X r') r) (𝐞𝐯) o o' p p') :
    LeafIn T hreaders code act couponOutL carries (𝐐).X (𝐗𝐫) (𝐰𝐬) (𝐰𝐬𝐩) letterCup letterCup' (𝐭𝐅) (𝐭𝐅𝐫) y
      (𝐲𝐩) (oracleTurns hr A O (Record.plusD 𝐂 (recordKit X r') r) 0) (oracleTurns hr' A' O' (𝐞𝐯) 0)
      (Record.plusD 𝐂 (recordKit X r') r) (𝐞𝐯) 0 0 0 0 1 [] o o' p p' :=
  leafIn_plus_eval 𝐂 𝐄 (recordKit X r') (𝐬𝐭) r rfl (T := T) (hreaders := hreaders) (code := code)
    (act := act) (couponOutL := couponOutL) (carries := carries) (RA := RA) (RA' := RA') (hr := hr) (hr' := hr')
    (A := A) (A' := A') (O := O) (O' := O') (Q := Q) (Q' := Q') (ρ₀ := (1 : H)) (σ₀ := [])
    (specSome_outcome X r' h hp hcl) (evalRoot_outcome X r' h hp hcl) (plusRoot_outcome X r' h hp hcl)
    (below_nodup_outcome X r' h hcl)
    (sameOK_root_outcome_rail X r' h hp hcl T I laws hreaders couponOutL letterCup letterCup')
    (fun e e' l s t hS he => specSite_not_table 𝐂 𝐄 (recordKit X r') r _ 𝐋𝐭 e e' l s t hS he)
    (varsInv_root_outcome X r' h hp hcl dflt y w hy) rfl rfl hfit hfit' hnode
    (fun hrc hf _ => occRead_plus_eval_outcome X r' h hp hcl (𝐬𝐭) carries hrc hf) hsite hpath

end Kit

end SymPlGH.Paper.Section14Record
