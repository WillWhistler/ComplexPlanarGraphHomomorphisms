module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandStripStart
public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingNodeRefsKit
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandCoords
public import SymPlGH.Even.Direct.Route.RouteKeptExpansion

/-!
# The starts of the chains of `D⁺` spliced into the evaluation expression (Section 14.10, Lemma 14.47;
Lemma 14.37)

A reader of a variable of `D⁺` and every letter corresponding to it in the evaluation expression carry the same typed
letter at the kit: both are the typed letter of the start datum of the variable, and the private copy of a variable has
the start datum of the public one (`kit_leafEntry_privVarOf`). At a context of `D⁺` and the evaluation expression, the
chains from a reader of a variable splice into chains with share steps of the second filling from a letter related to
it: its letter in the second filling when the reader lies in a common subterm (`splice_off`), a letter in the relation
of the starts of the holes when it lies in a hole (`splice_inHole`); that letter reads the private copy of the
variable and carries the typed letter of the reader (`kit_stripStarts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.CopyPartition
  SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Paper.Section14RecordKit
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

section Kit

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
local notation "𝐂" => plusCatalogue X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐐" => plusDataKit X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐄" => kitEvalData X (routeBlocks X) (routeBanks X)

variable {RT : RecordDatum 𝐐.L} {H : Type} [Group H] (TL : LiftedLetters RT 𝐐.R.letters H) {d : ℕ} (c₁ : Fin d)
  (hσ : ∀ s c, TL.σ (𝐐.X.letterOf ((𝐂).colourLetter s c)) = 1)

include hσ in
/-- **A reader of a variable of `D⁺` and a letter reading its private copy in the evaluation expression carry the
same typed letter** at the kit, over any private expansion with the letters of `D⁺`. -/
theorem kit_leafEntry_privVarOf (K : RecordKit) (hK : ∀ t ws w m, (K.detached t ws w).src = [m] → m.2 = false)
    (r : Record) (hb : Backward r.program) (more : WordProgram)
    (hmore : Record.evalProgram (𝐂) 𝐄 K r = (𝐂).plusProgram r.program ++ more) (Lt : ℕ → Prop)
    (hwt : r.WellTyped K) (hcov : r.Covered (𝐂) K)
    (hc : (((𝐂).plusFrom r.program ((𝐂).stdLegS r.program (Record.fwdOut (𝐂) K r) (Record.runStarts (𝐂) K r)) K
      (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome)
    (hc' : ((evalFrom (𝐂) 𝐄 K ((𝐂).stdLegS r.program (Record.fwdOut (𝐂) K r) (Record.runStarts (𝐂) K r)) r
      (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome)
    (hE : (CExpr.expandVars 𝐐.X ((𝐂).plusProgram r.program) (Record.plusD (𝐂) K r)).isSome)
    {X' : CompressedExpansion 𝐐.R.signature} (hlo : X'.letterOf = 𝐐.X.letterOf)
    {x u : ℕ × ℕ} {v : ℕ} (hx : (x, v) ∈ varLetters (Record.plusD (𝐂) K r) 0 0)
    (hu : (u, Record.privVarOf (siteFrom 𝐐.X ((𝐂).plusProgram r.program) Lt (islandSitesB (kitForced X 𝐁 𝐕) c₁)
      (Record.plusD (𝐂) K r) (Record.evalWith (𝐂) 𝐄 K (Record.runStarts (𝐂) K r) r).2).1 v) ∈
        varLetters (Record.evalWith (𝐂) 𝐄 K (Record.runStarts (𝐂) K r) r).2 0 0)
    {a a' : Fin RT.letters}
    (ha : LeafEntry TL (inPC TL 𝐐.X ((𝐂).plusProgram r.program)) (outPC TL 𝐐.X ((𝐂).plusProgram r.program)) 𝐐.X
      ((𝐂).plusProgram r.program) 1 (Record.plusD (𝐂) K r) 0 x a)
    (ha' : LeafEntry TL (inPC TL X' (Record.evalProgram (𝐂) 𝐄 K r)) (outPC TL X' (Record.evalProgram (𝐂) 𝐄 K r)) X'
      (Record.evalProgram (𝐂) 𝐄 K r) 1 (Record.evalWith (𝐂) 𝐄 K (Record.runStarts (𝐂) K r) r).2 0 u a') :
    a' = a := by
  obtain ⟨a₀, -, -, -, -⟩ := leafEntry_varLifts TL _ _ 𝐐.X ((𝐂).plusProgram r.program) (Record.plusD (𝐂) K r) 1 0 0 x v
    a hx ha
  have e1 := leafEntry_varStart TL _ _ 𝐐.X ((𝐂).plusProgram r.program) a₀ (Record.plusD (𝐂) K r) (v, 0) x a hx ha
  have e2 := leafEntry_varStart TL _ _ X' (Record.evalProgram (𝐂) 𝐄 K r) a₀
    (Record.evalWith (𝐂) 𝐄 K (Record.runStarts (𝐂) K r) r).2 (Record.privVarOf (siteFrom 𝐐.X
      ((𝐂).plusProgram r.program) Lt (islandSitesB (kitForced X 𝐁 𝐕) c₁) (Record.plusD (𝐂) K r)
      (Record.evalWith (𝐂) 𝐄 K (Record.runStarts (𝐂) K r) r).2).1 v, 0) u a' hu ha'
  rw [outPC_congr (Record.evalProgram (𝐂) 𝐄 K r) TL hlo, hmore,
    kit_varStart_privVarOf_varLetters X TL c₁ hσ K hK r hb more hmore Lt hwt hcov hc hc' hE hx a₀ 0] at e2
  rw [e1, e2]

end Kit

section Starts

variable {Q : PlusData} {RT : RecordDatum Q.L} {H : Type} [Group H]
  {T : LiftedLetters RT Q.R.letters H} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = Q.R.readerCount a}
  {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {couponOutL : H → Fin Q.R.signature.coupons → RT.Perms → TSel Q.R.readerCount → TSel Q.R.readerCount}
  {carries : Fin Q.R.signature.coupons → Bool}
  {X X' : CompressedExpansion Q.R.signature} {ws ws' : WordProgram}
  {letterCup : ∀ a : Letter, OExpr Q.R.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {letterCup' : ∀ a : Letter, OExpr Q.R.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)]}
  {tabF tabF' : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel Q.R.readerCount → TSel Q.R.readerCount}
  {y y' t t' : List (Fin d)} {passes passes' : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop}
  {sm : Fin Q.R.letters → Bool} {tabTurns' : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)}
  {K : SiteCtx Q.R.signature} {σ : TSel Q.R.readerCount}

set_option hygiene false in
local notation "𝐓𝐩" => chainTransport T code act (inPC T X ws) (outPC T X ws) X ws 1 K.fillL y
set_option hygiene false in
local notation "𝐓𝐪" => chainTransportS T code act (inPC T X' ws') (outPC T X' ws') X' ws' 1 K.fillR y'
set_option hygiene false in
local notation "𝐋𝐒" => LetterChainS sm X' ws' letterCup' passes' tabTurns' K.fillR
set_option hygiene false in
local notation "𝐋𝐎" => LetterChainOK ws passes K.fillL

/-- **The chains from a reader of a variable splice from a letter reading its private copy with its typed letter**
(the hypothesis `hstart` of `kit_stripCoord`): a reader in a common subterm from its letter in the second filling,
whose variable there is the private copy (`hoff`), a reader inside a hole from a letter in the relation `StartCorr`
of the starts of the holes, which reads the private copy (`hhole`); every letter of the second filling reading the
private copy of a variable carries the typed letter of every reader of the variable (`hlet`). -/
theorem stripStarts (hlo : X'.letterOf = X.letterOf)
    (hM : CtxMatch T hreaders code act couponOutL carries X X' ws ws' letterCup letterCup' tabF tabF' y y' t t' K
      0 0 0 0 1 σ)
    (hcross : ∀ (o : ℕ) (l : ℕ) (s t : ℕ × Bool) (j : ℕ), (o, CExpr.table l s t) ∈ leavesFrom K.fillL 0 →
      PortsEq ws ws' (CExpr.table l s t : CExpr Q.R.signature) → passes l s t j →
      passes' l s t j ∧ tableCont ws' s (portWordAt ws' s).length j = tableCont ws s (portWordAt ws s).length j)
    (hfree : ∀ (z : ℕ × ℕ) (a : Fin Q.R.letters), K.OffAt 0 z.1 → (z.1, CExpr.select [a]) ∈ freeSelects K.fillL 0 →
      (K.offMap 0 0 z.1, CExpr.select [a]) ∈ freeSelects K.fillR 0)
    (hseg : ∀ (e e' : CExpr Q.R.signature) (vbE vbE' : ℕ) (ρE : H) (oE oE' : ℕ),
      CtxHole T X ws K 0 0 1 0 0 e e' vbE vbE' ρE oE oE' →
      ∀ (bu bv : Bool) (ju jv : ℕ) (u v u' v' : ℕ × ℕ) (s : List (FlowStep × Bool)),
        holeBnd ws e oE bu ju = some u → holeBnd ws e oE bv jv = some v →
        holeBnd ws' e' oE' bu ju = some u' → holeBnd ws' e' oE' bv jv = some v' →
        LetterChainIn (ws := ws) (passes := passes) (fun z => oE ≤ z.1 ∧ z.1 < oE + leafCount e) K.fillL u s v →
        ∃ s', 𝐋𝐒 u' s' v' ∧
          (holeCorr T code act X' ws' ρE e' vbE' y' bv jv)⁻¹ * 𝐓𝐪 s' * holeCorr T code act X' ws' ρE e' vbE' y' bu ju =
            (holeCorr T code act X ws ρE e vbE y bv jv)⁻¹ * 𝐓𝐩 s * holeCorr T code act X ws ρE e vbE y bu ju)
    (StartCorr : ℕ × ℕ → ℕ × ℕ → Prop)
    (hsegS : ∀ (e e' : CExpr Q.R.signature) (vbE vbE' : ℕ) (ρE : H) (oE oE' : ℕ),
      CtxHole T X ws K 0 0 1 0 0 e e' vbE vbE' ρE oE oE' →
      ∀ (u : ℕ × ℕ) (bv : Bool) (jv : ℕ) (v v' : ℕ × ℕ) (s : List (FlowStep × Bool)),
        oE ≤ u.1 → u.1 < oE + leafCount e → holeBnd ws e oE bv jv = some v → holeBnd ws' e' oE' bv jv = some v' →
        LetterChainIn (ws := ws) (passes := passes) (fun z => oE ≤ z.1 ∧ z.1 < oE + leafCount e) K.fillL u s v →
        ∃ u' s', StartCorr u u' ∧ 𝐋𝐒 u' s' v' ∧
          (holeCorr T code act X' ws' ρE e' vbE' y' bv jv)⁻¹ * 𝐓𝐪 s' =
            (holeCorr T code act X ws ρE e vbE y bv jv)⁻¹ * 𝐓𝐩 s)
    (varOf : ℕ → ℕ)
    (hoff : ∀ (x₀ : ℕ × ℕ) (v : ℕ), (x₀, v) ∈ varLetters K.fillL 0 0 → K.OffAt 0 x₀.1 →
      varOf v = K.varMap 0 0 0 x₀.1 v)
    (hhole : ∀ (x₀ : ℕ × ℕ) (v : ℕ), (x₀, v) ∈ varLetters K.fillL 0 0 →
      ∀ (e e' : CExpr Q.R.signature) (vbE vbE' : ℕ) (ρE : H) (oE oE' : ℕ),
      CtxHole T X ws K 0 0 1 0 0 e e' vbE vbE' ρE oE oE' → oE ≤ x₀.1 → x₀.1 < oE + leafCount e →
      ∀ u', StartCorr x₀ u' → (u', varOf v) ∈ varLetters K.fillR 0 0)
    (hlet : ∀ (x₀ u : ℕ × ℕ) (v : ℕ) (a a' : Fin RT.letters), (x₀, v) ∈ varLetters K.fillL 0 0 →
      (u, varOf v) ∈ varLetters K.fillR 0 0 → LeafEntry T (inPC T X ws) (outPC T X ws) X ws 1 K.fillL 0 x₀ a →
      LeafEntry T (inPC T X' ws') (outPC T X' ws') X' ws' 1 K.fillR 0 u a' → a' = a) :
    ∀ (x₀ : ℕ × ℕ) (v : ℕ), (x₀, v) ∈ varLetters K.fillL 0 0 → ∃ St : ℕ × ℕ → Prop,
      (∀ (s : List (FlowStep × Bool)) (z z' : ℕ × ℕ), 𝐋𝐎 x₀ s z → EndCorr T X ws ws' K 1 z z' →
        ∃ u' s', St u' ∧ 𝐋𝐒 u' s' z' ∧ 𝐓𝐪 s' = 𝐓𝐩 s) ∧
      (∀ a, LeafEntry T (inPC T X ws) (outPC T X ws) X ws 1 K.fillL 0 x₀ a → ∀ u', St u' →
        ∃ a', LeafEntry T (inPC T X' ws') (outPC T X' ws') X' ws' 1 K.fillR 0 u' a' ∧
          RT.letterSort a' = RT.letterSort a) ∧
      ∀ u', St u' → (u', varOf v) ∈ varLetters K.fillR 0 0 := by
  intro x₀ v hv
  have hb := varLetters_bounds_gen K.fillL 0 0 x₀ v hv
  have hent : ∀ St : ℕ × ℕ → Prop, (∀ u', St u' → (u', varOf v) ∈ varLetters K.fillR 0 0) →
      ∀ a, LeafEntry T (inPC T X ws) (outPC T X ws) X ws 1 K.fillL 0 x₀ a → ∀ u', St u' →
        ∃ a', LeafEntry T (inPC T X' ws') (outPC T X' ws') X' ws' 1 K.fillR 0 u' a' ∧
          RT.letterSort a' = RT.letterSort a := by
    intro St hSt a ha u' hu'
    obtain ⟨a', ha'⟩ := leafEntry_of_varLettersX T X' ws' K.fillR (hSt u' hu')
    exact ⟨a', ha', by rw [hlet x₀ u' v a a' hv (hSt u' hu') ha ha']⟩
  rcases offAt_or_ctxHole (T := T) (X := X) (ws := ws) K 0 0 1 0 0 x₀.1 hb.1 hb.2.1 with hx |
    ⟨e, e', vbE, vbE', ρE, oE, oE', hH, h1, h2⟩
  · have hvar : ∀ u', u' = (K.offMap 0 0 x₀.1, x₀.2) → (u', varOf v) ∈ varLetters K.fillR 0 0 := by
      rintro u' rfl
      rw [hoff x₀ v hv hx]
      exact varLetters_ctx K 0 0 0 0 x₀ v hx hv
    exact ⟨fun u' => u' = (K.offMap 0 0 x₀.1, x₀.2), splice_off hlo hM hcross hfree hseg hx,
      hent _ hvar, hvar⟩
  · have hvar := hhole x₀ v hv e e' vbE vbE' ρE oE oE' hH h1 h2
    exact ⟨StartCorr x₀, splice_inHole hlo hM hcross hfree hseg StartCorr hsegS hH ⟨h1, h2⟩, hent _ hvar, hvar⟩

end Starts

end SymPlGH.Paper.Section14Record
