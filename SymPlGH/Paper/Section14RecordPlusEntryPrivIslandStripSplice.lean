module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveSpliceMain
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandStripEnd

/-!
# The chains to the cup of a crossing node are chains to a strip (Section 14.10, Lemma 14.47; Lemma 14.37)

Let a hole of the first filling of a matched context hold a crossing node and the hole of the second filling a strip,
at the same block of their targets, the subtree and the enlarged child moving the letter `k` of `Y` alike. Then a
chain of letters of the first filling from a letter of a common subterm to the letter `k` of the cup of the inverse
crossing of the crossing node is a chain with share steps of the second filling from the corresponding letter to the
letter `k` of `Y` of the target of the strip table, with the same move (`stripEnd_chain`): the chain followed back from
the cup to the target of the hole (`crossSeg`) is spliced into the second filling (`letterChain_splice`), and then
followed down into the strip (`stripSeg`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

variable {Q : PlusData} (Cat : PlusCatalogue Q) {RT : RecordDatum Q.L} {H : Type} [Group H]
  {T : LiftedLetters RT Q.R.letters H} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = Q.R.readerCount a}
  {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {couponOutL : H → Fin Q.R.signature.coupons → RT.Perms → TSel Q.R.readerCount → TSel Q.R.readerCount}
  {carries : Fin Q.R.signature.coupons → Bool}
  {X X' : CompressedExpansion Q.R.signature} {ws ws' ws₀ : WordProgram}
  {letterCup : ∀ a : Letter, OExpr Q.R.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {letterCup' : ∀ a : Letter, OExpr Q.R.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)]}
  {tabF tabF' : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel Q.R.readerCount → TSel Q.R.readerCount}
  {y y' t t' : List (Fin d)} {passes passes' : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop}
  {sm : Fin Q.R.letters → Bool} {tabTurns' : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)}
  {K : SiteCtx Q.R.signature} {ρ : H} {σ : TSel Q.R.readerCount}

set_option hygiene false in
local notation "𝐓𝐩" => chainTransport T code act (inPC T X ws) (outPC T X ws) X ws ρ K.fillL y
set_option hygiene false in
local notation "𝐓𝐪" => chainTransportS T code act (inPC T X' ws') (outPC T X' ws') X' ws' ρ K.fillR y'
set_option hygiene false in
local notation "𝐋𝐒" => LetterChainS sm X' ws' letterCup' passes' tabTurns' K.fillR
set_option hygiene false in
local notation "𝐋𝐎" => LetterChainOK ws passes K.fillL

variable (hlo : X'.letterOf = X.letterOf)
  (hM : CtxMatch T hreaders code act couponOutL carries X X' ws ws' letterCup letterCup' tabF tabF' y y' t t' K
    0 0 0 0 ρ σ)
  (hcross : ∀ (o : ℕ) (l : ℕ) (s t : ℕ × Bool) (j : ℕ), (o, CExpr.table l s t) ∈ leavesFrom K.fillL 0 →
    PortsEq ws ws' (CExpr.table l s t : CExpr Q.R.signature) → passes l s t j →
    passes' l s t j ∧ tableCont ws' s (portWordAt ws' s).length j = tableCont ws s (portWordAt ws s).length j)
  (hfree : ∀ (z : ℕ × ℕ) (a : Fin Q.R.letters), K.OffAt 0 z.1 → (z.1, CExpr.select [a]) ∈ freeSelects K.fillL 0 →
    (K.offMap 0 0 z.1, CExpr.select [a]) ∈ freeSelects K.fillR 0)
  (hseg : ∀ (e e' : CExpr Q.R.signature) (vbE vbE' : ℕ) (ρE : H) (oE oE' : ℕ),
    CtxHole T X ws K 0 0 ρ 0 0 e e' vbE vbE' ρE oE oE' →
    ∀ (bu bv : Bool) (ju jv : ℕ) (u v u' v' : ℕ × ℕ) (s : List (FlowStep × Bool)),
      holeBnd ws e oE bu ju = some u → holeBnd ws e oE bv jv = some v →
      holeBnd ws' e' oE' bu ju = some u' → holeBnd ws' e' oE' bv jv = some v' →
      LetterChainIn (ws := ws) (passes := passes) (fun z => oE ≤ z.1 ∧ z.1 < oE + leafCount e) K.fillL u s v →
      ∃ s', 𝐋𝐒 u' s' v' ∧
        (holeCorr T code act X' ws' ρE e' vbE' y' bv jv)⁻¹ * 𝐓𝐪 s' * holeCorr T code act X' ws' ρE e' vbE' y' bu ju =
          (holeCorr T code act X ws ρE e vbE y bv jv)⁻¹ * 𝐓𝐩 s * holeCorr T code act X ws ρE e vbE y bu ju)

include hlo hM hcross hfree hseg in
/-- **A chain to the cup of the inverse crossing of a crossing node in a hole is a chain to the strip in the
corresponding hole** with the same move (Lemma 14.47): when the letter `q` of the target of the first site is
joined to the letter `k` of the identity of `Y` beside the subtree of the crossing node by a chain of move `1`, the
letter `q` of the target of the second site is the letter `k` of the identity of `Y` of the strip, and the subtree and
the enlarged child move the letter `k` of `Y` alike, a chain of letters of the first filling from a letter of a common
subterm to the letter `k` of the cup is a chain with share steps of the second filling from the corresponding letter
to the letter `k` of `Y` of the target of the strip table. -/
theorem stripEnd_chain (hactOne : ∀ t, act t 1 = 1) {e e' : CExpr Q.R.signature} {vbE vbE' : ℕ} {ρE : H}
    {oE oE' : ℕ} (hH : CtxHole T X ws K 0 0 ρ 0 0 e e' vbE vbE' ρE oE oE')
    (cs : Bool) (Y Yd : ℕ × Bool) (cj : CExpr Q.R.signature) {oc ic vbc : ℕ} {ρc : H}
    (hc : PosAtL (outPC T X ws) ρE e (Cat.crossNodeC ws₀ cs Y Yd cj) oc ic vbc ρc)
    (I : IslandPorts Q.R.signature) (Yw : Word) (k₁ : ℕ) (ec : CExpr Q.R.signature) {os is vbs : ℕ} {ρs : H}
    (hs : PosAtL (outPC T X' ws') ρE e' (stripNodeC I Yw k₁ ec) os is vbs ρs) {k q : ℕ} {b : ℕ × ℕ}
    (hb : holeBnd ws e oE false q = some b) {sT : List (FlowStep × Bool)} (hsT : 𝐋𝐎 b sT (oE + oc + 15, k))
    (htT : 𝐓𝐩 sT = 1) (hb' : holeBnd ws' e' oE' false q = some (oE' + os + 1, k))
    (hk : k < (portWordAt ws Y).length)
    (hk₁ : k < (portWordAt ws' (I.wp k₁)).length) (hk₂ : k < (portWordAt ws' (I.wp (k₁ + 2))).length)
    (harm : armMove T code act (inPC T X' ws') (outPC T X' ws') X' ws' (.identity (I.wp k₁))
        (.tensor ec (.identity (I.wp (k₁ + 1)))) ρs y' (vbE' + vbs) k =
      armMove T code act (inPC T X ws) (outPC T X ws) X ws (.identity Y) (.tensor cj (.identity Yd)) ρc y
        (vbE + vbc) k)
    {x₀ : ℕ × ℕ} (hx₀ : K.OffAt 0 x₀.1) {s : List (FlowStep × Bool)} (hch : 𝐋𝐎 x₀ s (oE + oc + 2, k)) :
    ∃ s', 𝐋𝐒 (K.offMap 0 0 x₀.1, x₀.2) s' (oE' + os, (portWordAt ws' I.leg).length + k) ∧ 𝐓𝐪 s' = 𝐓𝐩 s := by
  obtain ⟨iE, iE', hE, hE'⟩ := posAtL_ctxHole hlo hH hM (PosAtL.refl (outP := outPC T X ws) (ρ := ρ) (c := K.fillL))
    (PosAtL.refl (outP := outPC T X' ws') (ρ := ρ) (c := K.fillR))
  have hcG := hE.trans hc
  have hsG := hE'.trans hs
  obtain ⟨hcc, hct'⟩ := crossSeg Cat T code act (inPC T X ws) (outPC T X ws) X ws ws₀ passes cs Y Yd cj hactOne hcG y hk
  have hcat := letterChainOK_append passes K.fillL _ _ _ _ _
    (letterChainOK_append passes K.fillL _ _ _ _ _ hch (letterChainOK_rev passes K.fillL _ _ _ hcc))
    (letterChainOK_rev passes K.fillL _ _ _ hsT)
  obtain ⟨s', hs', hts'⟩ := (letterChain_splice hlo hM hcross hfree hseg _ _ x₀ _ _ le_rfl hcat
    (Or.inr ⟨e, e', vbE, vbE', ρE, oE, oE', q, hH, hb, hb'⟩)).1 hx₀
  obtain ⟨hsc, hst'⟩ := stripSeg T code act (inPC T X' ws') (outPC T X' ws') X' ws' passes' I hsG y' hk₁ hk₂
  refine ⟨s' ++ embedSteps [(.band (iE' + is) k, false)],
    letterChainS_append sm X' ws' letterCup' passes' tabTurns' K.fillR _ _ _ _ _ hs'
      (letterChainS_embed sm X' ws' letterCup' passes' tabTurns' K.fillR _ _ _ hsc), ?_⟩
  rw [chainTransportS_append, chainTransportS_embed, hst', hts', chainTransport_append, chainTransport_append,
    chainTransport_rev, chainTransport_rev, hct', htT, inv_one, one_mul, inv_inv, harm, ← mul_assoc, inv_mul_cancel,
    one_mul]

end SymPlGH.Paper.Section14Record
