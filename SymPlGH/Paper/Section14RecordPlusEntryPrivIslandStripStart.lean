module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandStripCoord

/-!
# A strip is reached from the start of a chain to its cup, wherever the start lies (Section 14.10,
Lemma 14.47; Lemma 14.37)

`stripEnd_chain` and `stripBranch` splice a chain of the first filling, from a letter of a common subterm to the cup of
the inverse crossing of a crossing node, into the second filling. The splice only needs the chain from its start to a
corresponding end to become a chain with share steps of the second filling with the same move, from a letter in a
relation `St` to the start. So the strip is reached from every start whose chains splice (`stripEnd_chainG`,
`stripBranchG`): a letter of a common subterm, its letter in the second filling (`stripBranch_off`), or a letter
inside a hole, a letter corresponding to it there (`stripBranch_inHole`, through `letterChain_splice_start`).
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
  {K : SiteCtx Q.R.signature} {σ : TSel Q.R.readerCount}

set_option hygiene false in
local notation "𝐓𝐩" => chainTransport T code act (inPC T X ws) (outPC T X ws) X ws 1 K.fillL y
set_option hygiene false in
local notation "𝐓𝐪" => chainTransportS T code act (inPC T X' ws') (outPC T X' ws') X' ws' 1 K.fillR y'
set_option hygiene false in
local notation "𝐋𝐒" => LetterChainS sm X' ws' letterCup' passes' tabTurns' K.fillR
set_option hygiene false in
local notation "𝐋𝐎" => LetterChainOK ws passes K.fillL

section Generic

variable (hlo : X'.letterOf = X.letterOf)
  (hM : CtxMatch T hreaders code act couponOutL carries X X' ws ws' letterCup letterCup' tabF tabF' y y' t t' K
    0 0 0 0 1 σ)

include hlo hM in
/-- **A chain to the cup of the inverse crossing of a crossing node in a hole is a chain to the strip in the
corresponding hole, from every start whose chains splice** (Lemma 14.47): as `stripEnd_chain`, the start `x₀`
of the chain being any letter whose chains to corresponding ends become chains with share steps of the second filling
with the same move from a letter in the relation `St`. -/
theorem stripEnd_chainG (hactOne : ∀ t, act t 1 = 1) {e e' : CExpr Q.R.signature} {vbE vbE' : ℕ} {ρE : H}
    {oE oE' : ℕ} (hH : CtxHole T X ws K 0 0 1 0 0 e e' vbE vbE' ρE oE oE')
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
    {x₀ : ℕ × ℕ} (St : ℕ × ℕ → Prop)
    (hspl : ∀ (s : List (FlowStep × Bool)) (z z' : ℕ × ℕ), 𝐋𝐎 x₀ s z → EndCorr T X ws ws' K 1 z z' →
      ∃ u' s', St u' ∧ 𝐋𝐒 u' s' z' ∧ 𝐓𝐪 s' = 𝐓𝐩 s)
    {s : List (FlowStep × Bool)} (hch : 𝐋𝐎 x₀ s (oE + oc + 2, k)) :
    ∃ u' s', St u' ∧ 𝐋𝐒 u' s' (oE' + os, (portWordAt ws' I.leg).length + k) ∧ 𝐓𝐪 s' = 𝐓𝐩 s := by
  obtain ⟨iE, iE', hE, hE'⟩ := posAtL_ctxHole hlo hH hM (PosAtL.refl (outP := outPC T X ws) (ρ := 1) (c := K.fillL))
    (PosAtL.refl (outP := outPC T X' ws') (ρ := 1) (c := K.fillR))
  have hcG := hE.trans hc
  have hsG := hE'.trans hs
  obtain ⟨hcc, hct'⟩ := crossSeg Cat T code act (inPC T X ws) (outPC T X ws) X ws ws₀ passes cs Y Yd cj hactOne hcG y hk
  have hcat := letterChainOK_append passes K.fillL _ _ _ _ _
    (letterChainOK_append passes K.fillL _ _ _ _ _ hch (letterChainOK_rev passes K.fillL _ _ _ hcc))
    (letterChainOK_rev passes K.fillL _ _ _ hsT)
  obtain ⟨u', s', hu', hs', hts'⟩ := hspl _ _ _ hcat (Or.inr ⟨e, e', vbE, vbE', ρE, oE, oE', q, hH, hb, hb'⟩)
  obtain ⟨hsc, hst'⟩ := stripSeg T code act (inPC T X' ws') (outPC T X' ws') X' ws' passes' I hsG y' hk₁ hk₂
  refine ⟨u', s' ++ embedSteps [(.band (iE' + is) k, false)], hu',
    letterChainS_append sm X' ws' letterCup' passes' tabTurns' K.fillR _ _ _ _ _ hs'
      (letterChainS_embed sm X' ws' letterCup' passes' tabTurns' K.fillR _ _ _ hsc), ?_⟩
  rw [chainTransportS_append, chainTransportS_embed, hst', hts', chainTransport_append, chainTransport_append,
    chainTransport_rev, chainTransport_rev, hct', htT, inv_one, one_mul, inv_inv, harm, ← mul_assoc, inv_mul_cancel,
    one_mul]

include hlo hM in
/-- **Every strip of the island core of a hole is reached from every start whose chains splice, following the value
of the cup it stands for** (Lemma 14.47): as `stripBranch`, the start `x₀` of the chain of the first filling to
the cup `2n + 1` of `tm` being any letter whose chains to corresponding ends become chains with share steps of the
second filling with the same move from a letter in the relation `St`, and whose typed letters have typed letters of
the same sort at the letters in `St`. -/
theorem stripBranchG (hactOne : ∀ t, act t 1 = 1) {e e' : CExpr Q.R.signature} {vbE vbE' : ℕ} {ρE : H}
    {oE oE' : ℕ} (hH : CtxHole T X ws K 0 0 1 0 0 e e' vbE vbE' ρE oE oE') (fc : Fin Q.R.signature.coupons → Bool)
    (c₁ : Fin d) (I : IslandPorts Q.R.signature) (stripL : ℕ → Bool) (cs : Bool) {tm body : CExpr Q.R.signature}
    {oT iT vbT oB iB vbB : ℕ} {ρT : H} (hTm : PosAtL (outPC T X ws) ρE e tm oT iT vbT ρT)
    (hBd : PosAtL (outPC T X' ws') ρE e' body oB iB vbB ρT)
    (hSP : StripPart Cat T code act X X' ws ws' ws₀ fc c₁ I stripL cs tm body)
    (hR : ∀ (q : ℕ) (x : ℕ × ℕ), ((runTgt ws tm (oE + oT))[q]?).map Prod.fst = some x →
      ∃ (b : ℕ × ℕ) (sT : List (FlowStep × Bool)), holeBnd ws e oE false q = some b ∧
        LetterChainOK ws passes K.fillL b sT x ∧ 𝐓𝐩 sT = 1)
    (hP : ∀ q, holeBnd ws' e' oE' false q = ((runTgt ws' body (oE' + oB))[q]?).map Prod.fst)
    (hval : ValidT fc c₁ tm body ((y.drop (vbE + vbT)).take (nVars tm)) ((y'.drop (vbE' + vbB)).take (nVars body)))
    {n : ℕ} (hn : n < (stripOffs stripL body 0).length) :
    ∃ (os oc : ℕ) (Yw : Word) (k₁ : ℕ), (stripOffs stripL body 0)[n]? = some os ∧
      (cupOffs tm 0)[2 * n + 1]? = some (oc + 2) ∧
      (os, CExpr.table (I.labSl Yw) I.leg (I.wp (k₁ + 2))) ∈ leavesFrom body 0 ∧
      (os + 1, CExpr.identity (I.wp k₁)) ∈ leavesFrom body 0 ∧
      (∃ Y : ℕ × Bool, (oc + 2, CExpr.cup Y) ∈ leavesFrom tm 0 ∧
        (portWordAt ws' (I.wp k₁)).length = (portWordAt ws Y).length) ∧
      ∀ k < (portWordAt ws' (I.wp k₁)).length, ∀ (x₀ : ℕ × ℕ) (Φ : Equiv.Perm (Σ s, Fin (RT.slots s)))
        (St : ℕ × ℕ → Prop),
        (∀ (s : List (FlowStep × Bool)) (z z' : ℕ × ℕ), 𝐋𝐎 x₀ s z → EndCorr T X ws ws' K 1 z z' →
          ∃ u' s', St u' ∧ 𝐋𝐒 u' s' z' ∧ 𝐓𝐪 s' = 𝐓𝐩 s) →
        PairChainOK T code act (inPC T X ws) (outPC T X ws) X ws passes 1 K.fillL y x₀ (oE + oT + oc + 2, k) Φ →
        (∀ a, LeafEntry T (inPC T X ws) (outPC T X ws) X ws 1 K.fillL 0 x₀ a → ∀ u', St u' →
          ∃ a', LeafEntry T (inPC T X' ws') (outPC T X' ws') X' ws' 1 K.fillR 0 u' a' ∧
            RT.letterSort a' = RT.letterSort a) →
        ∃ (u' : ℕ × ℕ) (s' : List (Option FlowStep × Bool)) (a a' : Fin RT.letters), St u' ∧
          𝐋𝐒 u' s' (oE' + oB + os, (portWordAt ws' I.leg).length + k) ∧
          LeafEntry T (inPC T X' ws') (outPC T X' ws') X' ws' 1 K.fillR 0 u' a ∧
          Follows (𝐓𝐪 s') Φ a a' := by
  obtain ⟨-, hS⟩ := hSP
  obtain ⟨Yw, k₁, ec, os, is, vbs, Y, Yd, cj, oc, ic, vbc, p, h1, h2, hpos, hw0, hw1, hlen, ho, htop⟩ := hS n hn
  obtain ⟨ρs₀, hs10, hs20⟩ := hpos ρT
  have hlv := leavesFrom_posAt hs10.posAtL.posAt
  refine ⟨os, oc, Yw, k₁, h1, h2, hlv _ (by simp [stripNodeC, leavesFrom]),
    hlv _ (by simp [stripNodeC, leavesFrom, leafCount]),
    ⟨Y, leavesFrom_posAt hs20.posAtL.posAt _ (by
      simp [PlusCatalogue.crossNodeC, PlusCatalogue.crossRight, PlusCatalogue.crossRight1, PlusCatalogue.crossPinv,
        leavesFrom, leafCount]),
      by simpa using congrArg List.length hw0⟩, fun k hk x₀ Φ St hspl hpub hent => ?_⟩
  obtain ⟨ρs, hs1, hs2⟩ := hpos ρT
  have hkY : k < (portWordAt ws Y).length := by
    have := congrArg List.length hw0
    simp only [List.length_map] at this
    omega
  have hc := hTm.trans hs2.posAtL
  have hs := hBd.trans hs1.posAtL
  have htT := runTgt_tgtAt hs2.tgtAt (oE + oT) k _ (runTgt_crossNodeC Cat cs Y Yd cj (oE + oT + oc) k hkY)
  obtain ⟨b, sT, hb, hsT, htT'⟩ := hR (p + k) _ (by rw [htT]; rfl)
  have hb' : holeBnd ws' e' oE' false (p + k) = some (oE' + (oB + os) + 1, k) := by
    rw [hP, runTgt_tgtAt hs1.tgtAt (oE' + oB) k _ (runTgt_stripNodeC I Yw k₁ ec (oE' + oB + os) k hk)]
    simp only [Option.map_some]
    congr 2
    omega
  have bT := hs2.nVars_le
  have bB := hs1.nVars_le
  rw [nVars_crossNodeC] at bT
  rw [nVars_stripNodeC] at bB
  have harm := armMove_strip_eq T code act X X' ws ws' I hactOne hw0 hw1 ho y y' (vbE + (vbT + vbc))
    (vbE' + (vbB + vbs)) ρs (fun ρ' => by
      have := htop _ _ hval ρ'
      rwa [slice_slice _ _ _ _ _ bB, slice_slice _ _ _ _ _ bT, Nat.add_assoc, Nat.add_assoc] at this) k
  have hsT' : LetterChainOK ws passes K.fillL b sT (oE + (oT + oc) + 15, k) := by
    rw [show oE + (oT + oc) + 15 = oE + oT + oc + 15 by omega]; exact hsT
  obtain ⟨s, hs₀, a, a', ha, -, -, hf⟩ := hpub
  have hs₀' : 𝐋𝐎 x₀ s (oE + (oT + oc) + 2, k) := by
    rw [show oE + (oT + oc) + 2 = oE + oT + oc + 2 by omega]; exact hs₀
  obtain ⟨u', s', hu', hs', ht⟩ := stripEnd_chainG Cat hlo hM hactOne hH cs Y Yd cj hc I Yw k₁ ec hs hb hsT' htT' hb'
    hkY hk (by omega) harm St hspl hs₀'
  obtain ⟨a₂, ha₂, hsort⟩ := hent a ha u' hu'
  exact ⟨u', s', a₂, a', hu', by rw [show oE' + oB + os = oE' + (oB + os) by omega]; exact hs', ha₂,
    by rw [ht]; exact hf.congr_sort hsort.symm rfl⟩

end Generic

section Starts

variable (hlo : X'.letterOf = X.letterOf)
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

include hlo hM hcross hfree hseg in
/-- **The chains from a letter of a common subterm splice** into chains with share steps of the second filling from
its letter there, with the same move (`letterChain_splice`). -/
theorem splice_off {x₀ : ℕ × ℕ} (hx₀ : K.OffAt 0 x₀.1) :
    ∀ (s : List (FlowStep × Bool)) (z z' : ℕ × ℕ), 𝐋𝐎 x₀ s z → EndCorr T X ws ws' K 1 z z' →
      ∃ u' s', u' = (K.offMap 0 0 x₀.1, x₀.2) ∧ 𝐋𝐒 u' s' z' ∧ 𝐓𝐪 s' = 𝐓𝐩 s := by
  intro s z z' h hz
  obtain ⟨s', hs', ht⟩ := (letterChain_splice hlo hM hcross hfree hseg _ s x₀ z z' le_rfl h hz).1 hx₀
  exact ⟨_, s', rfl, hs', ht⟩

include hlo hM hcross hfree hseg in
/-- **The chains from a letter inside a hole splice** into chains with share steps of the second filling from a
corresponding start, with the same move, when the runs inside the holes do (`letterChain_splice_start`). -/
theorem splice_inHole (StartCorr : ℕ × ℕ → ℕ × ℕ → Prop)
    (hsegS : ∀ (e e' : CExpr Q.R.signature) (vbE vbE' : ℕ) (ρE : H) (oE oE' : ℕ),
      CtxHole T X ws K 0 0 1 0 0 e e' vbE vbE' ρE oE oE' →
      ∀ (u : ℕ × ℕ) (bv : Bool) (jv : ℕ) (v v' : ℕ × ℕ) (s : List (FlowStep × Bool)),
        oE ≤ u.1 → u.1 < oE + leafCount e → holeBnd ws e oE bv jv = some v → holeBnd ws' e' oE' bv jv = some v' →
        LetterChainIn (ws := ws) (passes := passes) (fun z => oE ≤ z.1 ∧ z.1 < oE + leafCount e) K.fillL u s v →
        ∃ u' s', StartCorr u u' ∧ 𝐋𝐒 u' s' v' ∧
          (holeCorr T code act X' ws' ρE e' vbE' y' bv jv)⁻¹ * 𝐓𝐪 s' =
            (holeCorr T code act X ws ρE e vbE y bv jv)⁻¹ * 𝐓𝐩 s)
    {e e' : CExpr Q.R.signature} {vbE vbE' : ℕ} {ρE : H} {oE oE' : ℕ}
    (hH : CtxHole T X ws K 0 0 1 0 0 e e' vbE vbE' ρE oE oE') {x₀ : ℕ × ℕ} (hx₀ : oE ≤ x₀.1 ∧ x₀.1 < oE + leafCount e) :
    ∀ (s : List (FlowStep × Bool)) (z z' : ℕ × ℕ), 𝐋𝐎 x₀ s z → EndCorr T X ws ws' K 1 z z' →
      ∃ u' s', StartCorr x₀ u' ∧ 𝐋𝐒 u' s' z' ∧ 𝐓𝐪 s' = 𝐓𝐩 s :=
  fun s z z' h hz => letterChain_splice_start hlo hM hcross hfree hseg StartCorr hsegS hH x₀ hx₀ s z z' h hz

end Starts

end SymPlGH.Paper.Section14Record
