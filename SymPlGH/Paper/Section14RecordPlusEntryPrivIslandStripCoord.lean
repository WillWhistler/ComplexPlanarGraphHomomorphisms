module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandStripSplice
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandStripTree

/-!
# A turn coordinate of a strip is reached along a chain following its value (Section 14.10, Lemma 14.47;
Lemma 14.37)

The copy of a strip takes, at its letter `k`, the value of the turn slot `k` of the cup of the inverse crossing of the
crossing node it stands for in `D⁺`. A chain of letters of `D⁺` from a start to that cup following the value
(`PairChainOK`) gives a chain with share steps of the evaluation expression from the corresponding start to the letter
`k` of `Y` of the target of the strip table following the same value (`stripCoord_follows`). The carriers of the turn
coordinate of the letter are the letter and its mate in the strip, joined by a share step moving nothing
(`stripCarriers`).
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
/-- **The letter of a strip is reached along a chain following the value of the cup it stands for** (Lemma
14.47): a chain of letters of the first filling from a letter `x₀` of a common subterm to the letter `k` of the
cup of the inverse crossing of the crossing node in a hole, following `Φ` (`PairChainOK`), gives a chain with share
steps of the second filling from the corresponding letter to the letter `k` of `Y` of the target of the strip table
in the corresponding hole following `Φ`, from a typed letter of the corresponding letter. -/
theorem stripCoord_follows (hactOne : ∀ t, act t 1 = 1) {e e' : CExpr Q.R.signature} {vbE vbE' : ℕ} {ρE : H}
    {oE oE' : ℕ} (hH : CtxHole T X ws K 0 0 1 0 0 e e' vbE vbE' ρE oE oE')
    (cs : Bool) (Y Yd : ℕ × Bool) (cj : CExpr Q.R.signature) {oc ic vbc : ℕ} {ρc : H}
    (hc : PosAtL (outPC T X ws) ρE e (Cat.crossNodeC ws₀ cs Y Yd cj) oc ic vbc ρc)
    (I : IslandPorts Q.R.signature) (Yw : Word) (k₁ : ℕ) (ec : CExpr Q.R.signature) {os is vbs : ℕ} {ρs : H}
    (hs : PosAtL (outPC T X' ws') ρE e' (stripNodeC I Yw k₁ ec) os is vbs ρs) {k q : ℕ} {b : ℕ × ℕ}
    (hb : holeBnd ws e oE false q = some b) {sT : List (FlowStep × Bool)}
    (hsT : LetterChainOK ws passes K.fillL b sT (oE + oc + 15, k)) (htT : 𝐓𝐩 sT = 1)
    (hb' : holeBnd ws' e' oE' false q = some (oE' + os + 1, k)) (hk : k < (portWordAt ws Y).length)
    (hk₁ : k < (portWordAt ws' (I.wp k₁)).length) (hk₂ : k < (portWordAt ws' (I.wp (k₁ + 2))).length)
    (harm : armMove T code act (inPC T X' ws') (outPC T X' ws') X' ws' (.identity (I.wp k₁))
        (.tensor ec (.identity (I.wp (k₁ + 1)))) ρs y' (vbE' + vbs) k =
      armMove T code act (inPC T X ws) (outPC T X ws) X ws (.identity Y) (.tensor cj (.identity Yd)) ρc y
        (vbE + vbc) k)
    {x₀ : ℕ × ℕ} (hx₀ : K.OffAt 0 x₀.1) {Φ : Equiv.Perm (Σ s, Fin (RT.slots s))}
    (hpub : PairChainOK T code act (inPC T X ws) (outPC T X ws) X ws passes 1 K.fillL y x₀ (oE + oc + 2, k) Φ)
    (hent : ∀ a, LeafEntry T (inPC T X ws) (outPC T X ws) X ws 1 K.fillL 0 x₀ a →
      ∃ a', LeafEntry T (inPC T X' ws') (outPC T X' ws') X' ws' 1 K.fillR 0 (K.offMap 0 0 x₀.1, x₀.2) a' ∧
        RT.letterSort a' = RT.letterSort a) :
    ∃ (s' : List (Option FlowStep × Bool)) (a a' : Fin RT.letters),
      𝐋𝐒 (K.offMap 0 0 x₀.1, x₀.2) s' (oE' + os, (portWordAt ws' I.leg).length + k) ∧
      LeafEntry T (inPC T X' ws') (outPC T X' ws') X' ws' 1 K.fillR 0 (K.offMap 0 0 x₀.1, x₀.2) a ∧
      Follows (𝐓𝐪 s') Φ a a' := by
  obtain ⟨s, hs₀, a, a', ha, -, -, hf⟩ := hpub
  obtain ⟨s', hs', ht⟩ := stripEnd_chain Cat hlo hM hcross hfree hseg hactOne hH cs Y Yd cj hc I Yw k₁ ec hs hb hsT
    htT hb' hk hk₁ hk₂ harm hx₀ hs₀
  obtain ⟨a₂, ha₂, hsort⟩ := hent a ha
  exact ⟨s', a₂, a', hs', ha₂, by rw [ht]; exact hf.congr_sort hsort.symm rfl⟩

/-- **The carriers of the turn coordinate of a letter reached by share steps**: when every carrier of the coordinate
is the letter or shares the coordinate with it, every carrier is reached from the letter by a chain moving nothing. -/
theorem stripCarriers {Xq : CompressedExpansion Q.R.signature} {wq : WordProgram} {smq : Fin Q.R.letters → Bool}
    {cupq : ∀ a : Letter, OExpr Q.R.signature [] [Xq.letterOf a, Xq.letterOf (dualLetter a)]}
    {passq : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {tabq : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)}
    {c : CExpr Q.R.signature} {x : ℕ × ℕ} (yq : List (Fin d)) (Carrier : ℕ × ℕ → Prop)
    (hU : ∀ x', Carrier x' → x' = x ∨ ShareJoins smq Xq wq cupq tabq c x x') :
    ∀ x', Carrier x' → ∃ s', LetterChainS smq Xq wq cupq passq tabq c x s' x' ∧
      chainTransportS T code act (inPC T Xq wq) (outPC T Xq wq) Xq wq 1 c yq s' = 1 := by
  intro x' hx'
  rcases hU x' hx' with rfl | hj
  · exact ⟨[], rfl, rfl⟩
  · exact ⟨[(none, true)], ⟨x', hj, rfl⟩, by simp [chainTransportS]⟩

theorem slice_slice {α : Type} (l : List α) (a N v m : ℕ) (h : v + m ≤ N) :
    (((l.drop a).take N).drop v).take m = (l.drop (a + v)).take m := by
  rw [List.drop_take, List.take_take, List.drop_drop, Nat.min_eq_left (by omega)]

include hlo hM hcross hfree hseg in
/-- **Every strip of the island core of a hole is reached along a chain following the value of the cup it stands for**
(Lemma 14.47): let a hole of the first filling hold the tree `tm` and the hole of the second filling the
enlarged tree `body`, read at the same right lift, with their strips matched (`StripPart`) and the tuples of the
filling matched on their island sites; let every letter of the target of `tm` be joined to the letter at its place of
the target of the hole by a chain of move `1` (the crossing of the colour wire after the tree), and let the target of
the hole of the second filling be that of `body`. Then for the strip `n` of `body` and its crossing node at the cup
`2n + 1` of `tm`, every chain of the first filling from a letter of a common subterm to the letter `k` of that cup
following `Φ` gives a chain with share steps of the second filling from the corresponding letter to the letter `k` of
`Y` of the target of the strip table following `Φ`. -/
theorem stripBranch (hactOne : ∀ t, act t 1 = 1) {e e' : CExpr Q.R.signature} {vbE vbE' : ℕ} {ρE : H}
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
    ∃ (os oc : ℕ) (k₁ : ℕ), (stripOffs stripL body 0)[n]? = some os ∧ (cupOffs tm 0)[2 * n + 1]? = some (oc + 2) ∧
      ∀ k < (portWordAt ws' (I.wp k₁)).length, ∀ (x₀ : ℕ × ℕ) (Φ : Equiv.Perm (Σ s, Fin (RT.slots s))),
        K.OffAt 0 x₀.1 →
        PairChainOK T code act (inPC T X ws) (outPC T X ws) X ws passes 1 K.fillL y x₀ (oE + oT + oc + 2, k) Φ →
        (∀ a, LeafEntry T (inPC T X ws) (outPC T X ws) X ws 1 K.fillL 0 x₀ a →
          ∃ a', LeafEntry T (inPC T X' ws') (outPC T X' ws') X' ws' 1 K.fillR 0 (K.offMap 0 0 x₀.1, x₀.2) a' ∧
            RT.letterSort a' = RT.letterSort a) →
        ∃ (s' : List (Option FlowStep × Bool)) (a a' : Fin RT.letters),
          𝐋𝐒 (K.offMap 0 0 x₀.1, x₀.2) s' (oE' + oB + os, (portWordAt ws' I.leg).length + k) ∧
          LeafEntry T (inPC T X' ws') (outPC T X' ws') X' ws' 1 K.fillR 0 (K.offMap 0 0 x₀.1, x₀.2) a ∧
          Follows (𝐓𝐪 s') Φ a a' := by
  obtain ⟨-, hS⟩ := hSP
  obtain ⟨Yw, k₁, ec, os, is, vbs, Y, Yd, cj, oc, ic, vbc, p, h1, h2, hpos, hw0, hw1, hlen, ho, htop⟩ := hS n hn
  refine ⟨os, oc, k₁, h1, h2, fun k hk x₀ Φ hx₀ hpub hent => ?_⟩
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
  have hpub' : PairChainOK T code act (inPC T X ws) (outPC T X ws) X ws passes 1 K.fillL y x₀
      (oE + (oT + oc) + 2, k) Φ := by
    rw [show oE + (oT + oc) + 2 = oE + oT + oc + 2 by omega]; exact hpub
  obtain ⟨s', a, a', hs', ha, hf⟩ := stripCoord_follows Cat hlo hM hcross hfree hseg hactOne hH cs Y Yd cj hc I Yw k₁
    ec hs hb hsT' htT' hb' hkY hk (by omega) harm hx₀ hpub' hent
  exact ⟨s', a, a', by rw [show oE' + oB + os = oE' + (oB + os) by omega]; exact hs', ha, hf⟩

end SymPlGH.Paper.Section14Record
