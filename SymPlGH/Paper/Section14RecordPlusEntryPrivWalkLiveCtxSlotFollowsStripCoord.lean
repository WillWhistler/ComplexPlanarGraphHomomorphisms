module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxStripPremCoord
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxSlotFollowsStripKit
public import SymPlGH.Paper.Section14RecordPlusEntryTupleKinds
public import SymPlGH.Paper.Section14RecordPlusEntryValuesTyping

/-!
# A strip slot at the kit, with the ends of its chain (Section 14.10, Lemma 14.47;
Lemma 14.37)

At the kit, a turn coordinate carried by a far letter `j` of a strip in a hole is reached from a letter of the private
copy of the variable of the public chain to the cup the strip stands for, along a chain following its value; the end of
that chain has the sort of a typed letter of the far letter `j` (`kit_stripCoordF_ends`, the data of `kit_stripCoordF`
before its packaging, with `kit_stripBranch_endSort`).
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
local notation "𝕋" => routeTable X (routeTyping X)
set_option hygiene false in
local notation "𝐁" => routeBlocks X
set_option hygiene false in
local notation "𝐕" => routeBanks X
set_option hygiene false in
local notation "𝐱" => kitExtra X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐂" => plusCatalogue X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐐" => plusDataKit X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐄" => kitEvalData X (routeBlocks X) (routeBanks X)

variable {RT : RecordDatum 𝐐.L} {H : Type} [Group H] (TL : LiftedLetters RT 𝐐.R.letters H) {d : ℕ}
  (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms) (X' : CompressedExpansion 𝐐.R.signature)
  (hlo : X'.letterOf = 𝐐.X.letterOf) (c₁ : Fin d) (hc₁ : Expr.decodePerm code c₁ = some 1)
  (hact1 : ∀ g, act 1 g = g) (hactOne : ∀ t, act t 1 = 1) (hactMul : ∀ t g h, act t (g * h) = act t g * act t h)
  (hactComp : ∀ s t g, act (s * t) g = act s (act t g))
  (hσ : ∀ s c, TL.σ (𝐐.X.letterOf ((𝐂).colourLetter s c)) = 1)

set_option hygiene false in
local notation "𝐰𝐬" => (𝐂).plusProgram r.program
set_option hygiene false in
local notation "𝐰𝐬'" => Record.evalProgram (𝐂) 𝐄 K r
set_option hygiene false in
local notation "𝐬𝐭" => Record.runStarts (𝐂) K r
set_option hygiene false in
local notation "𝐬𝐋" => fun l => l != (𝐂).transLabel && slL l

include hlo hc₁ hact1 hactOne hactMul hactComp hσ in
set_option maxHeartbeats 8000000 in
/-- **A turn coordinate carried by a far letter of a strip is reached from a letter of the private copy of the variable
of the chain to its cup, along a chain following its value, to a typed letter of the sort of the far letter** at the kit
(Lemma 14.47): the data of `kit_stripCoordF` before its packaging, the second filling
typed by letters and its tables in the hole untwisted. -/
theorem kit_stripCoordF_ends [RT.PrincipalReaders] {A : H → Matrix RT.Reg RT.Reg 𝐐.L.K}
    {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = 𝐐.R.readerCount a} {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))}
    (hτ : SlotTwist TL A act 𝐐.R.readerCount hreaders τ)
    (K : RecordKit) (hK : ∀ t ws w m, (K.detached t ws w).src = [m] → m.2 = false)
    (r : Record) (hb : Backward r.program) (more : WordProgram) (hmore : 𝐰𝐬' = 𝐰𝐬 ++ more)
    (hcovR : r.Covered (𝐂) K)
    (hsP : ((evalFrom (𝐂) 𝐄 K ((𝐂).stdLegS r.program (Record.fwdOut (𝐂) K r) 𝐬𝐭) r (r.exprLegs K) 0 []
      r.exprs).getD r.rootNode none).isSome)
    (hsQ : (((𝐂).plusFrom r.program ((𝐂).stdLegS r.program (Record.fwdOut (𝐂) K r) 𝐬𝐭) K
      (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome)
    {couponOutL : H → Fin 𝐐.R.signature.coupons → RT.Perms → TSel 𝐐.R.readerCount → TSel 𝐐.R.readerCount}
    {carries : Fin 𝐐.R.signature.coupons → Bool}
    {letterCup : ∀ a : Letter, OExpr 𝐐.R.signature [] [𝐐.X.letterOf a, 𝐐.X.letterOf (dualLetter a)]}
    {letterCup' : ∀ a : Letter, OExpr 𝐐.R.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)]}
    {tabF tabF' : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel 𝐐.R.readerCount → TSel 𝐐.R.readerCount}
    {y y' tt tt' : List (Fin d)} {passes' : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop}
    {sm : Fin 𝐐.R.letters → Bool} {tabTurns' : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)}
    {Kc : SiteCtx 𝐐.R.signature} {σ : TSel 𝐐.R.readerCount}
    (hKL : Kc.fillL = Record.plusD (𝐂) K r) (hC : Record.StripSiteCtx (𝐂) 𝐄 K 𝐬𝐭 r Kc)
    (hM : CtxMatch TL hreaders code act couponOutL carries 𝐐.X X' 𝐰𝐬 𝐰𝐬' letterCup letterCup' tabF tabF' y y' tt tt' Kc
      0 0 0 0 1 σ)
    {e e' : CExpr 𝐐.R.signature} {vbE vbE' : ℕ} {ρE : H} {oE oE' : ℕ}
    (hH : CtxHole TL 𝐐.X 𝐰𝐬 Kc 0 0 1 0 0 e e' vbE vbE' ρE oE oE')
    (hslice : (∃ a b, e = .comp a b) → (∃ a b, e' = .tensor a b) →
      vbE + nVars e ≤ y.length ∧ vbE' + nVars e' ≤ y'.length ∧
      SrcMatch (islandSitesB (kitForced X 𝐁 𝐕) c₁ e e').1 ((y.drop vbE).take (nVars e))
        ((y'.drop vbE').take (nVars e')) ∧
      ForcedOK (islandSitesB (kitForced X 𝐁 𝐕) c₁ e e').2 ((y.drop vbE).take (nVars e)))
    (slL : ℕ → Bool) (hSl : ∀ s, (𝐬𝐋) (𝐄.labSl s) = true) (hDp : ∀ s, (𝐬𝐋) (𝐄.labDp s) = false)
    (hDl : ∀ s, (𝐬𝐋) (𝐄.labDl s) = false) (hCl : ∀ s b, (𝐬𝐋) (𝐄.labCl s b) = false)
    (hCu : ∀ s, (𝐬𝐋) (𝐄.labCu s) = false)
    {kw os l : ℕ} {s₁ t₁ : ℕ × Bool} (hkw : (kw, os, CExpr.table l s₁ t₁) ∈ wordNodesFrom e' 0 0)
    (hl : (𝐬𝐋) l = true) {n : ℕ} (hn : (stripOffs (𝐬𝐋) e' 0)[n]? = some os)
    {j : ℕ} (hj : j < ((portWordAt 𝐰𝐬' t₁).length - (portWordAt 𝐰𝐬' s₁).length) / 2)
    (wl : ℕ → Word) (hflat : (𝐂).flat r.program = flatD wl r.program)
    (ha : ∀ i, (𝐂).flatAddr r.program i = flatAddrD wl r.program i) (htr : (𝐂).TransColour)
    (htypD : LetTyped 𝐐.X (Record.tws (𝐂) K r) (Record.plusD (𝐂) K r))
    (hpass : ∀ {Xn : ℕ}, Xn < (𝐂).n0 r.program → ∀ {B B' : OccBlock},
      OccAt (Record.tws (𝐂) K r) (Record.plusTagged (𝐂) K r).2 Xn B →
      OccAt (Record.tws (𝐂) K r) (Record.plusTagged (𝐂) K r).2 Xn B' → ∀ {o : ℕ},
      CrossStep (Record.tws (𝐂) K r) (Record.plusTagged (𝐂) K r).2 Xn o B B' →
      ∃ l s t, (o, CExpr.table l s t) ∈ leavesFrom (Record.plusTagged (𝐂) K r).2 0 ∧
        ∀ p < Record.flen (𝐂) K r Xn, ∃ j, j < (portWordAt (Record.tws (𝐂) K r) t).length ∧
          plusPasses 𝐰𝐬 l s t j ∧
          blockLetter (Record.tws (𝐂) K r) Xn B' p = (o, (portWordAt (Record.tws (𝐂) K r) s).length + j) ∧
          blockLetter (Record.tws (𝐂) K r) Xn B p =
            (o, tableCont (Record.tws (𝐂) K r) s (portWordAt (Record.tws (𝐂) K r) s).length j))
    (hσd : ∀ x, TL.σ (𝐐.X.letterOf (dualLetter x)) * TL.σ (𝐐.X.letterOf x) = 1)
    (hdualL : ∀ (l : H) (x : Letter),
      TL.lo (TL.σ (𝐐.X.letterOf x) * l) (𝐐.X.letterOf (dualLetter x)) = RT.dual (TL.lo l (𝐐.X.letterOf x)))
    (hds : ∀ b, RT.letterSort (RT.dual b) = RT.letterSort b)
    (hspec : ∀ Xn C, Xn < (𝐂).n0 r.program → 0 < Record.flen (𝐂) K r Xn → Record.chainOfF (𝐂) K r Xn = some C →
      Record.ChainSpec (𝐂) K r Xn C)
    (startVal : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H)
    (hbend : ∀ (hh o : ℕ) (q : ℕ × Bool), (hh, o, CExpr.cup q) ∈ wordNodesFrom (Record.plusD (𝐂) K r) 0 0 →
      isLitNode ((𝐂).plusProgram r.program) q.1 = false → portWordAt 𝐰𝐬 q ≠ [] →
      q.1 < (𝐂).n0 r.program ∧ ∃ C, Record.chainOfF (𝐂) K r q.1 = some C ∧
        NamesAt (𝐂) wl K r TL hτ code (plusPasses 𝐰𝐬) y startVal q.1)
    {sv : ℕ → ℕ} {V : ℕ → Equiv.Perm (Σ s, Fin (RT.slots s))}
    {m : ℕ} (hm : ((oE' + os, (portWordAt 𝐰𝐬' s₁).length + j), m) ∈ turnLetters X' 𝐰𝐬' letterCup' tabTurns' Kc.fillR 0 0)
    (varOf : ℕ → ℕ)
    (hsv : ∀ off, (off, oE' + os, CExpr.table l s₁ t₁) ∈ wordNodesFrom (Record.evalWith (𝐂) 𝐄 K 𝐬𝐭 r).2 0 0 →
      sv m = (Record.privStripLab (𝐂) 𝐄 wl K 𝐬𝐭 slL varOf r off j).1 ∧
      V m = listHom hτ.act hτ.mul (Record.privStripVal (𝐂) 𝐄 wl K 𝐬𝐭 slL TL hτ code r y startVal off j))
    (hstart : ∀ (x₀ : ℕ × ℕ) (v : ℕ), (x₀, v) ∈ varLetters Kc.fillL 0 0 → ∃ St : ℕ × ℕ → Prop,
      (∀ (s : List (FlowStep × Bool)) (z z' : ℕ × ℕ), LetterChainOK 𝐰𝐬 (plusPasses 𝐰𝐬) Kc.fillL x₀ s z →
        EndCorr TL 𝐐.X 𝐰𝐬 𝐰𝐬' Kc 1 z z' →
        ∃ u' s', St u' ∧ LetterChainS sm X' 𝐰𝐬' letterCup' passes' tabTurns' Kc.fillR u' s' z' ∧
          chainTransportS TL code act (inPC TL X' 𝐰𝐬') (outPC TL X' 𝐰𝐬') X' 𝐰𝐬' 1 Kc.fillR y' s' =
            chainTransport TL code act (inPC TL 𝐐.X 𝐰𝐬) (outPC TL 𝐐.X 𝐰𝐬) 𝐐.X 𝐰𝐬 1 Kc.fillL y s) ∧
      (∀ a, LeafEntry TL (inPC TL 𝐐.X 𝐰𝐬) (outPC TL 𝐐.X 𝐰𝐬) 𝐐.X 𝐰𝐬 1 Kc.fillL 0 x₀ a → ∀ u', St u' →
        ∃ a', LeafEntry TL (inPC TL X' 𝐰𝐬') (outPC TL X' 𝐰𝐬') X' 𝐰𝐬' 1 Kc.fillR 0 u' a' ∧
          RT.letterSort a' = RT.letterSort a) ∧
      ∀ u', St u' → (u', varOf v) ∈ varLetters Kc.fillR 0 0)
    (hpos : ∀ a, 0 < 𝐐.R.readerCount a) (htypR : LetTyped X' 𝐰𝐬' Kc.fillR)
    (htwU : ∀ (o l : ℕ) (s₁ u : ℕ × Bool), (o, CExpr.table l s₁ u) ∈ leavesFrom e' 0 →
      wordPerm TL.σ ((portWordAt 𝐰𝐬' u).map X'.letterOf) = wordPerm TL.σ ((portWordAt 𝐰𝐬' s₁).map X'.letterOf)) :
    ∃ (u' : ℕ × ℕ) (s' : List (Option FlowStep × Bool)) (a a' : Fin RT.letters), (u', sv m) ∈ varLetters Kc.fillR 0 0 ∧
      LeafEntry TL (inPC TL X' 𝐰𝐬') (outPC TL X' 𝐰𝐬') X' 𝐰𝐬' 1 Kc.fillR 0 u' a ∧
      Follows (chainTransportS TL code act (inPC TL X' 𝐰𝐬') (outPC TL X' 𝐰𝐬') X' 𝐰𝐬' 1 Kc.fillR y' s') (V m) a a' ∧
      (∃ a'', LeafEntry TL (inPC TL X' 𝐰𝐬') (outPC TL X' 𝐰𝐬') X' 𝐰𝐬' 1 Kc.fillR 0
          (oE' + os, (portWordAt 𝐰𝐬' s₁).length + j) a'' ∧ RT.letterSort a'' = RT.letterSort a') ∧
      ∃ (off hh o : ℕ) (q : ℕ × Bool) (x₁ : ℕ × ℕ),
        (off, oE' + os, CExpr.table l s₁ t₁) ∈ wordNodesFrom (Record.evalWith (𝐂) 𝐄 K 𝐬𝐭 r).2 0 0 ∧
        Record.privStripSite (𝐂) 𝐄 K 𝐬𝐭 slL r off = some (hh, o, .cup q) ∧ q.1 < (𝐂).n0 r.program ∧
        (x₁, (Record.pubCupLetter (𝐂) wl K r q j).2.1.1) ∈ varLetters Kc.fillL 0 0 ∧
        sv m = varOf (Record.pubCupLetter (𝐂) wl K r q j).2.1.1 := by
  -- the node of the hole
  obtain ⟨i, hsi, hp, hq, H⟩ := privStripSite_ctxHole (𝐂) 𝐄 K 𝐬𝐭 slL r hsP hsQ hC hH
  have hleafE := mem_leavesFrom_of_wordNodes _ hkw
  have hleg : ∀ i j o a, legPiece ((𝐂).stdLegS r.program (Record.fwdOut (𝐂) K r) 𝐬𝐭 i j o a) = true :=
    fun i j o a => legPiece_stdLegS (𝐂) r.program _ _ i j o a
  obtain ⟨t, w, hi⟩ : ∃ t w, r.exprs.getD i (.cup 0) = .detached t w := by
    have hs' := hsi
    unfold Record.specNode at hs'
    revert hq hs'
    cases r.exprs.getD i (.cup 0) with
    | detached t w => exact fun _ _ => ⟨t, w, rfl⟩
    | fixed t s g => exact fun hq _ => absurd hkw (not_table_evalFixed (𝐂) r.program _ hleg i t s g hq)
    | fixedMap t s g => exact fun hq _ => absurd hkw (not_table_evalFixed (𝐂) r.program _ hleg i t s g hq)
    | _ => intro _ h; simp at h
  rw [hi] at hp hq
  obtain ⟨hyl, hyl', hsrc, hok⟩ := hslice (nodePlus_detached_comp (𝐂) K r.program _ _ _ hp)
    (evalIsland_tensor (𝐂) 𝐄 K _ r (by exact hq))
  have hlt : i < r.exprs.length := by
    by_contra h
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hi
    cases hi
  have hcov : (𝐂).NodeCovered r.program K (.detached t w) := by
    refine hcovR _ ?_
    rw [← hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    exact List.getElem_mem hlt
  obtain ⟨iE, iE', hE, hE'⟩ := posAtL_ctxHole hlo hH hM
    (PosAtL.refl (outP := outPC TL 𝐐.X 𝐰𝐬) (ρ := 1) (c := Kc.fillL))
    (PosAtL.refl (outP := outPC TL X' 𝐰𝐬') (ρ := 1) (c := Kc.fillR))
  have htyp : LetTyped 𝐐.X 𝐰𝐬 e := letTyped_posAtL hE (by rw [hKL]; exact htypD)
  -- the strip stands for the cup `2n + 1` of the node
  obtain ⟨oc, hoc, hbd, hch⟩ := kit_stripBranch X TL code act X' hlo c₁ hc₁ hact1 hactOne hactMul hactComp hσ K hK r
    hb more hmore hi hcov hp hq htyp hM hH hyl hyl' hok hsrc (𝐬𝐋) hSl hDp hDl hCl hCu hn
  obtain ⟨off, hh, q, hoff, hs, hwn, hlq⟩ := H hkw hl hn hoc
  have hjq := hbd q hlq hleafE j hj
  have hlit := (detached_cup_flat (𝐂) wl r.program hflat ha _ hleg K (r.exprLegs K) (fun _ => none) i t w hp hlq).1
  have hne : portWordAt 𝐰𝐬 q ≠ [] := fun h0 => by
    have := hjq
    simp only [h0, List.length_nil] at this
    omega
  obtain ⟨hX, C, hC', hN⟩ := hbend hh (oE + oc) q hwn hlit hne
  have hjf : j < Record.flen (𝐂) K r q.1 := by
    have h1 : (portWordAt 𝐰𝐬 q).length = Record.flen (𝐂) K r q.1 := by
      show (portWordAt 𝐰𝐬 q).length = (𝐰𝐬.word q.1).length
      unfold portWordAt
      split <;> simp [length_dualWord]
    omega
  -- the chain of the cup and its value
  obtain ⟨x₀, hv, hpub⟩ := privStripVal_chain (𝐂) 𝐄 wl K 𝐬𝐭 slL r TL hτ code (plusPasses 𝐰𝐬) hflat htr hcovR
    htypD hpass hσd hdualL hds hspec y startVal hs hwn hX hC' hN hjf
  rw [← hKL] at hv hpub
  obtain ⟨St, hspl, hent, hvar⟩ := hstart x₀ _ hv
  obtain ⟨u', s', a, a', hu', hLS, hLE, hF⟩ := hch hleafE j hj x₀ _ St hspl hpub hent
  obtain ⟨hsv1, hsv2⟩ := hsv off hoff
  have hsvm : sv m = varOf (Record.pubCupLetter (𝐂) wl K r q j).2.1.1 := by
    rw [hsv1]
    unfold Record.privStripLab
    rw [hs]
  have hu'v : (u', sv m) ∈ varLetters Kc.fillR 0 0 := by rw [hsvm]; exact hvar u' hu'
  -- the typed letter of the far letter of the strip
  have htwU' : ∀ (o l : ℕ) (s₁ u : ℕ × Bool), (o, CExpr.table l s₁ u) ∈ leavesFrom e' 0 →
      wordPerm TL.σ ((portWordAt (Record.evalProgram (𝐂) 𝐄 K r) u).map X'.letterOf) =
        wordPerm TL.σ ((portWordAt (Record.evalProgram (𝐂) 𝐄 K r) s₁).map X'.letterOf) := htwU
  obtain ⟨oc₂, hoc₂, hsort⟩ := kit_stripBranch_endSort (sm := sm) (passes' := passes') (tabTurns' := tabTurns') X TL code act X' hlo c₁ hc₁ hact1
    hactOne hactMul hactComp hσ
    K hK r hb more hmore hi hcov hp hq htyp hM hH hyl hyl' hok hsrc (𝐬𝐋) hSl hDp hDl hCl hCu hσd hdualL hds
    (by rw [hKL]; exact htypD) htypR htwU' hn
  have hocE : oc₂ = oc := Option.some.inj (hoc₂.symm.trans hoc)
  subst hocE
  obtain ⟨sp, -, ap, ap', hap, hap', -, hfp⟩ := hpub
  -- the start of the private chain carries the typed letter of the start of the public chain
  obtain ⟨a₂, ha₂, hsa₂⟩ := hent ap hap u' hu'
  have haa : a = a₂ := by
    obtain ⟨b₁, l₁, k₁, m₁, e₁⟩ := leafEntry_varLifts TL (inPC TL X' 𝐰𝐬') (outPC TL X' 𝐰𝐬') X' 𝐰𝐬' Kc.fillR 1 0 0 u'
      _ a hu'v hLE
    obtain ⟨b₂, l₂, k₂, m₂, e₂⟩ := leafEntry_varLifts TL (inPC TL X' 𝐰𝐬') (outPC TL X' 𝐰𝐬') X' 𝐰𝐬' Kc.fillR 1 0 0 u'
      _ a₂ hu'v ha₂
    rw [k₁] at k₂
    rw [m₁] at m₂
    cases k₂
    cases m₂
    rw [e₁, e₂]
  rw [← haa] at hsa₂
  -- the two ends have one sort
  obtain ⟨la, xa, rfl⟩ := leafEntry_lo hLE
  obtain ⟨lp, xp, rfl⟩ := leafEntry_lo hap
  have hs1 := follows_listHom_sort hτ hpos hF
  have hs2 := follows_listHom_sort hτ hpos hfp
  have hs3 := letterSort_mul_right_congr hτ hpos
    (Record.privStripVal (𝐂) 𝐄 wl K 𝐬𝐭 slL TL hτ code r y startVal off j).right⁻¹ hsa₂
  obtain ⟨a'', ha'', hs''⟩ := hsort (l := l) (s₁ := s₁) (t₁ := t₁) hleafE j hj _ hap'
  refine ⟨u', s', _, a', hu'v, hLE, by rw [hsv2]; exact hF, ⟨a'', ha'', ?_⟩, off, hh, oE + oc₂, q, x₀, hoff, hs, hX,
    hv, hsvm⟩
  rw [hs'', hs2, hs1]
  exact hs3.symm

end Kit

end SymPlGH.Paper.Section14Record
