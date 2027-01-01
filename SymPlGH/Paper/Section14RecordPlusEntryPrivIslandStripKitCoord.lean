module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandStripKit
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandStripFar
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandStripSiteHoles
public import SymPlGH.Paper.Section14RecordPlusEntryPrivRootCarrierChains

/-!
# A turn coordinate of a strip at the kit is carried by a chain following its value (Section 14.10,
Lemma 14.47; Lemma 14.37)

At the kit of the route, `D⁺` and the evaluation expression being the fillings of a matched context whose holes are the
blocks of special nodes (`Record.StripSiteCtx`), let a turn coordinate `m` be carried by the far letter `j` of a strip
table in a hole. The hole is a detached node (a fixed tensor has no table), the strip stands for the cup `2n + 1` of the
node in `D⁺` (`privStripSite_ctxHole`), and the letter `j` of that cup is joined to the reader of the start of its run
by a chain following the value of the letter `j` of the copy of the strip (`privStripVal_chain`). Spliced into the
evaluation expression (`kit_stripBranch`) the chain reaches the far letter from a start carrying the start variable of
the coordinate, and every carrier of `m` is the far letter or shares `m` with it (`stripFar_carriers`): the coordinate
has the coordinate data of the public form (`kit_stripCoord`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.CopyPartition
  SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Paper.Section14RecordKit
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

section Fixed

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

theorem not_table_readsAt (lg : ℕ → Letter → CExpr P.R.signature) (hlg : ∀ o a, legPiece (lg o a) = true) :
    ∀ (o : ℕ) (w : Word) (off o' : ℕ) {k oo l : ℕ} {s t : ℕ × Bool},
      (k, oo, CExpr.table l s t) ∉ wordNodesFrom (Cat.readsAt ws lg o w) off o'
  | _, [], _, _, _, _, _, _, _, h => by simp [PlusCatalogue.readsAt, wordNodesFrom] at h
  | o, a :: rest, off, o', k, oo, l, s, t, h => by
      simp only [PlusCatalogue.readsAt, wordNodesFrom, List.mem_append] at h
      rcases h with h | h
      · have := hlg o a
        generalize lg o a = c at this h
        cases c <;> simp_all [legPiece, wordNodesFrom]
      · exact not_table_readsAt lg hlg (o + 1) rest _ _ h

/-- **The evaluation of a fixed tensor has no table.** -/
theorem not_table_evalFixed (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
    (hleg : ∀ i j o a, legPiece (leg i j o a) = true) (i t : ℕ) (s g : List ℕ) {c : CExpr P.R.signature}
    (hc : evalFixed Cat leg ws i t s g = some c) {k oo l : ℕ} {s₁ t₁ : ℕ × Bool} :
    (k, oo, CExpr.table l s₁ t₁) ∉ wordNodesFrom c 0 0 := by
  unfold evalFixed at hc
  obtain ⟨kk, -, rfl⟩ := Option.map_eq_some_iff.mp hc
  intro h
  simp only [wordNodesFrom, List.mem_append, List.not_mem_nil, or_false] at h
  exact not_table_readsAt Cat ws (leg i 0) (hleg i 0) 0 _ _ _ h

end Fixed

theorem letTyped_posAtL {L : PlanarCounting.Statement.ExactFieldPresentation} {R₀ : RecordDatum L} {H : Type}
    [Group H] {X : CompressedExpansion R₀.signature} {ws : WordProgram} {outP : CExpr R₀.signature → H} {ρ : H}
    {c e : CExpr R₀.signature} {o i vb : ℕ} {ρe : H} (h : PosAtL outP ρ c e o i vb ρe) (hc : LetTyped X ws c) :
    LetTyped X ws e := by
  induction h with
  | refl => exact hc
  | compL _ ih => exact ih.1
  | compR _ ih => exact ih.2.1
  | tens_l _ ih => exact ih.1
  | tens_r _ ih => exact ih.2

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
/-- **A turn coordinate carried by a far letter of a strip has the coordinate data of the public form** at the kit
(Lemma 14.47; the first branch of `IslCoordCarriers`): `D⁺` and the evaluation expression being the fillings of
a matched context whose holes are the blocks of special nodes, read at tuples matched on the island sites at the hole,
the coordinate `m` carried by the far letter `j` of a strip table in the hole, whose start variable and value are those
of the letter `j` of the copy of the strip (`Record.privStripLab`, `Record.privStripVal`), is reached from a start
carrying its start variable along a chain following its value, and every carrier of `m` from the far letter by a chain
moving nothing. -/
theorem kit_stripCoord [RT.PrincipalReaders] {A : H → Matrix RT.Reg RT.Reg 𝐐.L.K}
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
    (hyl : vbE + nVars e ≤ y.length) (hyl' : vbE' + nVars e' ≤ y'.length)
    (hok : ForcedOK (islandSitesB (kitForced X 𝐁 𝐕) c₁ e e').2 ((y.drop vbE).take (nVars e)))
    (hsrc : SrcMatch (islandSitesB (kitForced X 𝐁 𝐕) c₁ e e').1 ((y.drop vbE).take (nVars e))
      ((y'.drop vbE').take (nVars e')))
    (slL : ℕ → Bool) (hSl : ∀ s, (𝐬𝐋) (𝐄.labSl s) = true) (hDp : ∀ s, (𝐬𝐋) (𝐄.labDp s) = false)
    (hDl : ∀ s, (𝐬𝐋) (𝐄.labDl s) = false) (hCl : ∀ s b, (𝐬𝐋) (𝐄.labCl s b) = false)
    (hCu : ∀ s, (𝐬𝐋) (𝐄.labCu s) = false)
    {kw os l : ℕ} {s₁ t₁ : ℕ × Bool} (hkw : (kw, os, CExpr.table l s₁ t₁) ∈ wordNodesFrom e' 0 0)
    (hl : (𝐬𝐋) l = true) {n : ℕ} (hn : (stripOffs (𝐬𝐋) e' 0)[n]? = some os)
    {j : ℕ} (hj : j < ((portWordAt 𝐰𝐬' t₁).length - (portWordAt 𝐰𝐬' s₁).length) / 2)
    (wl : ℕ → Word) (hflat : (𝐂).flat r.program = flatD wl r.program) (htr : (𝐂).TransColour)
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
      q.1 < (𝐂).n0 r.program ∧ ∃ C, Record.chainOfF (𝐂) K r q.1 = some C ∧
        NamesAt (𝐂) wl K r TL hτ code (plusPasses 𝐰𝐬) y startVal q.1)
    {kind : ℕ → LabShape RT.letters} {ps : List ℕ} {sv : ℕ → ℕ} {V : ℕ → Equiv.Perm (Σ s, Fin (RT.slots s))}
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
    (hkind : ∃ (xs : Fin RT.letters) (is : Fin (RT.readerCount xs)), kind (ps.getD (sv m) 0) = .reader xs ∧
      (y'[sv m]?).map Fin.val = some is.val ∧
      ∀ u' a, (u', sv m) ∈ varLetters Kc.fillR 0 0 →
        LeafEntry TL (inPC TL X' 𝐰𝐬') (outPC TL X' 𝐰𝐬') X' 𝐰𝐬' 1 Kc.fillR 0 u' a → RT.letterSort a = RT.letterSort xs)
    (hTI : TurnsIn X' 𝐰𝐬' letterCup' tabTurns' (CarrierAt X' 𝐰𝐬' letterCup' Kc.fillR) Kc.fillR 0 0)
    (htab : tabTurns' l s₁ t₁ = privStripTurns 𝐰𝐬' s₁ t₁)
    (hsm : ∀ p (hp : p < (portWordAt 𝐰𝐬' t₁).length),
      (p < ((portWordAt 𝐰𝐬' t₁).length - (portWordAt 𝐰𝐬' s₁).length) / 2 ∨
        ((portWordAt 𝐰𝐬' t₁).length - (portWordAt 𝐰𝐬' s₁).length) / 2 + (portWordAt 𝐰𝐬' s₁).length ≤ p) →
      sm (X'.letterOf ((portWordAt 𝐰𝐬' t₁)[p]'hp)) = false)
    (slI dlI : ℕ → Bool) :
    IslCoordCarriers (T := TL) (code := code) (X := X') (ws := 𝐰𝐬') (sm := sm) (letterCup := letterCup')
      (tabTurns := tabTurns') hτ slI dlI passes' Kc.fillR kind ps sv V y' m := by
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
  obtain ⟨hX, C, hC', hN⟩ := hbend hh (oE + oc) q hwn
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
  obtain ⟨xs, is, hk1, hk2, hk3⟩ := hkind
  have hu'v : (u', sv m) ∈ varLetters Kc.fillR 0 0 := by rw [hsvm]; exact hvar u' hu'
  -- the carriers
  have hleafR : (oE' + os, CExpr.table l s₁ t₁) ∈ leavesFrom Kc.fillR 0 := by
    refine leavesFrom_posAt hE'.posAt _ ?_
    rw [leavesFrom_offShift e' 0 oE']
    exact List.mem_map.mpr ⟨_, hleafE, by simp; omega⟩
  refine Or.inl ⟨u', (oE' + os, (portWordAt 𝐰𝐬' s₁).length + j), s', xs, a, a', is, hu'v, hLS, hm, hk1, hk2,
    hk3 u' a hu'v hLE, by rw [hsv2]; exact hF, fun x' h1 h2 => ?_⟩
  exact stripCarriers (T := TL) (code := code) (act := act) y'
    (fun x' => (x', m) ∈ turnLetters X' 𝐰𝐬' letterCup' tabTurns' Kc.fillR 0 0 ∧ CarrierAt X' 𝐰𝐬' letterCup' Kc.fillR x')
    (fun x' hx' => stripFar_carriers hTI hleafR htab hsm hj hm x' hx'.1 hx'.2) x' ⟨h1, h2⟩

end Kit

end SymPlGH.Paper.Section14Record
