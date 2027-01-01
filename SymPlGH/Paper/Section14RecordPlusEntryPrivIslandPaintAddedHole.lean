module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandDetachedUnits
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandPaintGoodHole
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandPaintGoodTree
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandPaintAddedStart
public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingSitesAdded
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxSiteMap
public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingHoleSources

/-!
# Chains inside a hole holding a detached node from corresponding starts of the readers and of the legs read
backwards (Section 14.10, Lemmas 14.46 and 14.47; proof of Lemma 14.23)

Let a hole of a matched context hold the expansion of a detached node (its inclusion, the equality tensors of one and
two legs with identity legs, and its tree) and its island core. Every reader of the tree is the reader of an output of
a listed readout on its frontier, whose variable is the source of the read of the decoder of the readout at that
output: the private colour at that target letter of the tree is the private colour of a reader of the private copy
(`readout_holeColour_len`). The leg of the rank of an added private variable of the hole is an output of a listed
readout without a variable, the decoder of the readout reading the added variable there: with readers on the added
legs that output carries the source of the added variable. So every colour of the node is the empty colour or the
private colour of a corresponding start of the readers and of the legs read backwards (`addedStartCorr`), and every
chain inside the hole from a letter of the hole to a boundary letter is a chain with share steps of the second filling
from such a corresponding start (`hsegS_detached_added`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

section Lists

theorem mem_of_getD_true {l : List Bool} {o : ℕ} (h : l.getD o false = true) : o < l.length ∧ l[o]? = some true := by
  rw [List.getD_eq_getElem?_getD] at h
  cases ho : l[o]? with
  | none => rw [ho] at h; simp at h
  | some b =>
      rw [ho] at h
      simp only [Option.getD_some] at h
      subst h
      exact ⟨(List.getElem?_eq_some_iff.mp ho).1, rfl⟩

theorem filter_map_comm {α β : Type} (f : α → β) (q : β → Bool) (L L' : List α) (h : L.map f = L'.map f) :
    (L.filter (q ∘ f)).map f = (L'.filter (q ∘ f)).map f := by
  rw [← List.filter_map, ← List.filter_map, h]

end Lists

section Hole

variable {Q : PlusData} (Cat : PlusCatalogue Q) {RT : RecordDatum Q.L} {H : Type} [Group H]
  {T : LiftedLetters RT Q.R.letters H} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = Q.R.readerCount a}
  {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {couponOutL : H → Fin Q.R.signature.coupons → RT.Perms → TSel Q.R.readerCount → TSel Q.R.readerCount}
  {carries : Fin Q.R.signature.coupons → Bool}
  {X X' : CompressedExpansion Q.R.signature} {ws' ws₀ : WordProgram}
  {letterCup : ∀ a : Letter, OExpr Q.R.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {letterCup' : ∀ a : Letter, OExpr Q.R.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)]}
  {tabF tabF' : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel Q.R.readerCount → TSel Q.R.readerCount}
  {y y' t t' : List (Fin d)} {passes' : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop}
  {sm : Fin Q.R.letters → Bool} {tabTurns' : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)}
  {K : SiteCtx Q.R.signature} {σ : TSel Q.R.readerCount}

set_option hygiene false in
local notation "𝐰" => Cat.plusProgram ws₀
set_option hygiene false in
local notation "𝐃" => privColour T code act (inPC T X' ws') (outPC T X' ws') sm X' ws' letterCup' passes' tabTurns' 1
  K.fillR y'

variable (hlo : X'.letterOf = X.letterOf)
  (hM : CtxMatch T hreaders code act couponOutL carries X X' (Cat.plusProgram ws₀) ws' letterCup letterCup' tabF tabF'
    y y' t t' K 0 0 0 0 1 σ)

include hlo hM in
set_option maxHeartbeats 16000000 in
/-- **Chains inside a hole holding a detached node from a letter of the hole to a boundary letter** are chains with
share steps of the second filling from a corresponding start of the readers and of the legs read backwards, with the
same move up to the move by the sites at the end (Lemma 14.47; the hypothesis `hsegS` of
`letterChain_splice_start` at the hole), when the private sources of the hole stand in `srcs`, separately, every
local tensor of the tree is forced and reads nothing or is a listed readout on its frontier, the leg of the rank of an
added private variable of the hole has the reader of the source of the variable at its leaf in the node with readers
on more legs, and distinct added private variables have distinct legs. -/
theorem hsegS_detached_added (hactOne : ∀ t, act t 1 = 1) (srcs : List (Option ℕ)) (bwd : ℕ → ℕ × ℕ) (rk : ℕ → ℕ)
    (hbwd : ∀ k, (bwd k).2 = 0) (s : Bool) (lgI lgO : ℕ → Letter → CExpr Q.R.signature)
    (hlgI : ∀ o a, LegOne (lgI o a))
    (kincl kone ktwo : Fin Q.R.signature.coupons) (xb aT aF : Letter)
    (hbankL : (∃ b, lgI 0 xb = .read b) ∨ ∃ w, lgI 0 xb = .identity w)
    (hlgI1 : ∀ o a, (a = xb ∨ a = aT ∨ a = aF) → PaintLegOne 𝐰 (lgI o a)) (hlgI2 : ∀ o, PaintLegOne ws' (lgI o xb))
    (hlgO : ∀ o a, ∃ w, lgO o a = .identity w ∧ ((a = aT ∨ a = aF) → (portWordAt 𝐰 w).length = 1))
    {tm : CExpr Q.R.signature}
    {Ys : List (ℕ × Bool)} {pN : ℕ × Bool} {body : CExpr Q.R.signature} (I : IslandPorts Q.R.signature)
    (fc : Fin Q.R.signature.coupons → Bool) (c₁ : Fin d) (stripL : ℕ → Bool) {vbE vbE' : ℕ} {ρE : H} {oE oE' : ℕ}
    (hH : CtxHole T X 𝐰 K 0 0 1 0 0 (detachedPlusE Cat ws₀ s (Cat.wrapOcc ws₀ lgI kincl [xb] [aT, aF])
        (Cat.wrapOcc ws₀ lgO kone [] [aF]) tm (Cat.wrapOcc ws₀ lgO ktwo [aT, aF] []) Ys)
      (.tensor (.identity (Cat.emptyAddr ws₀, false)) (.comp (Cat.readsAt ws₀ lgI 0 [xb])
        (.comp (.table I.labCl pN I.root) (.comp (.table I.labCu I.root I.leg) body))))
      vbE vbE' ρE oE oE')
    (htmP : ∀ (ρ' : H) (vb' o' : ℕ) (S' Tg' : ℕ → SiteColour),
      (∀ j, S' j = SiteColour.bot ∨ ∃ x', S' j = 𝐃 x') → (∀ j, Tg' j = SiteColour.bot ∨ ∃ x', Tg' j = 𝐃 x') →
      CrossOK Cat ws₀ (outPC T X 𝐰) 𝐰 s tm ρ' →
      TreeEqs Cat ws₀ T code act (inPC T X 𝐰) (outPC T X 𝐰) X 𝐰 y s tm ρ' vb' Tg' →
      PaintOK T code act (inPC T X 𝐰) (outPC T X 𝐰) X 𝐰 (plusPasses 𝐰) y
        (fun _ C => C = SiteColour.bot ∨ ∃ x', C = 𝐃 x') ρ' tm vb' o' S' Tg')
    (hok : ∀ ρ' : H, CrossOK Cat ws₀ (outPC T X 𝐰) 𝐰 s tm ρ')
    (hcp : CupPair Cat ws₀ (ws := 𝐰) (outP := outPC T X 𝐰) s tm)
    (hcolT : (portWordAt 𝐰 (Cat.colourPort ws₀ s true)).length = 1)
    (hcolF : (portWordAt 𝐰 (Cat.colourPort ws₀ s false)).length = 1)
    (hemp : (portWordAt 𝐰 (Cat.emptyAddr ws₀, false)).length = 0)
    (hYs : CrossLeftOK (Cat := Cat) (ws₀ := ws₀) (ws := 𝐰) s false Ys.reverse)
    (htwoS : inLen 𝐰 (Cat.wrapOcc ws₀ lgO ktwo [aT, aF] []) = 2)
    (htwoT : ∀ o, runTgt 𝐰 (Cat.wrapOcc ws₀ lgO ktwo [aT, aF] []) o = [])
    (htmT : ∀ o, (runTgt 𝐰 tm o).length = portsLenW 𝐰 Ys)
    (hcol : outPC T X 𝐰 (.identity (Cat.colourPort ws₀ s false)) = 1)
    (hemp' : portWordAt ws' (Cat.emptyAddr ws₀, false) = [])
    (hSP : StripPart Cat T code act X X' 𝐰 ws' ws₀ fc c₁ I stripL s tm body)
    (hval : ValidT fc c₁ tm body ((y.drop (vbE + (nVars (Cat.wrapOcc ws₀ lgI kincl [xb] [aT, aF]) +
        nVars (Cat.wrapOcc ws₀ lgO kone [] [aF])))).take (nVars tm))
      ((y'.drop (vbE' + nVars (Cat.readsAt ws₀ lgI 0 [xb]))).take (nVars body)))
    {G : GTree} (hbody : islandBody I G 0 = some body) (hDp : stripL I.labDp = false)
    (hDl : ∀ Z, stripL (I.labDl Z) = false) (hSl : ∀ Y, stripL (I.labSl Y) = true)
    (hplace : ∀ {k' : ℕ} {Y : Word} {c₀ : GTree}, StripIn G 0 k' Y c₀ →
      (portWordAt ws' (I.wp (k' + 2))).length = 2 * (portWordAt ws' (I.wp k')).length +
        (portWordAt ws' I.leg).length)
    (htypB : LetTyped X' ws' body)
    (hstripT : ∀ (p l : ℕ) (s₁ t₁ : ℕ × Bool), (p, CExpr.table l s₁ t₁) ∈ leavesFrom K.fillR 0 → stripL l = true →
      tabTurns' l s₁ t₁ = privStripTurns ws' s₁ t₁ ∧ ∀ q (hq : q < (portWordAt ws' t₁).length),
        (q < ((portWordAt ws' t₁).length - (portWordAt ws' s₁).length) / 2 ∨
          ((portWordAt ws' t₁).length - (portWordAt ws' s₁).length) / 2 + (portWordAt ws' s₁).length ≤ q) →
        sm (X'.letterOf ((portWordAt ws' t₁)[q]'hq)) = false)
    (hfI : fc kincl = true) (hfO : fc kone = true) (hfW : fc ktwo = true)
    (hUe : UnitsOnly (detachedPlusE Cat ws₀ s (Cat.wrapOcc ws₀ lgI kincl [xb] [aT, aF])
        (Cat.wrapOcc ws₀ lgO kone [] [aF]) tm (Cat.wrapOcc ws₀ lgO ktwo [aT, aF] []) Ys))
    (hUtm : UnitsOnly tm) (htmNC : ∀ k g, tm ≠ .comp (.occ k) g)
    (hTU : ∀ q ∈ unitsPos tm (vbE + (nVars (Cat.wrapOcc ws₀ lgI kincl [xb] [aT, aF]) +
        nVars (Cat.wrapOcc ws₀ lgO kone [] [aF])))
        (oE + leafCount (Cat.wrapOcc ws₀ lgI kincl [xb] [aT, aF]) + 1 + leafCount (Cat.wrapOcc ws₀ lgO kone [] [aF])),
      (fc q.2.2.1 = true ∧ (∀ b ∈ q.2.2.2.1, b = false) ∧ ∀ b ∈ q.2.2.2.2, b = false) ∨
      (fc q.2.2.1 = false ∧ q.2.2.2.1 = [false] ∧ ∃ (R : CExpr Q.R.signature) (oR iR vbR : ℕ) (ρR : H) (pR : ℕ),
        TgtIn 𝐰 (outPC T X 𝐰) tm ρE R oR iR vbR ρR pR ∧ IsRU fc R q.2.2 ∧
        q.1 = oE + leafCount (Cat.wrapOcc ws₀ lgI kincl [xb] [aT, aF]) + 1 +
          leafCount (Cat.wrapOcc ws₀ lgO kone [] [aF]) + oR ∧
        q.2.1 = vbE + (nVars (Cat.wrapOcc ws₀ lgI kincl [xb] [aT, aF]) + nVars (Cat.wrapOcc ws₀ lgO kone [] [aF])) +
          vbR ∧
        ∀ o', o' < q.2.2.2.2.length →
          ((runTgt 𝐰 R (oE + leafCount (Cat.wrapOcc ws₀ lgI kincl [xb] [aT, aF]) + 1 +
            leafCount (Cat.wrapOcc ws₀ lgO kone [] [aF]) + oR))[o']?).map Prod.fst =
          some (q.1 + 3 + o', if q.2.2.2.2.getD o' false then 1 else 0)))
    (leafL : ℕ → Bool) (hRM : ReadMatch 𝐰 ws' (outPC T X 𝐰) fc (DecLeafOK ws' leafL) tm body)
    (hleafT : ∀ (p l : ℕ) (s₁ t₁ : ℕ × Bool) (j : ℕ), (p, CExpr.table l s₁ t₁) ∈ leavesFrom K.fillR 0 →
      leafL l = true → j < (portWordAt ws' t₁).length →
      passes' l s₁ t₁ j ∧ tableCont ws' s₁ (portWordAt ws' s₁).length j = 1 + j)
    (hDec : ∀ (m : ℕ) (kd : Fin Q.R.signature.coupons) (k : ℕ), (decoderUnits body)[m]? = some (kd, k) →
      Q.R.signature.input kd = [])
    (hSrc : ∀ (jl : ℕ) (o : Option ℕ), (islandSitesB fc c₁ (detachedPlusE Cat ws₀ s
        (Cat.wrapOcc ws₀ lgI kincl [xb] [aT, aF]) (Cat.wrapOcc ws₀ lgO kone [] [aF]) tm
        (Cat.wrapOcc ws₀ lgO ktwo [aT, aF] []) Ys)
        (.tensor (.identity (Cat.emptyAddr ws₀, false)) (.comp (Cat.readsAt ws₀ lgI 0 [xb])
          (.comp (.table I.labCl pN I.root) (.comp (.table I.labCu I.root I.leg) body))))).1[jl]? = some o →
      srcs[vbE' + jl]? = some (o.map (· + vbE)))
    (hSep : ∀ (i₁ i₂ v : ℕ), srcs[i₁]? = some (some v) → srcs[i₂]? = some (some v) → i₁ = i₂)
    (hBwd : ∀ j, srcs[j]? = some none → (∃ z, (z, j) ∈ varLetters K.fillR 0 0) → oE ≤ (bwd (rk j)).1 →
      (bwd (rk j)).1 < oE + leafCount (detachedPlusE Cat ws₀ s (Cat.wrapOcc ws₀ lgI kincl [xb] [aT, aF])
        (Cat.wrapOcc ws₀ lgO kone [] [aF]) tm (Cat.wrapOcc ws₀ lgO ktwo [aT, aF] []) Ys) →
      vbE' ≤ j ∧ j < vbE' + nVars (CExpr.tensor (S := Q.R.signature) (.identity (Cat.emptyAddr ws₀, false))
        (.comp (Cat.readsAt ws₀ lgI 0 [xb]) (.comp (.table I.labCl pN I.root) (.comp (.table I.labCu I.root I.leg)
          body)))) ∧
      ∃ (cA : CExpr Q.R.signature) (vbA q : ℕ), LegRel LegUp (detachedPlusE Cat ws₀ s
          (Cat.wrapOcc ws₀ lgI kincl [xb] [aT, aF]) (Cat.wrapOcc ws₀ lgO kone [] [aF]) tm
          (Cat.wrapOcc ws₀ lgO ktwo [aT, aF] []) Ys) cA ∧
        ((wrapUnits cA).map WrapUnit.nVars).sum = nVars cA ∧
        (islandSitesB fc c₁ cA (.tensor (.identity (Cat.emptyAddr ws₀, false)) (.comp (Cat.readsAt ws₀ lgI 0 [xb])
          (.comp (.table I.labCl pN I.root) (.comp (.table I.labCu I.root I.leg) body))))).1.length =
          nVars (CExpr.tensor (S := Q.R.signature) (.identity (Cat.emptyAddr ws₀, false))
            (.comp (Cat.readsAt ws₀ lgI 0 [xb]) (.comp (.table I.labCl pN I.root) (.comp (.table I.labCu I.root I.leg)
              body)))) ∧
        (islandSitesB fc c₁ cA (.tensor (.identity (Cat.emptyAddr ws₀, false)) (.comp (Cat.readsAt ws₀ lgI 0 [xb])
          (.comp (.table I.labCl pN I.root) (.comp (.table I.labCu I.root I.leg) body))))).1[j - vbE']? =
          some (some q) ∧
        (((bwd (rk j)).1, 1), vbA + q) ∈ varLetters cA vbA oE)
    (hInj : ∀ j j', srcs[j]? = some none → srcs[j']? = some none → (∃ z, (z, j) ∈ varLetters K.fillR 0 0) →
      (∃ z, (z, j') ∈ varLetters K.fillR 0 0) → bwd (rk j) = bwd (rk j') → j = j') :
    ∀ (u : ℕ × ℕ) (bv : Bool) (jv : ℕ) (v v' : ℕ × ℕ) (st : List (FlowStep × Bool)),
      oE ≤ u.1 → u.1 < oE + leafCount (detachedPlusE Cat ws₀ s (Cat.wrapOcc ws₀ lgI kincl [xb] [aT, aF])
        (Cat.wrapOcc ws₀ lgO kone [] [aF]) tm (Cat.wrapOcc ws₀ lgO ktwo [aT, aF] []) Ys) →
      holeBnd 𝐰 (detachedPlusE Cat ws₀ s (Cat.wrapOcc ws₀ lgI kincl [xb] [aT, aF])
        (Cat.wrapOcc ws₀ lgO kone [] [aF]) tm (Cat.wrapOcc ws₀ lgO ktwo [aT, aF] []) Ys) oE bv jv = some v →
      holeBnd ws' (.tensor (.identity (Cat.emptyAddr ws₀, false)) (.comp (Cat.readsAt ws₀ lgI 0 [xb])
        (.comp (.table I.labCl pN I.root) (.comp (.table I.labCu I.root I.leg) body)))) oE' bv jv = some v' →
      LetterChainIn (ws := 𝐰) (passes := plusPasses 𝐰)
        (fun z => oE ≤ z.1 ∧ z.1 < oE + leafCount (detachedPlusE Cat ws₀ s (Cat.wrapOcc ws₀ lgI kincl [xb] [aT, aF])
          (Cat.wrapOcc ws₀ lgO kone [] [aF]) tm (Cat.wrapOcc ws₀ lgO ktwo [aT, aF] []) Ys)) K.fillL u st v →
      ∃ u' s', addedStartCorr K srcs bwd rk u u' ∧ LetterChainS sm X' ws' letterCup' passes' tabTurns' K.fillR u' s' v' ∧
        (holeCorr T code act X' ws' ρE (.tensor (.identity (Cat.emptyAddr ws₀, false)) (.comp (Cat.readsAt ws₀ lgI 0 [xb])
            (.comp (.table I.labCl pN I.root) (.comp (.table I.labCu I.root I.leg) body)))) vbE' y' bv jv)⁻¹ *
          chainTransportS T code act (inPC T X' ws') (outPC T X' ws') X' ws' 1 K.fillR y' s' =
        (holeCorr T code act X 𝐰 ρE (detachedPlusE Cat ws₀ s (Cat.wrapOcc ws₀ lgI kincl [xb] [aT, aF])
            (Cat.wrapOcc ws₀ lgO kone [] [aF]) tm (Cat.wrapOcc ws₀ lgO ktwo [aT, aF] []) Ys) vbE y bv jv)⁻¹ *
          chainTransport T code act (inPC T X 𝐰) (outPC T X 𝐰) X 𝐰 1 K.fillL y st := by
  set INCL := Cat.wrapOcc ws₀ lgI kincl [xb] [aT, aF] with hINCL
  set ONE := Cat.wrapOcc ws₀ lgO kone [] [aF] with hONE
  set TWO := Cat.wrapOcc ws₀ lgO ktwo [aT, aF] [] with hTWO
  set rd := Cat.readsAt ws₀ lgI 0 [xb] with hrd
  set e := detachedPlusE Cat ws₀ s INCL ONE tm TWO Ys with he
  set e' : CExpr Q.R.signature := .tensor (.identity (Cat.emptyAddr ws₀, false))
    (.comp rd (.comp (.table I.labCl pN I.root) (.comp (.table I.labCu I.root I.leg) body))) with he'
  set oT := oE + leafCount INCL + 1 + leafCount ONE with hoT
  set vbT := vbE + (nVars INCL + nVars ONE) with hvbT
  set SC := addedStartCorr K srcs bwd rk with hSC
  set D := decoderUnits body with hD
  -- the legs
  have hpI : ∀ o a, legPiece (lgI o a) = true := fun o a => (hlgI o a).1
  have hpO : ∀ o a, legPiece (lgO o a) = true := fun o a => by obtain ⟨w, hw, -⟩ := hlgO o a; rw [hw]; try rfl
  have hloO : ∀ o a, LegOne (lgO o a) := fun o a => by
    obtain ⟨w, hw, -⟩ := hlgO o a; rw [hw]; exact ⟨rfl, rfl⟩
  have hpoO : ∀ o a, (a = aT ∨ a = aF) → PaintLegOne 𝐰 (lgO o a) := fun o a ha => by
    obtain ⟨w, hw, hl⟩ := hlgO o a; exact Or.inr (Or.inr ⟨w, hw, hl ha⟩)
  have hrdO : ∀ o a, isReadLeg (lgO o a) = false := fun o a => by obtain ⟨w, hw, -⟩ := hlgO o a; rw [hw]; try rfl
  -- the holes
  obtain ⟨iE, iE', hE, hE'⟩ := posAtL_ctxHole hlo hH hM
    (PosAtL.refl (outP := outPC T X 𝐰) (ρ := 1) (c := K.fillL))
    (PosAtL.refl (outP := outPC T X' ws') (ρ := 1) (c := K.fillR))
  have hBd : ∃ iB, PosAtL (outPC T X' ws') ρE e' body (1 + leafCount rd + 1 + 1) iB (nVars rd) ρE := by
    have h := ((((PosAtL.refl (outP := outPC T X' ws') (ρ := ρE) (c := e')).tens_r).compR).compR).compR
    exact ⟨_, h.congr_ov (by simp [leafCount]) (by simp [nVars, CExpr.varKinds])⟩
  obtain ⟨iB, hBd⟩ := hBd
  have hP : ∀ q, holeBnd ws' e' oE' false q =
      ((runTgt ws' body (oE' + (1 + leafCount rd + 1 + 1)))[q]?).map Prod.fst := by
    intro q
    simp only [he', holeBnd, runTgt, lettersAt, hemp', List.length_nil, List.range_zero, List.map_nil,
      List.nil_append]
    congr 3
    simp only [leafCount]
    omega
  -- the local tensors of the node
  obtain ⟨o1, v1, o2, v2, hUP⟩ := unitsPos_detachedPlusE Cat ws₀ s hpI hpO hpO kincl kone ktwo [xb] [aT, aF] [aF]
    [aT, aF] htmNC Ys vbE oE
  have hUI : UnitsOnly INCL := unitsOnly_wrapOcc Cat ws₀ lgI hlgI kincl [xb] [aT, aF]
  have hUO : UnitsOnly ONE := unitsOnly_wrapOcc Cat ws₀ lgO hloO kone [] [aF]
  have hwI : wrapUnits INCL = [(kincl, chainFlags rd, chainFlags (Cat.readsAt ws₀ lgI 1 [aT, aF]))] := by
    rw [← unitsPos_map INCL 0 0, unitsPos_wrapOcc Cat ws₀ hpI]; try rfl
  have hwO : wrapUnits ONE = [(kone, chainFlags (Cat.readsAt ws₀ lgO 0 []), chainFlags (Cat.readsAt ws₀ lgO 0 [aF]))] := by
    rw [← unitsPos_map ONE 0 0, unitsPos_wrapOcc Cat ws₀ hpO]; try rfl
  have hWE : wrapUnits e = (kincl, chainFlags rd, chainFlags (Cat.readsAt ws₀ lgI 1 [aT, aF])) ::
      (kone, chainFlags (Cat.readsAt ws₀ lgO 0 []), chainFlags (Cat.readsAt ws₀ lgO 0 [aF])) ::
        (wrapUnits tm ++ [(ktwo, chainFlags (Cat.readsAt ws₀ lgO 0 [aT, aF]),
          chainFlags (Cat.readsAt ws₀ lgO 2 []))]) := by
    rw [← unitsPos_map e vbE oE, hUP]
    simp [unitsPos_map, hrd]
  have hsum : ([(kincl, chainFlags rd, chainFlags (Cat.readsAt ws₀ lgI 1 [aT, aF])),
      (kone, chainFlags (Cat.readsAt ws₀ lgO 0 []), chainFlags (Cat.readsAt ws₀ lgO 0 [aF]))].map
        WrapUnit.nVars).sum = nVars INCL + nVars ONE := by
    rw [← sum_nVars_unitsOnly INCL hUI, ← sum_nVars_unitsOnly ONE hUO, hwI, hwO]
    simp
  have hRe : readoutUnits fc 0 (wrapUnits e) =
      (readoutUnits fc 0 (wrapUnits tm)).map fun p => (p.1 + (nVars INCL + nVars ONE), p.2) := by
    rw [hWE]
    have e1 : ∀ (U : List (WrapUnit Q.R.signature)) (a b c : WrapUnit Q.R.signature), a :: b :: (U ++ [c]) =
        [a, b] ++ U ++ [c] := by intros; simp
    rw [e1, readoutUnits_append, readoutUnits_append]
    have hab : readoutUnits fc 0 [(kincl, chainFlags rd, chainFlags (Cat.readsAt ws₀ lgI 1 [aT, aF])),
        (kone, chainFlags (Cat.readsAt ws₀ lgO 0 []), chainFlags (Cat.readsAt ws₀ lgO 0 [aF]))] = [] := by
      simp [readoutUnits, hfI, hfO]
    have hc : ∀ off, readoutUnits fc off [(ktwo, chainFlags (Cat.readsAt ws₀ lgO 0 [aT, aF]),
        chainFlags (Cat.readsAt ws₀ lgO 2 []))] = [] := fun off => by simp [readoutUnits, hfW]
    rw [hab, hc, List.nil_append, List.append_nil, readoutUnits_shift0, Nat.zero_add, hsum]
  -- the bank start
  have hflI : chainFlags rd = [isReadLeg (lgI 0 xb)] := by simp [hrd, PlusCatalogue.readsAt, chainFlags]
  have hbank : bankSrc fc (wrapUnits e) = if isReadLeg (lgI 0 xb) then [some 0] else [] := by
    rw [hWE]
    simp only [bankSrc, hfI, ↓reduceIte, hflI]
    cases isReadLeg (lgI 0 xb) <;> simp
  have hnrd : nVars rd = if isReadLeg (lgI 0 xb) then 1 else 0 := by
    have h := (hlgI 0 xb).2
    simp only [hrd, PlusCatalogue.readsAt, nVars_tensor_add]
    rw [h]
    try rfl
  have hbl : (bankSrc fc (wrapUnits e)).length = nVars rd := by
    rw [hbank, hnrd]; split <;> rfl
  -- the decoders
  have hrdns : ∀ ls, rd ≠ .select ls := fun ls h => by simp [hrd, PlusCatalogue.readsAt] at h
  have hDU : decoderUnits e' = D := by
    have h1 : decoderUnits rd = [] := decoderUnits_readsAt Cat ws₀ lgI hpI 0 [xb]
    show decoderUnits (CExpr.identity (S := Q.R.signature) (Cat.emptyAddr ws₀, false)) ++
      decoderUnits (CExpr.comp rd (.comp (.table I.labCl pN I.root) (.comp (.table I.labCu I.root I.leg) body))) = D
    rw [decoderUnits_comp_ns _ hrdns, h1, decoderUnits_comp_table, decoderUnits_comp_table]
    try rfl
  have hnB : nVars body = (D.map fun u => u.2 + 1).sum := hRM.2.2.1.symm
  have hlenRD : (readoutUnits fc 0 (wrapUnits tm)).length = D.length := hRM.2.2.2.1
  have hISe : (islandSitesB fc c₁ e e').1 = bankSrc fc (wrapUnits e) ++
      decSrc (readoutUnits fc 0 (wrapUnits e)) 0 D := by
    simp only [islandSitesB, islandSites_eq_decSrc, hDU]
  have hne' : nVars e' = nVars rd + nVars body := by
    simp only [he', nVars_tensor_add, nVars_comp_add]
    simp [nVars, CExpr.varKinds]
  have hlenE : (islandSitesB fc c₁ e e').1.length = nVars e' := by
    rw [hISe, List.length_append, hbl, length_decSrc, hne', hnB]
  have hRtm : readoutUnits fc 0 (wrapUnits tm) =
      ((unitsPos tm vbT oT).filter (fun q => !fc q.2.2.1)).map (fun q => (q.2.1 - vbT + 0, q.2.2)) :=
    readoutUnits_unitsPos fc tm hUtm vbT oT 0
  have hlce : oT + leafCount tm ≤ oE + leafCount e := by
    simp only [hoT, he, detachedPlusE, leafCount]; omega
  have hInTm : ∀ (p : ℕ) (z : ℕ × ℕ), ((runTgt 𝐰 tm oT)[p]?).map Prod.fst = some z →
      oT ≤ z.1 ∧ z.1 < oT + leafCount tm := by
    intro p z hz
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hz
    obtain ⟨l, hl, h1, -⟩ := mem_runTgt_leaf 𝐰 tm oT (List.mem_of_getElem? hw)
    have := leavesFrom_fst_bounds tm oT hl
    rw [← h1]; exact this
  -- the legs read backwards of the added private variables of the hole
  have hAdd : ∀ j, srcs[j]? = some none → (∃ z, (z, j) ∈ varLetters K.fillR 0 0) → oE ≤ (bwd (rk j)).1 →
      (bwd (rk j)).1 < oE + leafCount e → ∃ (p : ℕ) (x₀ : ℕ × ℕ),
        ((runTgt 𝐰 tm oT)[p]?).map Prod.fst = some (bwd (rk j)) ∧
        holeColours T code act sm X' ws' letterCup' passes' tabTurns' K.fillR y' e' oE' false p = 𝐃 x₀ ∧
        (x₀, j) ∈ varLetters K.fillR 0 0 := by
    intro j hj hjz h1 h2
    obtain ⟨hj1, hj2, cA, vbA, q, hLU, hsumA, hlenA, hqA, hrA⟩ := hBwd j hj hjz h1 h2
    have hjl' : j - vbE' < (islandSitesB fc c₁ e e').1.length := by rw [hlenE]; omega
    obtain ⟨o, ho⟩ : ∃ o, (islandSitesB fc c₁ e e').1[j - vbE']? = some o := ⟨_, List.getElem?_eq_getElem hjl'⟩
    have hs := hSrc (j - vbE') o ho
    rw [show vbE' + (j - vbE') = j by omega, hj] at hs
    have ho' : o = none := by
      cases o with
      | none => rfl
      | some w => simp at hs
    subst ho'
    rw [hISe] at ho
    have hbk : (bankSrc fc (wrapUnits e)).length ≤ j - vbE' := by
      rcases Nat.lt_or_ge (j - vbE') (bankSrc fc (wrapUnits e)).length with hlt | hge
      swap; · exact hge
      exfalso
      rw [List.getElem?_append_left hlt, hbank] at ho
      split at ho
      · cases hz : j - vbE' with
        | zero => rw [hz] at ho; simp at ho
        | succ n => rw [hz] at ho; simp at ho
      · simp at ho
    rw [List.getElem?_append_right hbk] at ho
    obtain ⟨m, qq, du, hdm, hqq, hjq, hds⟩ := decSrc_getElem?_inv _ D 0 _ _ ho
    have hmlt : m < (readoutUnits fc 0 (wrapUnits tm)).length := by
      rw [hlenRD]; exact (List.getElem?_eq_some_iff.mp hdm).1
    obtain ⟨⟨off, u⟩, hru⟩ : ∃ ru, (readoutUnits fc 0 (wrapUnits tm))[m]? = some ru :=
      ⟨_, List.getElem?_eq_getElem hmlt⟩
    have hrue : (readoutUnits fc 0 (wrapUnits e))[m]? = some (off + (nVars INCL + nVars ONE), u) := by
      rw [hRe, List.getElem?_map, hru]; try rfl
    rw [Nat.zero_add, hrue] at hds
    obtain ⟨o', rfl, ho'n, hflag⟩ : ∃ o', qq = 1 + o' ∧ o' < du.2 ∧ u.2.2.getD o' false = false := by
      cases qq with
      | zero => simp [decoderSrc] at hds
      | succ o' =>
          refine ⟨o', by omega, by omega, ?_⟩
          simp only [decoderSrc, List.getElem?_cons_succ, List.getElem?_map,
            List.getElem?_range (show o' < du.2 by omega), Option.map_some, Option.some.injEq, outPos] at hds
          split at hds
          · simp at hds
          · rename_i h; simpa using h
    -- the unit of the readout at its place
    rw [hRtm, List.getElem?_map] at hru
    obtain ⟨tq, htq, htqe⟩ := Option.map_eq_some_iff.mp hru
    simp only [Prod.mk.injEq] at htqe
    obtain ⟨hoff, rfl⟩ := htqe
    have htqf := List.mem_filter.mp (List.mem_of_getElem? htq)
    rcases hTU tq htqf.1 with ⟨hf, -⟩ | ⟨-, hin, R, oR, iR, vbR, ρR, pR, hT, hR, hq1, hq2, hrt⟩
    · simp [hf] at htqf
    have hRtq : (readoutUnits fc 0 (wrapUnits tm))[m]? = some (vbR, tq.2.2) := by
      rw [hRtm, List.getElem?_map, htq]
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]
      omega
    obtain ⟨m', hm', kd', pV, pw, pe, pa, l, p₁, p₀, oD, iD, vbD, hPos, hTa, hdu', hvb, hLG⟩ :=
      hRM.2.2.2.2 ρE R oR iR vbR ρR pR tq.2.2 hT hR
    obtain rfl : m = m' := (readoutUnits_fst_inj fc 0 _ hm' hRtq rfl).symm
    have hdu2 : du = (kd', tq.2.2.2.2.length) := Option.some.inj (hdm.symm.trans hdu')
    subst hdu2
    have ho'l : o' < tq.2.2.2.2.length := ho'n
    obtain ⟨m'', kd, x₀, hm'', hdm'', hx₀, hcl⟩ :=
      readout_holeColour_len hactOne hE' hBd hP leafL hRM hleafT hT hR ho'l
    obtain rfl : m = m'' := (readoutUnits_fst_inj fc 0 _ hm'' hRtq rfl).symm
    have hkd : kd = kd' := by have := hdm''.symm.trans hdu'; simp at this; exact this
    subst hkd
    have hin0 := hDec m kd _ hdm''
    rw [hin0, List.length_nil, Nat.add_zero] at hx₀
    -- the target letter of the tree at the output
    have hrt' := hrt o' ho'l
    rw [hflag] at hrt'
    obtain ⟨w₀, hw₀, hw₀e⟩ := Option.map_eq_some_iff.mp hrt'
    have hq' := runTgt_tgtAt hT.tgtAt oT o' w₀ hw₀
    -- the reader of the source of the added variable in the node with readers on more legs
    have hUA : UnitsOnly cA := unitsOnly_legUp hLU hUe hsumA
    have hkeys := unitsPos_legUp hLU hUe hUA vbE vbA oE
    have hfilt := filter_map_comm unitPlace (fun k => !fc k.2.1) _ _ hkeys
    have hfe : (unitsPos e vbE oE).filter (fun q => !fc q.2.2.1) = (unitsPos tm vbT oT).filter (fun q => !fc q.2.2.1) := by
      rw [hUP]
      simp [List.filter_append, hfI, hfO, hfW]
      try rfl
    have hfilt' : ((unitsPos cA vbA oE).filter (fun q => !fc q.2.2.1)).map unitPlace =
        ((unitsPos tm vbT oT).filter (fun q => !fc q.2.2.1)).map unitPlace := by
      rw [← hfe]; exact hfilt
    have hRA := readoutUnits_unitsPos fc cA hUA vbA oE 0
    -- the bank starts have the same length
    have hDA : (islandSitesB fc c₁ cA e').1 = bankSrc fc (wrapUnits cA) ++
        decSrc (readoutUnits fc 0 (wrapUnits cA)) 0 D := by
      simp only [islandSitesB, islandSites_eq_decSrc, hDU]
    have hblA : (bankSrc fc (wrapUnits cA)).length = (bankSrc fc (wrapUnits e)).length := by
      have h1 := hlenA
      rw [hDA, List.length_append, length_decSrc] at h1
      have h2 := hlenE
      rw [hISe, List.length_append, length_decSrc] at h2
      omega
    rw [hDA, List.getElem?_append_right (by omega), hblA,
      show j - vbE' - (bankSrc fc (wrapUnits e)).length = decOff D m + (1 + o') by omega,
      getElem?_decSrc _ D 0 m (1 + o') _ hdm (by omega), Nat.zero_add] at hqA
    obtain ⟨tA, htA, htAe⟩ : ∃ tA, ((unitsPos cA vbA oE).filter (fun q => !fc q.2.2.1))[m]? = some tA ∧
        unitPlace tA = unitPlace tq := by
      have := congrArg (fun L => L[m]?) hfilt'
      simp only [List.getElem?_map, htq, Option.map_some] at this
      obtain ⟨tA, h1, h2⟩ := Option.map_eq_some_iff.mp this
      exact ⟨tA, h1, h2⟩
    simp only [unitPlace, Prod.mk.injEq] at htAe
    obtain ⟨hA1, -, hA3, hA4⟩ := htAe
    have hRAm : (readoutUnits fc 0 (wrapUnits cA))[m]? = some (tA.2.1 - vbA + 0, tA.2.2) := by
      rw [hRA, List.getElem?_map, htA]; try rfl
    rw [hRAm] at hqA
    simp only [decoderSrc, List.getElem?_cons_succ, List.getElem?_map, List.getElem?_range ho'l, Option.map_some,
      Option.some.injEq] at hqA
    rw [show 1 + o' = o' + 1 by omega, List.getElem?_cons_succ, List.getElem?_map, List.getElem?_range ho'l,
      Option.map_some, Option.some.injEq] at hqA
    unfold outPos at hqA
    split at hqA
    · rename_i hflA
      simp only [Option.some.injEq] at hqA
      have htAm := (List.mem_filter.mp (List.mem_of_getElem? htA)).1
      have hrd' := unitsPos_reader_out cA hUA vbA oE tA htAm o' hflA
      have hvb := unitsPos_vb_le cA vbA oE tA htAm
      have hv : tA.2.1 + tA.2.2.2.1.count true + 1 + (tA.2.2.2.2.take o').count true = vbA + q := by omega
      rw [hv] at hrd'
      have hl := varLetters_letter_unique cA vbA oE hrA hrd'
      simp only [Prod.mk.injEq, and_true] at hl
      have hlen1 : tA.2.2.2.1.length = 1 := by rw [hA3, hin]; try rfl
      refine ⟨pR + o', x₀, ?_, hcl, ?_⟩
      · rw [hq']
        simp only [Option.map_some, Option.some.injEq]
        rw [hw₀e]
        refine Prod.ext ?_ ?_
        · simp only
          rw [hl, hlen1, hA1]
          try omega
        · simp [hbwd]
      · have hjq' : j - vbE' = (bankSrc fc (wrapUnits e)).length + (decOff D m + (1 + o')) := by omega
        rw [hbl] at hjq'
        have hjj : j = vbE' + nVars rd + decOff D m + 1 + o' := by omega
        rw [hjj]
        exact hx₀
    · simp at hqA
  have hBwdTm : ∀ j, srcs[j]? = some none → (∃ z, (z, j) ∈ varLetters K.fillR 0 0) → oE ≤ (bwd (rk j)).1 →
      (bwd (rk j)).1 < oE + leafCount e → oT ≤ (bwd (rk j)).1 ∧ (bwd (rk j)).1 < oT + leafCount tm := by
    intro j hj hjz h1 h2
    obtain ⟨p, x₀, hp, -, -⟩ := hAdd j hj hjz h1 h2
    exact hInTm p _ hp
  -- the equality tensors read nothing
  have hnoW : ∀ (k : Fin Q.R.signature.coupons) (u v : Word) (vb o : ℕ),
      varLetters (Cat.wrapOcc ws₀ lgO k u v) vb o = [] := by
    intro k u v vb o
    refine List.eq_nil_iff_forall_not_mem.mpr fun ⟨z, w⟩ hz => ?_
    obtain ⟨q, hq, hc⟩ := varLetters_unitsPos _ (unitsOnly_wrapOcc Cat ws₀ lgO hloO k u v) vb o z w hz
    rw [unitsPos_wrapOcc Cat ws₀ hpO, List.mem_singleton] at hq
    subst hq
    have hf : ∀ (off o' : ℕ) (w' : Word), (chainFlags (Cat.readsAt ws₀ lgO off w')).getD o' false = false := by
      intro off o' w'
      cases ha : w'[o']? with
      | none =>
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by
            rw [length_chainFlags_readsAt]; exact (List.getElem?_eq_none_iff.mp ha))]
          try rfl
      | some a => rw [chainFlags_readsAt_get Cat ws₀ lgO w' off o' a ha, hrdO]
    rcases hc with ⟨o', h1, -⟩ | ⟨o', h1, -⟩
    · rw [hf] at h1; cases h1
    · rw [hf] at h1; cases h1
  have hlcI : oE + leafCount INCL ≤ oT := by simp only [hoT]; omega
  -- the readers of the hole
  have hRd : ∀ (x : ℕ × ℕ) (v : ℕ), (x, v) ∈ varLetters K.fillL 0 0 → oE ≤ x.1 → x.1 < oE + leafCount e →
      (x, v) ∈ varLetters INCL vbE oE ∨ (x, v) ∈ varLetters tm vbT oT := fun x v hv h1 h2 =>
    varLetters_detachedPlusE Cat ws₀ s INCL ONE tm TWO Ys (hnoW kone [] [aF]) (hnoW ktwo [aT, aF] []) vbE oE x v
      (varLetters_local hE.posAt x v hv h1 h2)
  -- the letters outside the inclusion and the tree have every letter as corresponding start
  have hframe : ∀ x : ℕ × ℕ, oE + leafCount INCL ≤ x.1 → x.1 < oE + leafCount e →
      ¬ (oE + leafCount INCL + 1 + leafCount ONE ≤ x.1 ∧ x.1 < oE + leafCount INCL + 1 + leafCount ONE + leafCount tm) →
      ∀ x', SC x x' := by
    intro x h1 h2 h3 x'
    refine addedStartCorr_of_free K srcs bwd rk (fun v hv => ?_) (fun j hj hjz hx => ?_) x'
    · rcases hRd x v hv (by omega) h2 with h | h
      · have := varLetters_bounds_gen _ _ _ _ _ h; omega
      · have := varLetters_bounds_gen _ _ _ _ _ h; exact h3 ⟨by omega, by omega⟩
    · have := hBwdTm j hj hjz (by rw [← hx]; omega) (by rw [← hx]; exact h2)
      rw [← hx] at this
      exact h3 ⟨this.1, this.2⟩
  -- the tree: readers at the outputs of listed readouts, and the legs read backwards
  have hTm : ∀ x : ℕ × ℕ, oE + leafCount INCL + 1 + leafCount ONE ≤ x.1 →
      x.1 < oE + leafCount INCL + 1 + leafCount ONE + leafCount tm → ¬ (∀ x', SC x x') →
      ∃ p, ((runTgt 𝐰 tm (oE + leafCount INCL + 1 + leafCount ONE))[p]?).map Prod.fst = some x ∧
        ∃ x', SC x x' ∧ holeColours T code act sm X' ws' letterCup' passes' tabTurns' K.fillR y' e' oE' false p =
          𝐃 x' := by
    intro x h1 h2 hn
    by_cases hr : ∃ v, (x, v) ∈ varLetters K.fillL 0 0
    · obtain ⟨v, hv⟩ := hr
      rcases hRd x v hv (by omega) (by omega) with hI | hT'
      · have := varLetters_bounds_gen _ _ _ _ _ hI; omega
      obtain ⟨q, hq, hcase⟩ := varLetters_unitsPos tm hUtm vbT oT x v hT'
      rcases hTU q hq with ⟨-, hf1, hf2⟩ | ⟨-, hin, R, oR, iR, vbR, ρR, pR, hT, hR, hq1, hq2, hrt⟩
      · rcases hcase with ⟨o', hfl, -⟩ | ⟨o', hfl, -⟩
        · obtain ⟨-, hg⟩ := mem_of_getD_true hfl
          cases hf1 true (List.mem_of_getElem? hg)
        · obtain ⟨-, hg⟩ := mem_of_getD_true hfl
          cases hf2 true (List.mem_of_getElem? hg)
      rcases hcase with ⟨o', hfl, -, -⟩ | ⟨o', hfl, hxe, hve⟩
      · rw [hin] at hfl; cases o' <;> simp at hfl
      have ho' : o' < q.2.2.2.2.length := (mem_of_getD_true hfl).1
      obtain ⟨m, kd, x₀, hm, hdm, hx₀, hcl⟩ := readout_holeColour_len hactOne hE' hBd hP leafL hRM hleafT hT hR ho'
      rw [hDec m kd _ hdm, List.length_nil, Nat.add_zero] at hx₀
      have hrt' := hrt o' ho'
      rw [hfl] at hrt'
      obtain ⟨w₀, hw₀, hw₀e⟩ := Option.map_eq_some_iff.mp hrt'
      have hq' := runTgt_tgtAt hT.tgtAt oT o' w₀ hw₀
      have hlen1 : q.2.2.2.1.length = 1 := by rw [hin]; try rfl
      have hcnt : q.2.2.2.1.count true = 0 := by rw [hin]; try rfl
      refine ⟨pR + o', ?_, x₀, ?_, hcl⟩
      · rw [hq']
        simp only [Option.map_some, Option.some.injEq]
        rw [hw₀e, hxe, hlen1]
        refine Prod.ext ?_ ?_
        · simp only
          try omega
        · simp
      · refine addedStartCorr_of_reader K srcs bwd rk hbwd (by rw [hxe]; simp) (fun v' hv' => ?_)
        obtain rfl := varLetters_unique K.fillL 0 0 hv hv'
        -- the private source of the reader
        have hR' : (readoutUnits fc 0 (wrapUnits e))[m]? = some (vbR + (nVars INCL + nVars ONE), q.2.2) := by
          rw [hRe, List.getElem?_map, hm]; try rfl
        have hsite : (islandSitesB fc c₁ e e').1[(bankSrc fc (wrapUnits e)).length + (decOff D m + (1 + o'))]? =
            some (some (vbR + (nVars INCL + nVars ONE) + 1 + (q.2.2.2.2.take o').count true)) := by
          rw [hISe, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
            getElem?_decSrc _ D 0 m (1 + o') _ hdm (by omega), Nat.zero_add, hR']
          rw [show 1 + o' = o' + 1 by omega]
          simp only [decoderSrc, List.getElem?_cons_succ, List.getElem?_map, List.getElem?_range ho', Option.map_some,
            outPos, hfl, ↓reduceIte, hcnt, Nat.add_zero]
        have hsJ := hSrc _ _ hsite
        simp only [Option.map_some] at hsJ
        have hvv : vbR + (nVars INCL + nVars ONE) + 1 + (q.2.2.2.2.take o').count true + vbE = v := by
          rw [hve, hq2, hcnt]; simp only [hvbT]; omega
        rw [hvv] at hsJ
        rw [privVarOf_eq_of_unique hsJ (fun i hi => hSep i _ v hi hsJ)]
        have hjj : vbE' + ((bankSrc fc (wrapUnits e)).length + (decOff D m + (1 + o'))) =
            vbE' + nVars rd + decOff D m + 1 + o' := by rw [hbl]; omega
        rw [hjj]
        exact hx₀
    · by_cases hb : ∃ j, srcs[j]? = some none ∧ (∃ z, (z, j) ∈ varLetters K.fillR 0 0) ∧ x = bwd (rk j)
      · obtain ⟨j, hj, hjz, rfl⟩ := hb
        obtain ⟨p, x₀, hp, hcl, hx₀⟩ := hAdd j hj hjz (by omega) (by omega)
        refine ⟨p, hp, x₀, ?_, hcl⟩
        have hx2 : bwd (rk j) = ((bwd (rk j)).1, 0) := Prod.ext rfl (hbwd _)
        rw [hx2]
        refine addedStartCorr_of_zero K srcs bwd rk fun j' hj' hjz' he => ?_
        rw [← hx2] at he
        rw [← hInj j j' hj hj' hjz hjz' he]
        exact hx₀
      · exact absurd (fun x' => addedStartCorr_of_free K srcs bwd rk (fun v hv => hr ⟨v, hv⟩)
          (fun j hj hjz hx => hb ⟨j, hj, hjz, hx⟩) x') hn
  -- the source of the second hole
  have hrd2 : ∀ o a, a ∈ [xb] → PaintLegOne ws' (lgI o a) := fun o a ha => by
    simp only [List.mem_singleton] at ha; subst ha; exact hlgI2 o
  have hsrc0 : holeBnd ws' e' oE' true 0 = some (oE' + 1, 0) := by
    simp only [he', holeBnd, runSrc, lettersAt, hemp', List.length_nil, List.range_zero, List.map_nil,
      List.nil_append]
    have := runSrc_readsAt_one Cat ws₀ ws' lgI [xb] 0 (oE' + leafCount (CExpr.identity (S := Q.R.signature)
      (Cat.emptyAddr ws₀, false))) hrd2 0 xb rfl
    simpa [leafCount] using this
  have hl1 : ∀ o₁, (runSrc ws' rd o₁).length = 1 := fun o₁ => by
    have := length_runSrc_readsAt_one Cat ws₀ ws' lgI (by rw [hemp']; try rfl) [xb] 0 o₁ hrd2
    simpa using this
  have hsrcN : ∀ j, 1 ≤ j → holeBnd ws' e' oE' true j = none := by
    intro j hj
    simp only [he', holeBnd, runSrc, lettersAt, hemp', List.length_nil, List.range_zero, List.map_nil,
      List.nil_append]
    rw [List.getElem?_eq_none (by rw [hl1]; omega)]
    try rfl
  have hcorr0 : holeCorr T code act X' ws' ρE e' vbE' y' true 0 = 1 := by
    rw [holeCorr_true]
    simp only [he', srcMoves, inLen, hemp', List.length_nil, lt_self_iff_false, ↓reduceIte, Nat.sub_zero]
    exact movesPerm_srcMoves_occFree T code act _ _ X' ws' hactOne _ (occFree_readsAt_one Cat ws₀ lgI [xb] 0
      hrd2) _ _ y' 0
  have hS : ∀ j, holeColoursSrc T code act sm X' ws' letterCup' passes' tabTurns' K.fillR y' e' oE' ρE vbE' j =
      if j = 0 then 𝐃 (oE' + 1, 0) else SiteColour.bot := by
    intro j
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp only [holeColoursSrc, hsrc0, hcorr0, inv_one, SiteColour.push_one, ↓reduceIte]
    · simp only [holeColoursSrc, hsrcN j hj, if_neg (by omega : j ≠ 0)]
  have hzero : ∀ p : ℕ, oE ≤ p → p < oT → ∀ x', SC (p, 0) x' := fun p hp1 hp2 x' =>
    addedStartCorr_of_zero K srcs bwd rk fun j hj hjz he => by
      have h0 : (bwd (rk j)).1 = p := by rw [← he]
      have := hBwdTm j hj hjz (by omega) (by omega)
      omega
  have hM1 : ∀ j, movesPerm (srcMoves T code act (inPC T X 𝐰) (outPC T X 𝐰) X 𝐰 ρE rd vbE y j) = 1 := fun j =>
    movesPerm_srcMoves_occFree T code act _ _ X 𝐰 hactOne _ (occFree_readsAt_one Cat ws₀ lgI [xb] 0
      (fun o a ha => hlgI1 o a (by simp at ha <;> tauto))) ρE vbE y j
  have hl1 : ∀ o a, (a = xb ∨ a = aT ∨ a = aF) → leafCount (lgI o a) = 1 := fun o a ha => by
    rcases hlgI1 o a ha with ⟨c, hc⟩ | ⟨c, hc⟩ | ⟨w, hc, -⟩ <;> rw [hc] <;> rfl
  have hlI : leafCount INCL = 6 := by
    simp only [hINCL, PlusCatalogue.wrapOcc, leafCount, PlusCatalogue.readsAt, List.length_singleton,
      hl1 0 xb (Or.inl rfl), hl1 1 aT (Or.inr (Or.inl rfl)), hl1 (1 + 1) aF (Or.inr (Or.inr rfl))]
  have hinclP : PaintOK T code act (inPC T X 𝐰) (outPC T X 𝐰) X 𝐰 (plusPasses 𝐰) y
      (fun x C => C = SiteColour.bot ∨ ∃ x', SC x x' ∧ C = 𝐃 x') ρE INCL vbE oE
      (holeColoursSrc T code act sm X' ws' letterCup' passes' tabTurns' K.fillR y' e' oE' ρE vbE')
      (fun _ => SiteColour.bot) := by
    refine paintOK_wrapOcc_good (Good := fun x C => C = SiteColour.bot ∨ ∃ x', SC x x' ∧ C = 𝐃 x')
      (T := T) (code := code) (act := act) (inProgram := inPC T X 𝐰) (outP := outPC T X 𝐰) (X := X)
      (passes := plusPasses 𝐰) (y := y) Cat ws₀ lgI hemp (fun _ => Or.inl rfl) kincl [xb] [aT, aF]
      (fun o a ha => hlgI1 o a (by simp at ha <;> tauto)) (fun o a ha => hlgI1 o a (by simp at ha <;> tauto))
      ρE vbE oE _ _ ?_ ?_ ?_ ?_
    · intro j a ha
      obtain ⟨rfl, rfl⟩ : j = 0 ∧ xb = a := by
        cases j with
        | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at ha; exact ⟨rfl, ha⟩
        | succ j => simp at ha
      rw [hM1, SiteColour.push_one, hS, if_pos rfl]
      refine ⟨Or.inr ⟨_, hzero oE le_rfl (by omega) _, rfl⟩, fun hrl => ?_⟩
      have hb' : ∃ b, lgI 0 xb = .read b := by
        rcases hrl with ⟨b, hb⟩ | ⟨b, hb⟩
        · exact ⟨b, hb⟩
        · rcases hbankL with ⟨b', hb'⟩ | ⟨w, hw⟩
          · rw [hb'] at hb; cases hb
          · rw [hw] at hb; cases hb
      obtain ⟨b, hb⟩ := hb'
      have hlG : (oE' + 1, CExpr.read b) ∈ leavesFrom K.fillR 0 := by
        refine leavesFrom_posAt hE'.posAt _ ?_
        simp [he', hrd, leavesFrom, leafCount, PlusCatalogue.readsAt, hb]
      have hch : LetterChainS sm X' ws' letterCup' passes' tabTurns' K.fillR (oE' + 1, 1)
          [(some (.read (oE' + 1)), true)] (oE' + 1, 0) := ⟨_, ⟨⟨b, Or.inl hlG⟩, rfl, rfl⟩, rfl⟩
      have hD : 𝐃 (oE' + 1, 0) = 𝐃 (oE' + 1, 1) := by
        rw [privColour_chain hch]
        simp [chainTransportS, stepPerm, stepMoves, movesPerm, SiteColour.push_one]
      refine Or.inr ⟨(oE' + 1, 1), ?_, hD⟩
      refine addedStartCorr_of_reader K srcs bwd rk hbwd (by simp) (fun v hv => ?_)
      have hloc := varLetters_local hE.posAt _ v hv (by simp) (by simp only [he, detachedPlusE, leafCount]; omega)
      have hflag : (chainFlags rd).getD 0 false = true := by rw [hflI, hb]; try rfl
      have hmem : (oE, vbE, (kincl, chainFlags rd, chainFlags (Cat.readsAt ws₀ lgI 1 [aT, aF]))) ∈
          unitsPos e vbE oE := by rw [hUP]; exact List.mem_cons_self
      have hr0 := unitsPos_reader_in e hUe vbE oE _ hmem 0 hflag
      simp only [List.take_zero, List.count_nil, Nat.add_zero] at hr0
      rw [varLetters_unique e vbE oE hloc hr0]
      have hs0 : (islandSitesB fc c₁ e e').1[0]? = some (some 0) := by
        rw [hISe, hbank, hb]; try rfl
      have hsJ := hSrc 0 _ hs0
      simp only [Option.map_some, Nat.zero_add, Nat.add_zero] at hsJ
      rw [privVarOf_eq_of_unique hsJ (fun i hi => hSep i _ vbE hi hsJ)]
      refine hH.varLetters_fillR _ ?_
      simp [he', hrd, varLetters, PlusCatalogue.readsAt, hb, nVars, CExpr.varKinds, leafCount]
    · intro p hp
      rw [hM1, SiteColour.push_one, hS]
      split
      · rename_i h0
        subst h0
        exact Or.inr ⟨_, hzero _ (by omega) (by simp only [hoT, hlI, List.length_singleton]; omega) _, rfl⟩
      · exact Or.inl rfl
    · intro p hp
      exact Or.inl (SiteColour.push_bot _)
    · intro j a ha
      exact ⟨Or.inl rfl, fun _ => Or.inl rfl⟩
  exact hsegS_detached_hole Cat hlo hM hactOne SC s I fc c₁ stripL hH hinclP
    (fun ρ' vb' o' S' Tg' hS' hT' => paintOK_wrapOcc_pal Cat ws₀ hactOne lgO hemp (Or.inl rfl) kone [] [aF]
      (fun o a ha => hpoO o a (by simp at ha <;> tauto)) (fun o a ha => hpoO o a (by simp at ha <;> tauto)) ρ' vb' o' S' Tg' hS' hT')
    (fun ρ' vb' o' S' Tg' hS' hT' => paintOK_wrapOcc_pal Cat ws₀ hactOne lgO hemp (Or.inl rfl) ktwo [aT, aF] []
      (fun o a ha => hpoO o a (by simp at ha <;> tauto)) (fun o a ha => hpoO o a (by simp at ha <;> tauto)) ρ' vb' o' S' Tg' hS' hT')
    htmP hframe hTm hok hcp hcolT hcolF hemp hYs htwoS htwoT htmT hcol hemp' hSP hval hbody hDp hDl hSl hplace htypB
    hstripT

end Hole

end SymPlGH.Paper.Section14Record
