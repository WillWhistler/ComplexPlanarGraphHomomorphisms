module

public import SymPlGH.Paper.Section14PlusDiscNodeStepRotMap
public import SymPlGH.Paper.Section14PlusDiscFamilyAdjNode
public import SymPlGH.Paper.Section14PlusDiscFamilySurfCore

/-!
# The step of a map of a rotated form at the actual disc (Section 14.10, Lemma 14.47)

The disc of the node `.rotMap tR tL j k` is `rotDisc′`, the pairing of the wraps around the disc `dJ` of the map `j` of
the form. After the cups placed later, it is a disc `G` with cups placed strictly inside its front, inside cups placed
at the ends (`DiscInsE.inner`); a cup strictly inside the front of a pairing passes into the paired disc
(`DiscInnerE.pair`), so `G` is the pairing of an actual disc `Gf`. The invariant of `j` gives the simulation of `x_J`
by the moved disc of `j` inside `Gf` and the half of the ports at `G` (`rotSync_at_node_adj`); with the half of the sides
and the seams, the simulation of the expansion of the node by `G` follows (`NodeSimS.rotHalves`), and it carries over
to the disc with the cups at the ends (`EndWrap.nodeSimS_at`): `Record.nodeInvDisc_rotMap_sync`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}
  {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {cands : Bool → List Letter}
  {ext : ExtLetterEs} {g : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)}
  {extCov : ℕ → ℕ → List ℕ → ℕ × ℕ → Prop}
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H} {d : ℕ}
  {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms} {U : ℕ × ℕ → Prop}
  {yT yD : List (Fin d)} {Δr : Disc Letter (Section14Composite.Piece P)}
  {oR oL : Option (Section14Composite.RotSide P)} {ss : List (Option (Section14Composite.RotSide P) × Option (Section14Composite.RotSide P))}
  {c₁ c₂ : List Item} {dJ : Disc Letter (Section14Composite.Piece P)} {Gs : CExpr P.R.signature}
  {Lw : List (ℕ × Bool)}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐊" => plusKinds Cat r.program
local notation "𝐅" δ:arg => flatten Cat r.program (Disc.term 𝐊 δ)
local notation "𝐜𝐓" => Record.plusD Cat K r
local notation "𝐜𝐃" => flatten Cat r.program (Disc.term (plusKinds Cat r.program) Δr)
local notation "𝐢" => inPC T P.X 𝐖
local notation "𝐨" => outPC T P.X 𝐖
local notation "𝐥𝐦" => Record.letterMapD' Cat K r leg cands ext g 𝐜𝐃
local notation "𝐄" => (Record.letterEs' Cat K r leg cands ext r.rootNode 0).1
local notation "𝐱" => Record.xAt Cat K r j
local notation "𝐩𝐬" => Cat.ports r.program c₁
local notation "𝐫𝐬" => Cat.ports r.program c₂
local notation "𝐐" => Cat.idPorts r.program (dualPorts 𝐩𝐬)
local notation "𝐏" => Cat.idPorts r.program 𝐩𝐬
local notation "𝐒" => Cat.idPorts r.program Lw
local notation "𝐔" => Cat.cupPorts r.program (dualPorts 𝐩𝐬)
local notation "𝐀" => CExpr.tensor 𝐒 𝐔
local notation "𝐁" => CExpr.tensor Gs 𝐏
local notation "𝐂" => CExpr.tensor 𝐐 (.tensor 𝐱 𝐏)
local notation "𝐙" => CExpr.tensor (Cat.capPorts r.program 𝐩𝐬) (Cat.idPorts r.program (𝐫𝐬 ++ 𝐩𝐬))
local notation "𝐓" => Cat.rotMapE r.program 𝐱 Gs Lw 𝐩𝐬 𝐫𝐬
local notation "𝐪𝐬" => Section14Composite.leafPorts Cat r.program (Cat.pws r.program 𝐩𝐬)
local notation "𝐌₀" => rotMidDisc Cat r.program oR oL ss (rotPorts Cat r.program c₁) dJ
local notation "𝐌" => 𝐅 𝐌₀
local notation "𝐉" => 𝐅 dJ
local notation "𝐍" => (portLens 𝐖 (Cat.ports r.program c₁)).sum
local notation "𝐛" => rotPorts Cat r.program c₁
local notation "𝐘" => WordNode.dualWord (Cat.pws r.program 𝐩𝐬)
local notation "𝐩" => (⟨.pairing, Cat.capPorts r.program 𝐪𝐬, 𝐘 ++ Cat.pws r.program 𝐩𝐬, []⟩ : Section14Composite.Piece P)
local notation "𝐝₀" => rotDisc' Cat r.program oR oL ss c₁ c₂ dJ
local notation "𝐮" => inclPre oR ++ inclPre oL ++ seamInnerSteps ss 𝐛.length
local notation "𝐩𝐉" => [Step.compR, Step.compR, Step.compL, Step.tens_r, Step.tens_l]
/-- The leaf of the map of the form inside the expansion of the node at the leaf `o`. -/
local notation "𝐨𝐉" => o + leafCount 𝐀 + leafCount 𝐁 + leafCount 𝐐
local notation "𝐄₀" => (Record.letterEs' Cat K r leg cands ext i o).1
local notation "𝐤" => (Record.letterEs' Cat K r leg cands ext j 𝐨𝐉).1
local notation "𝐑𝐄" => rotPortEntries Cat r.program oR oL ss (dualPorts 𝐩𝐬) 𝐩𝐬 𝐫𝐬 (o + leafCount 𝐒)
  (o + leafCount 𝐀 + leafCount Gs) (o + leafCount 𝐀 + leafCount 𝐁)
  (o + leafCount 𝐀 + leafCount 𝐁 + leafCount 𝐐 + leafCount 𝐱) (o + leafCount 𝐀 + leafCount 𝐁 + leafCount 𝐂)
  (o + leafCount 𝐀 + leafCount 𝐁 + leafCount 𝐂 + leafCount (Cat.capPorts r.program 𝐩𝐬))
/-- The written-out actual disc before the final pairing, with its pairing. -/
local notation "𝐃" Gf:arg R':arg => CExpr.comp (𝐅 Gf) (.tensor (Cat.idPorts r.program [])
  (.tensor (Cat.capPorts r.program 𝐪𝐬) (Cat.idPorts r.program (Section14Composite.leafPorts Cat r.program R'))))

/-- **The step of a map of a rotated form at the actual disc** `.rotMap tR tL j k`: its expansion is the rotation
`Cat.rotMapE (x_J) G_s L P R` of the expansion of the map `j` of the form, its disc is `rotDisc′` around the disc `dJ`
of `j`. From the invariant of `j` at its place in the expansion and the agreement of the node with its disc before any
cup (`hnode`), the facts of the final text (validity and parts of the disc of the root, cover and apartness of its
entries, the reads of the rotations, typing and words) and of the node (validity of its disc, its entries of the ports
and of `j`, the width of the target of `x_J`), and at each place of the actual pairing of `Gf` in the disc of the root
(`hplace`): the labels of the inserted prefix and the two images of the letters of the sides at the cup letters, and
the half of the sides and the seams given the simulation of `x_J` by the moved disc of `j`. -/
theorem Record.nodeInvDisc_rotMap_sync {i o j : ℕ}
    (hx : Record.xAt Cat K r i = 𝐓)
    (hΔ : (Record.partsAt' Cat leg cands K r i).disc = some 𝐝₀)
    (hj : (Record.partsAt' Cat leg cands K r j).disc = some dJ)
    (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (hvr : Δr.Valid 𝐊) (hdr : PartsDen Cat r.program (Δr.term 𝐊))
    (hext : ∀ b oT tag args x y, g b oT tag args x = some y → extCov oT tag args x)
    (hap : 𝐄.Pairwise (CoverApart extCov))
    (hg : ∀ b o p u v, g b o rotOneTag [p,u,v] (o,p) = some (b+u,v))
    (hcT : LetTyped P.X 𝐖 𝐜𝐓) (hW : Cat.WordsListed r.program) (hc : LetTyped P.X 𝐖 𝐜𝐃)
    (hq : ∀ q ∈ rotPorts Cat r.program c₁, q.1 < Cat.n1 r.program)
    (hv : 𝐝₀.Valid 𝐊)
    (hsub : ∀ e ∈ 𝐑𝐄, e ∈ 𝐄₀)
    (hpre : ∀ e ∈ prefL (rotInnerPath oR oL ss 𝐛.length) 𝐤, e ∈ 𝐄₀)
    (hmT : (runTgt 𝐖 𝐱 𝐨𝐉).length = (dJ.front 𝐊).length)
    (hnode : (runTgt 𝐖 𝐓 o).length ≤ (𝐝₀.front 𝐊).length ∧
      inLettersC P.X 𝐖 𝐓 = inLettersC P.X 𝐖 (𝐅 𝐝₀) ∧ 𝐨 𝐓 = 𝐨 (𝐅 𝐝₀))
    (hocc : Occless Gs) (hin : (runSrc 𝐖 Gs (o + leafCount 𝐀)).length = (runTgt 𝐖 𝐒 o).length + 𝐍)
    (hout : (runTgt 𝐖 Gs (o + leafCount 𝐀)).length = 𝐍 + (runSrc 𝐖 𝐱 𝐨𝐉).length)
    (hplace : ∀ (path : List Step) (Gf : Disc Letter (Section14Composite.Piece P)) (R' : Word)
      (EG : List LetterEntry) (σ' : ℕ → ℕ) (iD vbD : ℕ) (lD : H),
      DiscInnerE 𝐊 isDiscL splitAtL cutAtL 𝐝₀ 𝐄₀ (.pairing Gf [] 𝐘 R' 𝐩) EG σ' →
      FamDiscAt Δr path (.pairing Gf [] 𝐘 R' 𝐩) → (∀ e ∈ EG, UnderE path e 𝐄) →
      PosAtL 𝐨 1 𝐜𝐃 (𝐃 Gf R') (compressedBase 𝐜𝐃 path 0) iD vbD lD →
      RotTopLabels code 𝐌.varKinds yD vbD (nVars 𝐌 - nVars 𝐉) ∧
      (∀ j' x, j' < 𝐍 → ((runSrc 𝐖 Gs (o + leafCount 𝐀)).map Prod.fst)[(runTgt 𝐖 𝐒 o).length + j']? = some x →
        U x → 𝐥𝐦 x = rotCupImage Cat r.program oR oL ss dJ c₁ c₂ (compressedBase 𝐜𝐃 path 0) j') ∧
      (∀ j' < 𝐍, ∀ x, ((runTgt 𝐖 Gs (o + leafCount 𝐀)).map Prod.fst)[j']? = some x → U x →
        𝐥𝐦 x = rotCupImage Cat r.program oR oL ss dJ c₁ c₂ (compressedBase 𝐜𝐃 path 0) j'))
    (hsides : ∀ (path : List Step) (Gf : Disc Letter (Section14Composite.Piece P)) (R' : Word)
      (EG : List LetterEntry) (σ' : ℕ → ℕ) (iD vbD iT vbT : ℕ)
      (lT : H) (pF : List Step) (FJ : Disc Letter (Section14Composite.Piece P)) (τ : ℕ → ℕ) (iA : ℕ),
      DiscInnerE 𝐊 isDiscL splitAtL cutAtL 𝐝₀ 𝐄₀ (.pairing Gf [] 𝐘 R' 𝐩) EG σ' →
      FamDiscAt Δr path (.pairing Gf [] 𝐘 R' 𝐩) → (∀ e ∈ EG, UnderE path e 𝐄) →
      PosAtL 𝐨 1 𝐜𝐃 (𝐃 Gf R') (compressedBase 𝐜𝐃 path 0) iD vbD lT →
      PosAtL 𝐨 1 𝐜𝐓 𝐓 o iT vbT lT →
      FrontSync 𝐊 𝐌₀ (rotMidPath oR oL ss 𝐛) dJ 𝐍 Gf pF FJ → DiscInsAt 𝐊 dJ FJ τ →
      PosAtL 𝐨 1 𝐜𝐃 (𝐅 (adjL Cat oR oL (adjR Cat oR oL FJ))) (compressedBase 𝐌 𝐮 (compressedBase 𝐜𝐃 path 0)) iA
        (wireBaseV 𝐌 𝐮 vbD) (permLift (𝐨 𝐏) lT) →
      NodeSimS T code act 𝐢 𝐨 P.X 𝐖 (plusPasses 𝐖) 𝐥𝐦 U 𝐜𝐓 𝐜𝐃 yT yD τ 𝐱 (𝐅 FJ) 𝐨𝐉
        (compressedBase (𝐅 Gf) pF (compressedBase 𝐜𝐃 path 0)) (vbT + nVars 𝐀 + nVars 𝐁 + nVars 𝐐)
        (wireBaseV 𝐌 (rotMidPath oR oL ss 𝐛) vbD) (permLift (𝐨 𝐏) lT) (permLift (𝐨 𝐏) lT) →
      RotSidesHalf T code act 𝐢 𝐨 P.X 𝐖 (plusPasses 𝐖) 𝐥𝐦 U 𝐜𝐓 𝐜𝐃 yT yD 𝐒 𝐔 Gs 𝐏 𝐐 𝐱 𝐏 𝐙 (𝐃 Gf R') o vbT
        (compressedBase 𝐜𝐃 path 0) vbD lT lT)
    (hInv : Record.NodeInvDisc Cat K r leg cands ext g T code act 𝐢 𝐨 P.X (plusPasses 𝐖) U yT yD Δr j
      (Record.childOff Cat K r i 𝐩𝐉 o)) :
    Record.NodeInvDisc Cat K r leg cands ext g T code act 𝐢 𝐨 P.X (plusPasses 𝐖) U yT yD Δr i o := by
  have hoJ : Record.childOff Cat K r i 𝐩𝐉 o = 𝐨𝐉 := by
    simp [Record.childOff, hx, PlusCatalogue.rotMapE, compressedBase]
  rw [hoJ] at hInv
  intro iT vbT lT hT Pth F σ E' hlink iD vbD lD hD hl
  subst hl
  have hlink' := hlink
  obtain ⟨Δ, hΔ', hfam, hins, hEs⟩ := hlink'
  rw [hΔ] at hΔ'
  cases hΔ'
  obtain ⟨G, EG, Wp, s, τ, hwr, hinner, hστ, hunder⟩ := DiscInsE.inner hins
  obtain ⟨Gf, R', Ea', rfl, -, -⟩ := DiscInnerE.pair (Ea := []) hv (by simp) hinner
  have hvF := hfam.valid hvr
  have hdF := hfam.partsDen hdr
  have hF := famDiscAt_compressedSub (Cat := Cat) (r := r) hfam
  have hbaseG : compressedBase 𝐜𝐃 (Pth ++ Wp) 0 =
      compressedBase (𝐅 F) Wp (compressedBase 𝐜𝐃 Pth 0) :=
    compressedBase_append_of _ _ _ _ _ hF
  obtain ⟨iG, hG⟩ := EndWrap.posAtL_atV code hact hone hσ hwr hvF hdF _ _ _ _ hD
  rw [← hbaseG] at hG
  have hGD : 𝐅 (Disc.pairing Gf [] 𝐘 R' 𝐩) = 𝐃 Gf R' := rfl
  rw [hGD] at hG
  have hf : FamDiscAt Δr (Pth ++ Wp) (.pairing Gf [] 𝐘 R' 𝐩) := hfam.trans' hwr.fam
  have hL : ∀ e ∈ EG, UnderE (Pth ++ Wp) e 𝐄 := fun e he => (hunder e he).trans hEs
  have hT' := hT
  rw [hx] at hT'
  obtain ⟨hlab, hG₁, hG₂⟩ := hplace (Pth ++ Wp) Gf R' EG τ iG vbD lT hinner hf hL hG
  obtain ⟨pF, FJ, τJ, hs, hiJ, ⟨iA, hA⟩, hJ, hports⟩ := rotSync_at_node_adj (P := P) (Cat := Cat) (T := T)
    (code := code) (act := act) (yT := yT) (yD := yD) (iD := iG) (vbD := vbD) (l := lT) (oR := oR) (oL := oL)
    (ss := ss) (c₁ := c₁) (c₂ := c₂) (dJ := dJ) (Gf := Gf) (Δ := Δr) (G := Gs) (j := j) (i := iT) (vb := vbT)
    (o := o) (Lw := Lw) (U := U) (σ := τ) (path := Pth ++ Wp) (R' := R') (K := K) (r := r) (leg := leg)
    (cands := cands) (ext := ext) (extCov := extCov) (g := g) (E₀ := 𝐄₀) (E := EG)
    hinner hf hL hv hvr hdr hext hap hg hsub hj hpre hInv hT' hG hmT hcT hact hone hσ hW hc hq hlab
    hocc hin hout hG₁ hG₂
  have hS := hsides (Pth ++ Wp) Gf R' EG τ iG vbD iT vbT lT pF FJ τJ iA hinner hf hL hG hT' hs hiJ hA hJ
  have hrot := NodeSimS.rotHalves hJ hS hports
  rw [← hGD] at hrot
  have hwrap := EndWrap.nodeSimS_at hact hone hσ hwr hvF hdF (compressedBase 𝐜𝐃 Pth 0)
    (by rw [← hbaseG]; exact hrot)
  obtain ⟨hlen, hin', hout'⟩ := hnode
  have hbF := BendsListed.of_targets Cat (t := F.term 𝐊) (fun x hx => (hdF.1 x hx).2.2)
  have hag := hins.toAt.forget.agree (code := code) hact hone hσ hbF
  rw [hx]
  refine ⟨?_, hin'.trans hag.input, hout'.trans hag.output⟩
  refine hwrap.congr_σ_lt fun k hk => ?_
  exact (hστ k (by unfold PlusCatalogue.rotMapE at hlen; omega)).symm

end SymPlGH.Paper.Section14Record
