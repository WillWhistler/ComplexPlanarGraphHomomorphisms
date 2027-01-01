module

public import SymPlGH.Paper.Section14PlusDiscFamilyEntPair
public import SymPlGH.Paper.Section14PlusDiscNodeStepRotMapSync

/-! # Typed entries at a rotation, allowing further wraps around its disc -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}
  {cands : Bool → List Letter}
  {ext : ExtLetterEs} {g : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)}
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H} {U : ℕ × ℕ → Prop}
  {Δr : Disc Letter (Section14Composite.Piece P)} {oR oL : Option (Section14Composite.RotSide P)}
  {ss : List (Option (Section14Composite.RotSide P) × Option (Section14Composite.RotSide P))}
  {cJ cR cL cLt cRt : List Item × List Item} {dJ : Disc Letter (Section14Composite.Piece P)}
  {xR xL : CExpr P.R.signature} {o : ℕ} {l : H}

  {Gf FJ : Disc Letter (Section14Composite.Piece P)} {E₀ E : List LetterEntry}
  {d : ℕ} {act : H → RT.Perms → RT.Perms} {i tR tL j k iD vbD iA vA iT vbT : ℕ}
  {σ : ℕ → ℕ} {R' : Word} {path : List Step} {dimE : ℕ → ℕ}
  {extCov : ℕ → ℕ → List ℕ → ℕ × ℕ → Prop}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐊" => plusKinds Cat r.program
local notation "𝐅" δ:arg => flatten Cat r.program (Disc.term 𝐊 δ)
local notation "𝐜𝐃" => 𝐅 Δr
local notation "𝐢" => inPC T P.X 𝐖
local notation "𝐨" => outPC T P.X 𝐖
local notation "𝐥𝐦" => Record.letterMapD' Cat K r (Record.discLeg Cat K r) cands ext g 𝐜𝐃
local notation "𝐩𝐬" => Cat.ports r.program cJ.1
local notation "𝐃𝐩" => dualPorts 𝐩𝐬
local notation "𝐏" => Cat.idPorts r.program 𝐩𝐬
local notation "𝐒" => Cat.idPorts r.program (Cat.ports r.program (cR.1 ++ cL.1))
local notation "𝐔" => Cat.cupPorts r.program 𝐃𝐩
local notation "𝐆𝐬" => CExpr.comp (.tensor (Cat.idPorts r.program (Cat.ports r.program cR.1))
    (Cat.sideE r.program 𝐃𝐩 true cL.1 cLt.2 xL))
  (.tensor (Cat.sideE r.program 𝐃𝐩 true cR.1 cRt.2 xR) (Cat.idPorts r.program (Cat.ports r.program cLt.2)))
local notation "𝐀" => CExpr.tensor 𝐒 𝐔
local notation "𝐝₀" => rotDisc' Cat r.program oR oL ss cJ.1 cJ.2 dJ
local notation "𝐥" => permLift (𝐨 𝐏) l
local notation "𝐄𝐒" => Record.EntSim Cat K r (Record.discLeg Cat K r) cands ext g T 𝐢 𝐨 P.X U Δr
local notation "𝐑" => EntAt Cat r.program T 𝐜𝐃
local notation "𝐥𝐞" => LeafEntry T 𝐢 𝐨 P.X 𝐖 1 𝐜𝐃 0
local notation "𝐐𝐰" => List.map P.X.letterOf (Cat.pws r.program 𝐃𝐩)
local notation "𝐨𝐝" => compressedBase 𝐜𝐃 path 0
local notation "𝐟" => rotCupImage Cat r.program oR oL ss dJ cJ.1 cJ.2 𝐨𝐝
local notation "𝐑𝐈" => fun m => readTarget (𝐅 𝐝₀) 𝐨𝐝 (rotSideSIR oR oL ss 𝐃𝐩.length m)
local notation "𝐋𝐈" => fun m => readTarget (𝐅 𝐝₀) 𝐨𝐝 (rotSideSIL oR oL ss 𝐃𝐩.length m)


local notation "𝐝𝐋" => Record.discLeg Cat K r
local notation "𝐄" => (Record.letterEs' Cat K r 𝐝𝐋 cands ext r.rootNode 0).1
local notation "𝐛" => rotPorts Cat r.program cJ.1
local notation "𝐮" => inclPre oR ++ inclPre oL ++ seamInnerSteps ss 𝐛.length
local notation "𝐀𝐝" => 𝐅 (adjL Cat oR oL (adjR Cat oR oL FJ))
local notation "𝐌₀" => rotMidDisc Cat r.program oR oL ss 𝐛 dJ
local notation "𝐌" => 𝐅 𝐌₀
local notation "𝐘" => WordNode.dualWord (Cat.pws r.program 𝐩𝐬)
local notation "𝐪𝐬" => Section14Composite.leafPorts Cat r.program (Cat.pws r.program 𝐩𝐬)
local notation "𝐩" => (⟨.pairing, Cat.capPorts r.program 𝐪𝐬, 𝐘 ++ Cat.pws r.program 𝐩𝐬, []⟩ : Section14Composite.Piece P)
local notation "𝐝" => Disc.pairing Gf [] 𝐘 R' 𝐩
local notation "𝐫𝐬" => Cat.ports r.program cJ.2
local notation "𝐱" => Record.xAt Cat K r j
local notation "𝐐" => Cat.idPorts r.program 𝐃𝐩
local notation "𝐁" => CExpr.tensor 𝐆𝐬 𝐏
local notation "𝐂" => CExpr.tensor 𝐐 (.tensor 𝐱 𝐏)
local notation "𝐓" => Cat.rotMapE r.program 𝐱 𝐆𝐬 (Cat.ports r.program (cR.1 ++ cL.1)) 𝐩𝐬 𝐫𝐬
local notation "𝐜𝐓" => Record.plusD Cat K r
local notation "𝐩𝐉" => [Step.compR, Step.compR, Step.compL, Step.tens_r, Step.tens_l]
local notation "𝐨𝐉" => o + leafCount 𝐀 + leafCount 𝐁 + leafCount 𝐐
local notation "𝐤" => (Record.letterEs' Cat K r 𝐝𝐋 cands ext j 𝐨𝐉).1
local notation "𝐑𝐄" => rotPortEntries Cat r.program oR oL ss (dualPorts 𝐩𝐬) 𝐩𝐬 𝐫𝐬 (o + leafCount 𝐒)
  (o + leafCount 𝐀 + leafCount 𝐆𝐬) (o + leafCount 𝐀 + leafCount 𝐁)
  (o + leafCount 𝐀 + leafCount 𝐁 + leafCount 𝐐 + leafCount 𝐱) (o + leafCount 𝐀 + leafCount 𝐁 + leafCount 𝐂)
  (o + leafCount 𝐀 + leafCount 𝐁 + leafCount 𝐂 + leafCount (Cat.capPorts r.program 𝐩𝐬))
local notation "𝐄𝐈" => Record.EntInvDisc Cat K r 𝐝𝐋 cands ext g T 𝐢 𝐨 P.X U Δr

local notation "𝐄₀" => (Record.letterEs' Cat K r 𝐝𝐋 cands ext i o).1

theorem Record.entInvDisc_rotMap (code : RT.Perms ↪ Fin d)
    (he : r.exprs[i]? = some (.rotMap tR tL j k))
    (h : EntBankLaws Cat T)
    (hσc : ∀ s b, T.σ (P.X.letterOf (Cat.colourLetter s b)) = 1)
    (hds : ∀ b, RT.letterSort (RT.dual b) = RT.letterSort b)
    (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hpiece : PieceHyps Cat r.program dimE)
    (htr : ∀ L M, Cat.trF r.program L M = Cat.trW (Cat.pws r.program L) M)
    (hR : SideSpec Cat r.program 𝐝𝐋 K i 0 3 𝐘 (itemsWord r.program cR.1) (itemsWord r.program cRt.2) oR)
    (hL : SideSpec Cat r.program 𝐝𝐋 K i 1 2 𝐘 (itemsWord r.program cL.1) (itemsWord r.program cLt.2) oL)
    (hr : ∀ s ∈ oR, RotInclForm Cat r.program s) (hl : ∀ s ∈ oL, RotInclForm Cat r.program s)
    (hrA : ∀ s ∈ oR, RotAdjForm Cat r.program s) (hlA : ∀ s ∈ oL, RotAdjForm Cat r.program s)
    (hne : 𝐃𝐩 ≠ [])
    (hseams : seamsOf Cat r.program 𝐝𝐋 cands i oR oL 𝐛 1 (𝐛.length - 1) = some ss)
    (hwR : RotSideWires oR cR.1 cRt.2) (hwL : RotSideWires oL cL.1 cLt.2)
    (hv : 𝐝₀.Valid 𝐊) (hvr : Δr.Valid 𝐊) (hdr : PartsDen Cat r.program (Δr.term 𝐊))
    (hext : ∀ b oT tag args x y, g b oT tag args x = some y → extCov oT tag args x)
    (hap : 𝐄.Pairwise (CoverApart extCov))
    (hg : ∀ b o p u v, g b o rotOneTag [p,u,v] (o,p) = some (b+u,v))
    (hq : ∀ q ∈ 𝐛, q.1 < Cat.n1 r.program)
    (hsub : ∀ e ∈ rotSidesEntries Cat r.program oR oL ss cJ cR cL cLt cRt o, e ∈ 𝐄₀)
    (hport : ∀ e ∈ 𝐑𝐄, e ∈ 𝐄₀) (hpre : ∀ e ∈ prefL (rotInnerPath oR oL ss 𝐛.length) 𝐤, e ∈ 𝐄₀)
    (hj : (Record.partsAt' Cat 𝐝𝐋 cands K r j).disc = some dJ)
    (hJo : 𝐨 (𝐅 dJ) = 𝐨 𝐱)
    (hx : Record.xAt Cat K r i = 𝐓)
    (hΔ : (Record.partsAt' Cat 𝐝𝐋 cands K r i).disc = some 𝐝₀)
    (hInv : 𝐄𝐈 j (Record.childOff Cat K r i 𝐩𝐉 o)) : 𝐄𝐈 i o := by
  have hoJ : Record.childOff Cat K r i 𝐩𝐉 o = 𝐨𝐉 := by
    simp [Record.childOff, hx, PlusCatalogue.rotMapE, compressedBase]
  rw [hoJ] at hInv
  intro iT vbT lT hT Pth F σ E' hlink iD vbD lD hD hLft
  subst hLft
  have hlink' := hlink
  obtain ⟨Δ, hΔ', hfam, hins, hEs⟩ := hlink'
  rw [hΔ] at hΔ'
  cases hΔ'
  obtain ⟨G, EG, Wp, s, τ, hwr, hinner, -, hunder⟩ := DiscInsE.inner hins
  obtain ⟨Gf, R', Ea', rfl, -, -⟩ := DiscInnerE.pair (Ea := []) hv (by simp) hinner
  have hvF := hfam.valid hvr
  have hdF := hfam.partsDen hdr
  have hF := famDiscAt_compressedSub (Cat := Cat) (r := r) hfam
  have hbaseG : compressedBase 𝐜𝐃 (Pth ++ Wp) 0 =
      compressedBase (𝐅 F) Wp (compressedBase 𝐜𝐃 Pth 0) :=
    compressedBase_append_of _ _ _ _ _ hF
  obtain ⟨iG, hG⟩ := EndWrap.posAtL_atV code hact hone h.dual hwr hvF hdF _ _ _ _ hD
  rw [← hbaseG] at hG
  have hf : FamDiscAt Δr (Pth ++ Wp) (.pairing Gf [] 𝐘 R' 𝐩) := hfam.trans' hwr.fam
  have hLE : ∀ e ∈ EG, UnderE (Pth ++ Wp) e 𝐄 := fun e he' => (hunder e he').trans hEs
  rw [hx] at hT ⊢
  exact Record.entSim_rotPair (cJ := cJ) (cR := cR) (cL := cL) (cLt := cLt) (cRt := cRt)
    (xR := xR) (xL := xL) (o := o) (Δr := Δr) (ext := ext) (l := lT) (path := Pth ++ Wp)
    code he h hσc hds hact hone hpiece htr hR hL hr hl hrA hlA hne hseams hwR hwL hv hvr hdr
    hext hap hg hq hsub hport hpre hj hJo hinner hf hLE hG hT hInv

end SymPlGH.Paper.Section14Record
