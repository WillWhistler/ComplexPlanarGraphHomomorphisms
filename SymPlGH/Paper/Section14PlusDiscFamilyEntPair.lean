module

public import SymPlGH.Paper.Section14PlusDiscFamilyEntApply
public import SymPlGH.Paper.Section14PlusDiscFamilyEntCurrents
public import SymPlGH.Paper.Section14PlusDiscFamilyEntChild

/-! # Typed entries at the physical pair of a rotation -/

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

theorem Record.entSim_rotPair (code : RT.Perms ↪ Fin d)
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
    (hsub : ∀ e ∈ rotSidesEntries Cat r.program oR oL ss cJ cR cL cLt cRt o, e ∈ E₀)
    (hport : ∀ e ∈ 𝐑𝐄, e ∈ E₀) (hpre : ∀ e ∈ prefL (rotInnerPath oR oL ss 𝐛.length) 𝐤, e ∈ E₀)
    (hj : (Record.partsAt' Cat 𝐝𝐋 cands K r j).disc = some dJ)
    (hJo : 𝐨 (𝐅 dJ) = 𝐨 𝐱)
    (hinner : DiscInnerE 𝐊 isDiscL splitAtL cutAtL 𝐝₀ E₀ 𝐝 E σ)
    (hf : FamDiscAt Δr path 𝐝) (hLE : ∀ e ∈ E, UnderE path e 𝐄)
    (hp : PosAtL 𝐨 1 𝐜𝐃 (𝐅 𝐝) 𝐨𝐝 iD vbD l)
    (ht : PosAtL 𝐨 1 𝐜𝐓 𝐓 o iT vbT l)
    (hInv : 𝐄𝐈 j 𝐨𝐉) : 𝐄𝐒 𝐓 o l := by
  have hdG := (show FamDiscAt 𝐝 [Step.compL] Gf from .pairing .self).partsDen (hf.partsDen hdr)
  have hss := seamsShaped_of_seamsOf Cat cands hseams hne
  have hread := rotSidesRead_sync (U := U) (cR := cR) (cL := cL) (cLt := cLt) (cRt := cRt) (o := o)
    hinner hf hLE hv hext hap hg hne hss hsub
  unfold PlusCatalogue.rotMapE at ht
  have hpos := ht.compR.compR.compL.tens_r.tens_l
  obtain ⟨p,F,τ,_,_,_,⟨iA',hA⟩,hJ⟩ := rotSync_child_ent (oJ := 𝐨𝐉)
    (j := j) (T := T) (K := K) (r := r) (l := l) (Δ := Δr) (c₁ := cJ.1) (c₂ := cJ.2)
    code hinner hf hLE hv hdr hact hone h.dual hpiece.listed hp hj hpre hpos hInv
  obtain ⟨h₁,h₂⟩ := entSide_currents (T := T) (c₁ := cJ.1) (c₂ := cJ.2) (path := path) (Δ := Δr)
    (FJ := F) (l := l) code he h hσc hds hact hone hpiece.listed htr hR hL hr hl hrA hlA hne hseams
    hinner hv hdG hp hA
  refine Record.entSim_rotPorts (J := 𝐱) (G := 𝐆𝐬) (Lw := Cat.ports r.program (cR.1 ++ cL.1))
    (o := o) (l := l) (T := T) (U := U) code hinner hf hLE hv hvr hdr hext hap hg hport hp
    hact hone h.dual h.lo hds hpiece hJo hJ ?_
  intro hcup
  rw [rotPorts_eq_of_ne Cat r.program hne] at hq
  exact Record.entSim_marked (cJ := cJ) (cR := cR) (cL := cL) (cLt := cLt) (cRt := cRt)
    (xR := xR) (xL := xL) (oD := 𝐨𝐝) (l := l) (dJ := dJ)
    htr hR hL hwR hwL h hds hq hne hread hcup h₁ h₂

end SymPlGH.Paper.Section14Record
