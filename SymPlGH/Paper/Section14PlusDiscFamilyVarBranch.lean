module

public import SymPlGH.Paper.Section14PlusDiscFamilyVarTyped
public import SymPlGH.Paper.Section14PlusDiscFamilyVarText
public import SymPlGH.Paper.Section14PlusDiscFamilyVarSpecs
public import SymPlGH.Paper.Section14PlusDiscFamilyVarPorts
public import SymPlGH.Paper.Section14PlusDiscRotSidesWords

/-! # The seated rotation case of the root simulation -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Decision.Even.Exist SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}
  {legS : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {cands : Bool → List Letter}
  {ext : ExtLetterEs} {g : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)}
  {extCov : ℕ → ℕ → List ℕ → ℕ × ℕ → Prop}
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H} {d : ℕ}
  {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms} {U : ℕ × ℕ → Prop}
  {yT yD : List (Fin d)} {Δr : Disc Letter (Section14Composite.Piece P)}
  {oR oL : Option (Section14Composite.RotSide P)}
  {ss : List (Option (Section14Composite.RotSide P) × Option (Section14Composite.RotSide P))}
  {cJ cR cL cLt cRt : List Item × List Item} {dJ : Disc Letter (Section14Composite.Piece P)}
  {xR xL : CExpr P.R.signature}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐊" => plusKinds Cat r.program
local notation "𝐅" δ:arg => flatten Cat r.program (Disc.term 𝐊 δ)
local notation "𝐜𝐓" => Record.plusD Cat K r
local notation "𝐜𝐃" => flatten Cat r.program (Disc.term (plusKinds Cat r.program) Δr)
local notation "𝐢" => inPC T P.X 𝐖
local notation "𝐨" => outPC T P.X 𝐖
local notation "𝐥𝐦" => Record.letterMapD' Cat K r (Record.discLeg Cat K r) cands ext g 𝐜𝐃
local notation "𝐱" => Record.xAt Cat K r j
local notation "𝐩𝐬" => Cat.ports r.program cJ.1
local notation "𝐫𝐬" => Cat.ports r.program cJ.2
local notation "𝐃𝐩" => dualPorts 𝐩𝐬
local notation "𝐐" => Cat.idPorts r.program 𝐃𝐩
local notation "𝐏" => Cat.idPorts r.program 𝐩𝐬
/-- The identities of the sources of the sides. -/
local notation "𝐒" => Cat.idPorts r.program (Cat.ports r.program (cR.1 ++ cL.1))
local notation "𝐔" => Cat.cupPorts r.program 𝐃𝐩
/-- The sides of the node, as the expansion writes them. -/
local notation "𝐆𝐬" => CExpr.comp (.tensor (Cat.idPorts r.program (Cat.ports r.program cR.1))
    (Cat.sideE r.program 𝐃𝐩 true cL.1 cLt.2 xL))
  (.tensor (Cat.sideE r.program 𝐃𝐩 true cR.1 cRt.2 xR) (Cat.idPorts r.program (Cat.ports r.program cLt.2)))
local notation "𝐀" => CExpr.tensor 𝐒 𝐔
local notation "𝐁" => CExpr.tensor 𝐆𝐬 𝐏
local notation "𝐙" => CExpr.tensor (Cat.capPorts r.program 𝐩𝐬) (Cat.idPorts r.program (𝐫𝐬 ++ 𝐩𝐬))
local notation "𝐓" => Cat.rotMapE r.program 𝐱 𝐆𝐬 (Cat.ports r.program (cR.1 ++ cL.1)) 𝐩𝐬 𝐫𝐬
local notation "𝐪𝐬" => Section14Composite.leafPorts Cat r.program (Cat.pws r.program 𝐩𝐬)
local notation "𝐌₀" => rotMidDisc Cat r.program oR oL ss (rotPorts Cat r.program cJ.1) dJ
local notation "𝐌" => 𝐅 𝐌₀
local notation "𝐍" => (portLens 𝐖 (Cat.ports r.program cJ.1)).sum
local notation "𝐛" => rotPorts Cat r.program cJ.1
local notation "𝐘" => WordNode.dualWord (Cat.pws r.program 𝐩𝐬)
local notation "𝐩" => (⟨.pairing, Cat.capPorts r.program 𝐪𝐬, 𝐘 ++ Cat.pws r.program 𝐩𝐬, []⟩ : Section14Composite.Piece P)
local notation "𝐝₀" => rotDisc' Cat r.program oR oL ss cJ.1 cJ.2 dJ
local notation "𝐮" => inclPre oR ++ inclPre oL ++ seamInnerSteps ss 𝐛.length
local notation "𝐲" => inclPre oL ++ inclPre oR
local notation "𝐨𝐉" => o + leafCount 𝐀 + leafCount 𝐁 + leafCount 𝐐
local notation "𝐞" => Record.rotExtLetterEs Cat K r (Record.discLeg Cat K r) cands (rotSidesEntries Cat r.program)
  (Record.rotateLetterEs Cat K r) (Record.closeLetterEs Cat K r) (Record.detachedLetterEs Cat K r (Record.discLeg Cat K r) cands)
local notation "𝐄₀" => (Record.letterEs' Cat K r (Record.discLeg Cat K r) cands 𝐞 i o).1
local notation "𝐃" Gf:arg R':arg => CExpr.comp (𝐅 Gf) (.tensor (Cat.idPorts r.program [])
  (.tensor (Cat.capPorts r.program 𝐪𝐬) (Cat.idPorts r.program (Section14Composite.leafPorts Cat r.program R'))))


local notation "𝐉" => 𝐅 dJ

local notation "𝐥" => Record.discLeg Cat K r
local notation "𝐊𝐒" => rotDiscKeysS Cat r.program 𝐥 K (r.exprLegs K) seamCtrA seamCtrI
local notation "𝐤𝐩" => Record.keyPartsAt Cat K cands r 𝐊𝐒
local notation "𝐤𝐃" => Record.discKeys' Cat K cands r 𝐊𝐒 r.rootNode

local notation "𝐩𝐉" => [Step.compR, Step.compR, Step.compL, Step.tens_r, Step.tens_l]
local notation "𝐤" => (Record.letterEs' Cat K r 𝐥 cands 𝐞 j 𝐨𝐉).1
local notation "𝐂" => CExpr.tensor 𝐐 (.tensor 𝐱 𝐏)
local notation "𝐑𝐄" => rotPortEntries Cat r.program oR oL ss (dualPorts 𝐩𝐬) 𝐩𝐬 𝐫𝐬 (o + leafCount 𝐒)
  (o + leafCount 𝐀 + leafCount 𝐆𝐬) (o + leafCount 𝐀 + leafCount 𝐁)
  (o + leafCount 𝐀 + leafCount 𝐁 + leafCount 𝐐 + leafCount 𝐱) (o + leafCount 𝐀 + leafCount 𝐁 + leafCount 𝐂)
  (o + leafCount 𝐀 + leafCount 𝐁 + leafCount 𝐂 + leafCount (Cat.capPorts r.program 𝐩𝐬))


variable {dimE : ℕ → ℕ} {wk : ℕ → Word} {m₀ : ℕ}

local notation "𝐄" => (Record.letterEs' Cat K r 𝐥 cands 𝐞 r.rootNode 0).1
local notation "𝐕" => Record.ReaderSeatV Cat K r 𝐥 cands 𝐞 Δr 𝐤𝐃 𝐤𝐩
local notation "𝐈𝐧𝐯" => Record.NodeInv Cat K r 𝐥 cands 𝐞 g T code act 𝐢 𝐨 P.X (plusPasses 𝐖) U yT yD Δr
variable {seat : ℕ → ℕ → Prop}

local notation "𝐏𝐫𝐞" i => ∀ a, a < i → ∀ o', WrapNodeAt Cat K r a o' → seat a o' → 𝐈𝐧𝐯 a o'

theorem Record.seatStep_rotMap
    (hseatV : ∀ i o, seat i o → 𝐕 i o)
    (hseatC : ∀ i o E a p, WrapNodeAt Cat K r i o → r.exprs[i]? = some E → WrapChild E a p → seat i o →
      seat a (Record.childOff Cat K r i p o))
    (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (hvr : Δr.Valid 𝐊) (hdr : PartsDen Cat r.program (Δr.term 𝐊))
    (HD : ValueHyps Cat dimE K wk m₀ 𝐥 r) (hnc : NoColourLegs Cat K r) (hrot : RotLaws Cat dimE K)
    (hS : SeamWiresExist Cat r.program cands)
    (hlin : r.ExprsLinear) (hshape : ExprsTgtShape r.exprs)
    (hnil : ∀ p < r.program.length, r.program.word p ≠ [])
    (htrans : ∀ W w, ∃ x y, (K.transport W w true).src = x :: W ∧ (K.transport W w true).tgt = W ++ [y])
    (htr : ∀ (L : List (ℕ × Bool)) (M : ℕ), Cat.trF r.program L M = Cat.trW (Cat.pws r.program L) M)
    (hbank : ∀ (Y : Word) (M : ℕ), Cat.bank M → Cat.bank (Cat.trW Y M))
    (hlet : ∀ M, Cat.bank M → (M, false) ∈ Cat.letters)
    (hcT : LetTyped P.X 𝐖 𝐜𝐓) (hc : LetTyped P.X 𝐖 𝐜𝐃)
    (hext : ∀ b oT tag args x y, g b oT tag args x = some y → extCov oT tag args x)
    (hap : 𝐄.Pairwise (CoverApart extCov))
    (hg : ∀ b o p u v, g b o rotOneTag [p,u,v] (o,p) = some (b+u,v))
    (htop : ∀ {i tR tL j k : ℕ} {dJ : Disc Letter (Section14Composite.Piece P)}
      {oR oL : Option (Section14Composite.RotSide P)}
      {ss : List (Option (Section14Composite.RotSide P) × Option (Section14Composite.RotSide P))}
      {c₁ c₂ : List Item}, r.exprs[i]? = some (.rotMap tR tL j k) → j < i →
      (Record.partsAt' Cat 𝐥 cands K r j).disc = some dJ →
      (Record.partsAt' Cat 𝐥 cands K r i).disc = some (rotDisc' Cat r.program oR oL ss c₁ c₂ dJ) →
      ∀ w, KeysAt 𝐤𝐃 w (𝐤𝐩 i).disc →
        let M := 𝐅 (rotMidDisc Cat r.program oR oL ss (rotPorts Cat r.program c₁) dJ)
        RotTopLabels code M.varKinds yD w (nVars M - nVars (𝐅 dJ))) :
    ∀ i o tR tL j k, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.rotMap tR tL j k) →
      (𝐏𝐫𝐞 i) → seat i o → 𝐈𝐧𝐯 i o := by
  intro i o tR tL j k hw he ih hs
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  obtain ⟨hj, hwj⟩ := Record.childAt Cat K r hw he WrapChild.rotMap
  have hI := ih j hj _ hwj (hseatC i o _ j _ hw he WrapChild.rotMap hs)
  have hP := partsAt'_eq_env Cat 𝐥 cands K r i hi
  rw [he', nodePartsWith_rotMap] at hP
  split at hP
  · rename_i Δ hd
    obtain ⟨dJ,lR,lL,lJ,cJ,cR,cL,cLt,cRt,oR,oL,ss,hΔj,hR,hL,hJ,hcJ,hcR,hcL,hcLt,hcRt,hppR,hppL,hseams,rfl⟩ :=
      rotMapDisc'_eq_some' Cat r.program 𝐥 cands hd
    simp only [Record.envParts', ite_eq_left hj] at hΔj
    have hΔ : (Record.partsAt' Cat 𝐥 cands K r i).disc = some 𝐝₀ := by rw [hP]; rfl
    obtain ⟨hne, hq, hnodes⟩ := Record.rotMap_ports HD hlin hshape hnil he hJ hcJ
    obtain ⟨xR,xL,hx⟩ := Record.xAt_rotMap hw he hR hL hJ hcJ hcR hcL hcLt hcRt hnodes
    have hTy := Record.xAt_letTyped HD hw hx
    obtain ⟨hRs,hLs,hwR,hwL,hr,hl,hrA,hlA⟩ :=
      Record.rotMap_specs he hR hL hJ hcJ hcR hcL hcLt hcRt hppR hppL HD.rots hnil htrans
    have hq' := hq
    rw [rotPorts_eq_of_ne Cat r.program hne] at hq'
    have hRok := rotSideOK_of_spec (c₁ := cJ.1) htr HD.pieces.wl hbank hlet hRs hwR hq'
    have hLok := rotSideOK_of_spec (c₁ := cJ.1) htr HD.pieces.wl hbank hlet hLs hwL hq'
    have hss := seamsShaped_of_seamsOf Cat cands hseams hne
    obtain ⟨hv, hmT, hnode⟩ := Record.rotMap_node_letters (cJ := cJ) (cR := cR) (cL := cL)
      (cLt := cLt) (cRt := cRt) (xR := xR) (xL := xL) (oR := oR) (oL := oL) (ss := ss)
      T HD hnc hrot hS hw he hP hΔj hx
    obtain ⟨hsub, hport, hpre⟩ := Record.rotMap_entry_groups (xR := xR) (xL := xL)
      he hj hR hL hJ hcJ hcR hcL hcLt hcRt hppR hppL hseams hx o
    have hb := Record.letterEs'_body_c1 Cat K r 𝐥 cands i o _ hP
    exact Record.nodeInv_rotMap_seated (Cat := Cat) (K := K) (r := r) (i := i) (j := j) (o := o)
      (cJ := cJ) (cR := cR) (cL := cL) (cLt := cLt) (cRt := cRt) (xR := xR) (xL := xL)
      (oR := oR) (oL := oL) (ss := ss) (dJ := dJ) (code := code) (yD := yD) (U := U)
      (T := T) (legS := 𝐥) (yT := yT) (Δr := Δr) (ext := 𝐞) (g := g)
      he hj (hseatV i o hs) hP hb hx hact hone hσ hvr hdr htr hRs hLs hwR hwL hne hRok hLok hTy
      hr hl HD.pieces.wl hrA hlA hseams hss hv hext hap hg hsub (htop he hj hΔj hΔ)
      hΔj hcT HD.pieces.listed hc hq hport hpre hmT hnode hI.1
  · exact Record.nodeInv_of_none hP


end SymPlGH.Paper.Section14Record
