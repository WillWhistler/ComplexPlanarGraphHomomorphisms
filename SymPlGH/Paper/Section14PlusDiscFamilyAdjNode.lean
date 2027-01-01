module

public import SymPlGH.Paper.Section14PlusDiscFamilyAdjChild
public import SymPlGH.Paper.Section14PlusDiscFamilySyncPorts

/-! # The port half and middle child of an actual rotated map -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Section14Composite

variable {P : PlusData} {Cat : PlusCatalogue P}
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H}
  {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {yT yD : List (Fin d)} {iD vbD : ℕ} {l : H}
  {oR oL : Option (RotSide P)} {ss : List (Option (RotSide P) × Option (RotSide P))}
  {c₁ c₂ : List Item} {dJ Gf FJ Δ : Disc Letter (Section14Composite.Piece P)} {G : CExpr P.R.signature} {j : ℕ}
  {i vb o : ℕ} {Lw : List (ℕ × Bool)} {U : ℕ × ℕ → Prop} {σ τ : ℕ → ℕ}
  {path pJ : List Step} {R' : Word}
  {K : RecordKit} {r : Record}
  {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {cands : Bool → List Letter}
  {ext : ExtLetterEs} {extCov : ℕ → ℕ → List ℕ → ℕ × ℕ → Prop}
  {g : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)}
  {E₀ E : List LetterEntry}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐜𝐓" => Record.plusD Cat K r
local notation "𝐱" => Record.xAt Cat K r j
local notation "𝐜𝐃" => flatten Cat r.program (Disc.term (plusKinds Cat r.program) Δ)
local notation "𝐨𝐝" => compressedBase 𝐜𝐃 path 0
local notation "𝐥𝐦" => Record.letterMapD' Cat K r leg cands ext g 𝐜𝐃
local notation "𝐄" => (Record.letterEs' Cat K r leg cands ext r.rootNode 0).1
local notation "𝐫𝐥" => Section14Composite.leafPorts Cat r.program R'

local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐊" => plusKinds Cat r.program
local notation "𝐅" δ:arg => flatten Cat r.program (Disc.term 𝐊 δ)
local notation "𝐢" => inPC T P.X 𝐖
local notation "𝐨" => outPC T P.X 𝐖
local notation "𝐫" => rotTop code act 𝐢 𝐨
local notation "𝐦𝐯" => armMove T code act 𝐢 𝐨 P.X 𝐖
local notation "𝐰" => WireMove T code act 𝐢 𝐨 P.X 𝐖 (plusPasses 𝐖) 1 𝐜𝐃 yD
local notation "𝐐" => Cat.idPorts r.program (dualPorts (Cat.ports r.program c₁))
local notation "𝐏" => Cat.idPorts r.program (Cat.ports r.program c₁)
local notation "𝐌₀" => rotMidDisc Cat r.program oR oL ss (rotPorts Cat r.program c₁) dJ
local notation "𝐌" => 𝐅 𝐌₀
local notation "𝐉" => 𝐅 dJ
local notation "𝐕" => wireBaseV 𝐌 (rotMidPath oR oL ss (rotPorts Cat r.program c₁)) vbD
local notation "𝐍" => (portLens 𝐖 (Cat.ports r.program c₁)).sum
local notation "𝐟" => rotCupImage Cat r.program oR oL ss dJ c₁ c₂ 𝐨𝐝
local notation "𝐠" => rotLeftImage Cat r.program oR oL ss dJ c₁ c₂ 𝐨𝐝


local notation "𝐩𝐬" => Cat.ports r.program c₁
local notation "𝐫𝐬" => Cat.ports r.program c₂
local notation "𝐒" => Cat.idPorts r.program Lw
local notation "𝐔" => Cat.cupPorts r.program (dualPorts 𝐩𝐬)
local notation "𝐀" => CExpr.tensor 𝐒 𝐔
local notation "𝐁" => CExpr.tensor G 𝐏
local notation "𝐂" => CExpr.tensor 𝐐 (.tensor 𝐱 𝐏)
local notation "𝐙" => CExpr.tensor (Cat.capPorts r.program 𝐩𝐬) (Cat.idPorts r.program (𝐫𝐬 ++ 𝐩𝐬))
local notation "𝐓" => Cat.rotMapE r.program 𝐱 G Lw 𝐩𝐬 𝐫𝐬
local notation "𝐪𝐬" => Section14Composite.leafPorts Cat r.program (Cat.pws r.program 𝐩𝐬)
local notation "𝐨𝐁" => o + leafCount 𝐀
local notation "𝐨𝐂" => o + leafCount 𝐀 + leafCount 𝐁
local notation "𝐨𝐙" => o + leafCount 𝐀 + leafCount 𝐁 + leafCount 𝐂
local notation "𝐯𝐂" => vb + nVars 𝐀 + nVars 𝐁
local notation "𝐬" => (runTgt 𝐖 𝐒 o).length
local notation "𝐦" => (runTgt 𝐖 𝐱 (𝐨𝐂 + leafCount 𝐐)).length
local notation "𝐆" => 𝐅 Gf
local notation "𝐃" => CExpr.comp 𝐆 (.tensor (Cat.idPorts r.program []) (.tensor (Cat.capPorts r.program 𝐪𝐬) (Cat.idPorts r.program 𝐫𝐥)))
local notation "𝐨𝐃" => 𝐨𝐝 + leafCount 𝐆 + 1
local notation "𝐬𝐢" => tensorσ (2 * 𝐍) (2 * 𝐍) id σ
local notation "𝐭" => topCL code act 𝐢 𝐨

local notation "𝐑𝐄" => rotPortEntries Cat r.program oR oL ss (dualPorts 𝐩𝐬) 𝐩𝐬 𝐫𝐬 (o + leafCount 𝐒)
  (𝐨𝐁 + leafCount G) 𝐨𝐂 (𝐨𝐂 + leafCount 𝐐 + leafCount 𝐱) 𝐨𝐙 (𝐨𝐙 + leafCount (Cat.capPorts r.program 𝐩𝐬))

local notation "𝐘" => WordNode.dualWord (Cat.pws r.program 𝐩𝐬)
local notation "𝐩" => (⟨.pairing, Cat.capPorts r.program 𝐪𝐬, 𝐘 ++ Cat.pws r.program 𝐩𝐬, []⟩ : Section14Composite.Piece P)
local notation "𝐝" => Disc.pairing Gf [] 𝐘 R' 𝐩
local notation "𝐝₀" => rotDisc' Cat r.program oR oL ss c₁ c₂ dJ
local notation "𝐥" => permLift (𝐨 𝐏) l

local notation "𝐛" => rotPorts Cat r.program c₁
local notation "𝐨𝐉" => 𝐨𝐂 + leafCount 𝐐
local notation "𝐯𝐉" => 𝐯𝐂 + nVars 𝐐
local notation "𝐤" => (Record.letterEs' Cat K r leg cands ext j 𝐨𝐉).1

local notation "𝐮" => inclPre oR ++ inclPre oL ++ seamInnerSteps ss 𝐛.length
local notation "𝐲" => inclPre oL ++ inclPre oR
local notation "𝐚" f:arg => adjL Cat oR oL (adjR Cat oR oL f)
local notation "𝐨𝐚" => compressedBase (𝐅 𝐌₀) 𝐮 𝐨𝐝
local notation "𝐯𝐚" => wireBaseV (𝐅 𝐌₀) 𝐮 vbD

theorem rotSync_at_node_adj
    (h : DiscInnerE 𝐊 isDiscL splitAtL cutAtL 𝐝₀ E₀ 𝐝 E σ)
    (hf : FamDiscAt Δ path 𝐝) (hL : ∀ e ∈ E, UnderE path e 𝐄)
    (hv : 𝐝₀.Valid 𝐊) (hvΔ : Δ.Valid 𝐊) (hd : PartsDen Cat r.program (Δ.term 𝐊))
    (hext : ∀ b oT tag args x y, g b oT tag args x = some y → extCov oT tag args x)
    (hap : 𝐄.Pairwise (CoverApart extCov))
    (hg : ∀ b o p u v, g b o rotOneTag [p,u,v] (o,p) = some (b+u,v))
    (hsub : ∀ e ∈ 𝐑𝐄, e ∈ E₀)
    (hj : (Record.partsAt' Cat leg cands K r j).disc = some dJ)
    (hpre : ∀ e ∈ prefL (rotInnerPath oR oL ss 𝐛.length) 𝐤, e ∈ E₀)
    (hInv : Record.NodeInvDisc Cat K r leg cands ext g T code act 𝐢 𝐨 P.X (plusPasses 𝐖) U yT yD Δ j 𝐨𝐉)
    (ht : PosAtL 𝐨 1 𝐜𝐓 𝐓 o i vb l)
    (hp : PosAtL 𝐨 1 𝐜𝐃 𝐃 𝐨𝐝 iD vbD l)
    (hmT : 𝐦 = (dJ.front 𝐊).length) (hcT : LetTyped P.X 𝐖 𝐜𝐓)
    (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (hW : Cat.WordsListed r.program) (hc : LetTyped P.X 𝐖 𝐜𝐃)
    (hq : ∀ q ∈ rotPorts Cat r.program c₁, q.1 < Cat.n1 r.program)
    (hl : RotTopLabels code 𝐌.varKinds yD vbD (nVars 𝐌 - nVars 𝐉))

    (hocc : Occless G)
    (hin : (runSrc 𝐖 G 𝐨𝐁).length = 𝐬 + 𝐍)
    (hout : (runTgt 𝐖 G 𝐨𝐁).length = 𝐍 + (runSrc 𝐖 𝐱 (𝐨𝐂 + leafCount 𝐐)).length)
    (hG₁ : ∀ j x, j < 𝐍 → ((runSrc 𝐖 G 𝐨𝐁).map Prod.fst)[𝐬 + j]? = some x → U x → 𝐥𝐦 x = 𝐟 j)
    (hG₂ : ∀ j < 𝐍, ∀ x, ((runTgt 𝐖 G 𝐨𝐁).map Prod.fst)[j]? = some x → U x → 𝐥𝐦 x = 𝐟 j) :
    ∃ p F τ, FrontSync 𝐊 𝐌₀ (rotMidPath oR oL ss 𝐛) dJ 𝐍 Gf p F ∧ DiscInsAt 𝐊 dJ F τ ∧
      (∃ iA, PosAtL 𝐨 1 𝐜𝐃 (𝐅 (𝐚 F)) 𝐨𝐚 iA 𝐯𝐚 𝐥) ∧
      NodeSimS T code act 𝐢 𝐨 P.X 𝐖 (plusPasses 𝐖) 𝐥𝐦 U 𝐜𝐓 𝐜𝐃 yT yD
        τ 𝐱 (𝐅 F) 𝐨𝐉 (compressedBase 𝐆 p 𝐨𝐝) 𝐯𝐉 𝐕 𝐥 𝐥 ∧
      RotPortsHalfS T code act 𝐢 𝐨 P.X 𝐖 (plusPasses 𝐖) 𝐥𝐦 U 𝐜𝐓 𝐜𝐃 yT yD
      𝐒 𝐔 G 𝐏 𝐐 𝐱 𝐏 𝐙 𝐃 o vb 𝐨𝐝 vbD l l σ := by
  obtain ⟨p,F,τ,hs,heq,hiJ,hJo,hA,hJ⟩ :=
    rotSync_child_adj h hf hL hv hd hact hone hσ hW hp hj hpre
      ht.compR.compR.compL.tens_r.tens_l hInv
  refine ⟨p,F,τ,hs,hiJ,hA,hJ,?_⟩
  exact rotPortsHalf_sync h hf hL hv hvΔ hd hext hap hg hsub ht.posAt hp hmT hcT
    hact hone hσ hW hc hq hl hs.seg heq hiJ hJo hJ hocc hin hout hG₁ hG₂

end SymPlGH.Paper.Section14Record
