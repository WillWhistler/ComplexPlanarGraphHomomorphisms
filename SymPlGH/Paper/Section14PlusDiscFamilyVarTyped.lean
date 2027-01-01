module

public import SymPlGH.Paper.Section14PlusDiscFamilyVarEntriesR
public import SymPlGH.Paper.Section14PlusDiscNodeTyping
public import SymPlGH.Paper.Section14PlusDiscRotHext
public import SymPlGH.Paper.Section14PlusDiscTextGeometrySound

/-! # Disc typing and widths at a rotated node from the value hypotheses -/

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
local notation "𝐄" => (Record.letterEs' Cat K r (Record.discLeg Cat K r) cands ext r.rootNode 0).1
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
theorem Record.rotMap_node_letters (T : LiftedLetters RT P.R.letters H) {i tR tL j k o : ℕ}
    (HD : ValueHyps Cat dimE K wk m₀ 𝐥 r) (hnc : NoColourLegs Cat K r) (hrot : RotLaws Cat dimE K)
    (hS : SeamWiresExist Cat r.program cands)
    (hw : WrapNodeAt Cat K r i o) (he : r.exprs[i]? = some (.rotMap tR tL j k))
    (hP : Record.partsAt' Cat 𝐥 cands K r i = discParts 𝐝₀)
    (hJ : (Record.partsAt' Cat 𝐥 cands K r j).disc = some dJ) (hx : Record.xAt Cat K r i = 𝐓) :
    𝐝₀.Valid 𝐊 ∧ (runTgt 𝐖 𝐱 𝐨𝐉).length = (dJ.front 𝐊).length ∧
      (runTgt 𝐖 𝐓 o).length ≤ (𝐝₀.front 𝐊).length ∧
      inLettersC P.X 𝐖 𝐓 = inLettersC P.X 𝐖 (𝐅 𝐝₀) ∧ 𝐨 𝐓 = 𝐨 (𝐅 𝐝₀) := by
  obtain ⟨hj, _, hcJ, -⟩ := Record.childAt Cat K r hw he WrapChild.rotMap
  obtain ⟨_, hci, -⟩ := hw
  have hi := (List.getElem?_eq_some_iff.mp he).1
  have hΔ : (Record.partsAt' Cat 𝐥 cands K r i).disc = some 𝐝₀ := by rw [hP]; rfl
  have hv := ((Record.partsAt'_letters HD hnc hrot hS hi).1 _ hΔ).1
  obtain ⟨hI,hO,hT⟩ := Record.nodeLetters_disc HD hnc hrot hS hi hci hΔ
  have hmT := (Record.nodeLetters_disc HD hnc hrot hS (Nat.lt_trans hj hi) hcJ hJ).2.2 𝐨𝐉
  rw [hx] at hI hO hT
  refine ⟨hv, hmT, (hT o).le, hI, ?_⟩
  unfold outPC
  rw [hO]


end SymPlGH.Paper.Section14Record
