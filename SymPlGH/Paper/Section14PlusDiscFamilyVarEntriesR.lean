module

public import SymPlGH.Paper.Section14PlusDiscFamilyVarSim
public import SymPlGH.Paper.Section14PlusDiscC1Body

/-! # The three families of entries of an actual rotation -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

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


theorem Record.rotMap_entry_groups {i tR tL j k : ℕ}
    {lR lL lJ : List Item × List Item}
    (he : r.exprs[i]? = some (.rotMap tR tL j k)) (hj : j < i)
    (hR : r.exprLegs K tR = some lR) (hL : r.exprLegs K tL = some lL) (hJ : r.exprLegs K j = some lJ)
    (hcJ : splitItems r.program k lJ.2 = some cJ)
    (hcR : splitItems r.program ((itemsWord r.program lR.1).length - k) lR.1 = some cR)
    (hcL : splitItems r.program ((itemsWord r.program lL.1).length - k) lL.1 = some cL)
    (hcLt : splitItems r.program k lL.2 = some cLt) (hcRt : splitItems r.program k lR.2 = some cRt)
    (hppR : rotSidePieces Cat r.program 𝐥 K i 0 3 𝐘 (itemsWord r.program cR.1)
      (itemsWord r.program cRt.2) = some oR)
    (hppL : rotSidePieces Cat r.program 𝐥 K i 1 2 𝐘 (itemsWord r.program cL.1)
      (itemsWord r.program cLt.2) = some oL)
    (hseams : seamsOf Cat r.program 𝐥 cands i oR oL 𝐛 1 (𝐛.length - 1) = some ss)
    (hx : Record.xAt Cat K r i = 𝐓) (o : ℕ) :
    (∀ e ∈ rotSidesEntries Cat r.program oR oL ss cJ cR cL cLt cRt o, e ∈ 𝐄₀) ∧
    (∀ e ∈ 𝐑𝐄, e ∈ 𝐄₀) ∧
    (∀ e ∈ prefL (rotInnerPath oR oL ss 𝐛.length) 𝐤, e ∈ 𝐄₀) := by
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  have eq : 𝐄₀ = 𝐑𝐄 ++ rotSidesEntries Cat r.program oR oL ss cJ cR cL cLt cRt o ++
      prefL (rotInnerPath oR oL ss 𝐛.length) 𝐤 := by
    rw [Record.letterEs', dite_eq_left_of_eq_true (eq_true hi)]
    simp only [he', Record.rotExtLetterEs, he, Record.rotMapLetterEs, hi, dite_true, hR, hL, hJ, hcJ, hcR,
      hcL, hcLt, hcRt, hppR, hppL, hseams, hj, Record.childOff, hx, PlusCatalogue.rotMapE, compressedBase]
  rw [eq]
  exact ⟨fun _ h => List.mem_append_left _ (List.mem_append_right _ h),
    fun _ h => List.mem_append_left _ (List.mem_append_left _ h), fun _ h => List.mem_append_right _ h⟩


end SymPlGH.Paper.Section14Record
