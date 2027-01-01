module

public import SymPlGH.Paper.Section14PlusDiscFamilyEntMarked
public import SymPlGH.Paper.Section14PlusDiscFamilyEntCurrent
public import SymPlGH.Paper.Section14PlusDiscFamilyEntPorts

/-! # Typed letters at the actual source and crossed sides of the expanded rotation -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}
  {leg legS : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {cands : Bool → List Letter}
  {ext : ExtLetterEs} {g : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)}
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H} {U : ℕ × ℕ → Prop}
  {Δr : Disc Letter (Section14Composite.Piece P)} {oR oL : Option (Section14Composite.RotSide P)}
  {ss : List (Option (Section14Composite.RotSide P) × Option (Section14Composite.RotSide P))}
  {cJ cR cL cLt cRt : List Item × List Item} {dJ : Disc Letter (Section14Composite.Piece P)}
  {xR xL : CExpr P.R.signature} {o oD : ℕ} {l : H}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐊" => plusKinds Cat r.program
local notation "𝐅" δ:arg => flatten Cat r.program (Disc.term 𝐊 δ)
local notation "𝐜𝐃" => 𝐅 Δr
local notation "𝐢" => inPC T P.X 𝐖
local notation "𝐨" => outPC T P.X 𝐖
local notation "𝐥𝐦" => Record.letterMapD' Cat K r leg cands ext g 𝐜𝐃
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
local notation "𝐄𝐒" => Record.EntSim Cat K r leg cands ext g T 𝐢 𝐨 P.X U Δr
local notation "𝐑" => EntAt Cat r.program T 𝐜𝐃
local notation "𝐥𝐞" => LeafEntry T 𝐢 𝐨 P.X 𝐖 1 𝐜𝐃 0
local notation "𝐐𝐰" => List.map P.X.letterOf (Cat.pws r.program 𝐃𝐩)
local notation "𝐟" => rotCupImage Cat r.program oR oL ss dJ cJ.1 cJ.2 oD
local notation "𝐑𝐈" => fun m => readTarget (𝐅 𝐝₀) oD (rotSideSIR oR oL ss 𝐃𝐩.length m)
local notation "𝐋𝐈" => fun m => readTarget (𝐅 𝐝₀) oD (rotSideSIL oR oL ss 𝐃𝐩.length m)

/-- Reading the entries of the sides sends each marked leaf of the expansion
to a typed letter of the same sort in the root disc. -/
theorem Record.entSim_marked
    (htr : ∀ (L : List (ℕ × Bool)) (M : ℕ), Cat.trF r.program L M = Cat.trW (Cat.pws r.program L) M)
    {iS : ℕ}
    (hR : SideSpec Cat r.program legS K iS 0 3 (WordNode.dualWord (Cat.pws r.program 𝐩𝐬))
      (itemsWord r.program cR.1) (itemsWord r.program cRt.2) oR)
    (hL : SideSpec Cat r.program legS K iS 1 2 (WordNode.dualWord (Cat.pws r.program 𝐩𝐬))
      (itemsWord r.program cL.1) (itemsWord r.program cLt.2) oL)
    (hwR : RotSideWires oR cR.1 cRt.2) (hwL : RotSideWires oL cL.1 cLt.2)
    (h : EntBankLaws Cat T) (hds : ∀ b, RT.letterSort (RT.dual b) = RT.letterSort b)
    (hq : ∀ q ∈ 𝐃𝐩, q.1 < Cat.n1 r.program) (hne : 𝐃𝐩 ≠ [])
    (hread : ∀ e ∈ rotSidesEntries Cat r.program oR oL ss cJ cR cL cLt cRt o, ∀ x y,
      letterAtEntry 𝐖 (𝐅 𝐝₀) extMapOne e x = some y → U x → 𝐥𝐦 x = (oD + y.1, y.2))
    (h₁ : ∀ (j : ℕ) a, (T.word 𝐐𝐰 l)[j]? = some a → 𝐥𝐞 (𝐟 j) a)
    (hr : ∀ N M, sideCurs oR = some (N,M) → N = Cat.trF r.program 𝐃𝐩 M ∧ Cat.bank M ∧
      EntCurrMarks Cat r.program T 𝐑 𝐑𝐈 𝐃𝐩 M 0 𝐥)
    (hl : ∀ N M, sideCurs oL = some (N,M) → N = Cat.trF r.program 𝐃𝐩 M ∧ Cat.bank M ∧
      EntCurrMarks Cat r.program T 𝐑 𝐋𝐈 𝐃𝐩 M 0 𝐥) :
    𝐄𝐒 𝐒 o (permLift (𝐨 𝐔) l) ∧ 𝐄𝐒 𝐆𝐬 (o + leafCount 𝐀) 𝐥 := by
  obtain ⟨eS, eG⟩ := rotNode_layer_eq Cat htr xR xL hR hL hwR hwL
  rw [eS, eG]
  have hp := entMarks_PI (Cat := Cat) (ws := r.program) (c₁ := cJ.1) (c₂ := cJ.2)
    (oR := oR) (oL := oL) (ss := ss) (dJ := dJ) (oD := oD) (l := l) (R := 𝐑) h.dual
    (fun j a ha => ⟨a, h₁ j a ha, rfl⟩)
  obtain ⟨ms, mg⟩ := entMarks_both (o := o) h hq hne (entAt_dual hds) hp hr hl
  have hmap := rotSidesImg_read Cat r.program oR oL ss cJ cR cL cLt cRt o hread
  constructor
  · intro x a hu ha
    rw [hmap x (.inl (entMark_isLetter ha)) hu]
    exact ms x a ha
  · intro x a hu ha
    rw [hmap x (.inr (entMark_isLetter ha)) hu]
    exact mg x a ha


end SymPlGH.Paper.Section14Record
