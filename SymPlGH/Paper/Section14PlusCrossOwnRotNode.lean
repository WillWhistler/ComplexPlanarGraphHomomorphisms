module

public import SymPlGH.Paper.Section14PlusCrossOwnRotate
public import SymPlGH.Paper.Section14PlusCrossOwnRotMap
public import SymPlGH.Paper.Section14PlusC1CupDataPort
public import SymPlGH.Paper.Section14PlusCrossOwnChild
public import SymPlGH.Paper.Section14PlusDiscRootSimSeated
public import SymPlGH.Paper.Section14PlusDiscFamilyVarText
public import SymPlGH.Paper.Section14PlusDiscRotHext

/-! The two rotation steps for the lifts of nonempty crossing entries. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (outPC)
open SymPlGH.Paper.Section14Composite SymPlGH.Decision.Even.Exist SymPlGH.Paper.Decorations

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}
  {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {cands : Bool → List Letter}
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐎" => outPC T P.X (Cat.plusProgram r.program)
local notation "𝐈" => Record.CrossEntryAt Cat K r leg cands T
local notation "𝐁" => CrossEntryPartsLift Cat K r T
local notation "𝐍" => Record.partsAt' Cat leg cands K r
local notation "𝐑" => Record.wrapEs' Cat K r leg cands

variable (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
  (hW : Cat.WordsListed r.program)
include hσ hW

set_option maxHeartbeats 1400000 in
/-- At a rotation there is one new row for each moved item, outside the
rows already present in its child. -/
theorem Record.crossLift_rotate (hwt : r.WellTyped K) (hlin : r.ExprsLinear)
    (hshape : ExprsTgtShape r.exprs) {i o a k : ℕ}
    (hw : WrapNodeAt Cat K r i o) (he : r.exprs[i]? = some (.rotate a k))
    (ih : ∀ j < i, ∀ u, WrapNodeAt Cat K r j u → 𝐈 j u) : 𝐈 i o := by
  intro iT vbT l hp
  change 𝐁 (𝐍 i) (𝐑 i o) l
  obtain ⟨hi,he'⟩ := List.getElem?_eq_some_iff.mp he
  obtain ⟨ha,-,hAd,-⟩ := Record.CrossEntryAt.child Cat K r leg cands T hw he .rotate ih hp
  obtain ⟨-,c₁,c₂,hc,hx⟩ := Record.xAt_rotate_c hw he
  have hP := Record.partsAt'_rotate Cat K r leg cands he
  simp only [Record.envParts', ite_eq_left ha, hc] at hP
  cases hda : (𝐍 a).disc with
  | none =>
    rw [hP, hda]
    exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
  | some da =>
    have hold := hAd da hda
    rw [hx] at hold hp
    simp only [wireLift] at hold
    obtain ⟨la,hla,hsp⟩ := Option.bind_eq_some_iff.mp hc
    have hall := rotMap_cut_nodes' hwt hlin hshape hda hla hsp
    rw [hP, hda, Record.wrapEs', dite_eq_left hi, he']
    simp only [hc, dite_eq_left ha]
    exact CrossEntryPartsLift.discParts
      (Record.CrossEntryLift.rotate hσ hW c₁ c₂ hall hp.compL hold)

set_option maxHeartbeats 2400000 in
/-- A rotated map keeps the rows of its middle child at the lift of the
right-hand identity, including all the intervening seams. -/
theorem Record.crossLift_rotMap {i o tR tL j k : ℕ}
    (hw : WrapNodeAt Cat K r i o) (he : r.exprs[i]? = some (.rotMap tR tL j k))
    (ih : ∀ a < i, ∀ u, WrapNodeAt Cat K r a u → 𝐈 a u) : 𝐈 i o := by
  intro iT vbT l hp
  change 𝐁 (𝐍 i) (𝐑 i o) l
  obtain ⟨hi,he'⟩ := List.getElem?_eq_some_iff.mp he
  obtain ⟨hj,-,hJd,-⟩ := Record.CrossEntryAt.child Cat K r leg cands T hw he .rotMap ih hp
  have hP := partsAt'_eq_env Cat leg cands K r i hi
  rw [he', nodePartsWith_rotMap] at hP
  split at hP
  · rename_i Δ hd
    obtain ⟨dJ,lR,lL,lJ,cJ,cR,cL,cLt,cRt,oR,oL,ss,hΔj,hR,hL,hJ,hcJ,hcR,hcL,hcLt,hcRt,hppR,hppL,hseams,rfl⟩ :=
      rotMapDisc'_eq_some' Cat r.program leg cands hd
    have hnodes : cJ.1.all (itemIsNode r.program) = true := by
      by_contra hx
      simp only [rotMapDisc', hΔj,hR,hL,hJ,hcJ,hcR,hcL,hcLt,hcRt,ite_eq_right hx, reduceCtorEq] at hd
    simp only [Record.envParts', ite_eq_left hj] at hΔj
    obtain ⟨xR,xL,hx⟩ := Record.xAt_rotMap hw he hR hL hJ hcJ hcR hcL hcLt hcRt hnodes
    have hold := hJd dJ hΔj
    rw [hx] at hold hp
    simp only [PlusCatalogue.rotMapE, wireLift] at hold
    rw [hP, Record.wrapEs', dite_eq_left hi, he']
    simp only [hR,hL,hJ,hcJ,hcR,hcL,hcLt,hcRt,hppR,hppL,hseams,dite_eq_left hj]
    have hpc := hp.compL.tens_r
    rw [leafCount_idPorts_max] at hpc
    exact CrossEntryPartsLift.discParts (Record.CrossEntryLift.rotMap hσ hW oR oL ss cJ.1 cJ.2 hpc hold)
  · rw [hP]
    exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩


end SymPlGH.Paper.Section14Record
