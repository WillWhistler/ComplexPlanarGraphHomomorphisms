module

public import SymPlGH.Paper.Section14PlusRotRunShapes
public import SymPlGH.Paper.Section14PlusDiscRotSidesNode
public import SymPlGH.Paper.Section14PlusDiscFamilyRotIncl
public import SymPlGH.Paper.Section14PlusDiscRotSidesAdjActual

/-! # The two sides of an actual rotated form and their inclusion and adjoint legs -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.Section14Composite

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}
  {oR oL : Option (Section14Composite.RotSide P)}
  {cJ cR cL cLt cRt : List Item × List Item}

set_option quotPrecheck false
set_option hygiene false
local notation "𝐘" => WordNode.dualWord (Cat.pws r.program (Cat.ports r.program cJ.1))
local notation "𝐥" => Record.discLeg Cat K r

/-- Before testing whether the split of the middle target consists of nodes,
the two outer sides already have the same wire shapes. -/
private theorem wires_of_side_items {i a b : ℕ} {Y : Word} {cs ct : List Item}
    {o : Option (Section14Composite.RotSide P)}
    (h : SideSpec Cat r.program 𝐥 K i a b Y (itemsWord r.program cs) (itemsWord r.program ct) o)
    (hs : (cs = [] ∧ ct = []) ∨ ∃ x y, cs = [.wire x] ∧ ct = [.wire y]) :
    RotSideWires o cs ct := by
  rcases hs with ⟨rfl, rfl⟩ | ⟨x, y, rfl, rfl⟩
  · refine ⟨fun _ => ⟨rfl, rfl⟩, fun s hs => ?_⟩
    subst o
    obtain ⟨_, _, _, _, _, hS, -⟩ := h
    simp [itemsWord] at hS
  · refine ⟨fun ho => ?_, fun _ _ => ⟨x, y, rfl, rfl⟩⟩
    subst o
    obtain ⟨hS, -⟩ := h
    simp [itemsWord, Item.word] at hS

/-- All side specifications used by the simulation, in the order of its
hypotheses. No test on the nodes in the middle target is required. -/
theorem Record.rotMap_specs {i tR tL j k : ℕ} {lR lL lJ : List Item × List Item}
    (he : r.exprs[i]? = some (.rotMap tR tL j k))
    (hR : r.exprLegs K tR = some lR) (hL : r.exprLegs K tL = some lL) (hJ : r.exprLegs K j = some lJ)
    (hcJ : splitItems r.program k lJ.2 = some cJ)
    (hcR : splitItems r.program ((itemsWord r.program lR.1).length - k) lR.1 = some cR)
    (hcL : splitItems r.program ((itemsWord r.program lL.1).length - k) lL.1 = some cL)
    (hcLt : splitItems r.program k lL.2 = some cLt) (hcRt : splitItems r.program k lR.2 = some cRt)
    (hppR : rotSidePieces Cat r.program 𝐥 K i 0 3 𝐘 (itemsWord r.program cR.1)
      (itemsWord r.program cRt.2) = some oR)
    (hppL : rotSidePieces Cat r.program 𝐥 K i 1 2 𝐘 (itemsWord r.program cL.1)
      (itemsWord r.program cLt.2) = some oL)
    (hrs : r.RotSides) (hne : ∀ p < r.program.length, r.program.word p ≠ [])
    (hrot : ∀ W w, ∃ x y, (K.transport W w true).src = x :: W ∧ (K.transport W w true).tgt = W ++ [y]) :
    SideSpec Cat r.program 𝐥 K i 0 3 𝐘 (itemsWord r.program cR.1) (itemsWord r.program cRt.2) oR ∧
    SideSpec Cat r.program 𝐥 K i 1 2 𝐘 (itemsWord r.program cL.1) (itemsWord r.program cLt.2) oL ∧
    RotSideWires oR cR.1 cRt.2 ∧ RotSideWires oL cL.1 cLt.2 ∧
    (∀ s ∈ oR, RotInclForm Cat r.program s) ∧ (∀ s ∈ oL, RotInclForm Cat r.program s) ∧
    (∀ s ∈ oR, RotAdjForm Cat r.program s) ∧ (∀ s ∈ oL, RotAdjForm Cat r.program s) := by
  have sR := rotSidePieces_spec Cat r.program 𝐥 hppR
  have sL := rotSidePieces_spec Cat r.program 𝐥 hppL
  have hw : RotSideWires oR cR.1 cRt.2 ∧ RotSideWires oL cL.1 cLt.2 := by
    by_cases hnodes : cJ.1.all (itemIsNode r.program) = true
    · have ha : RotNodeAt K r i tR tL j k cJ cR cL cLt cRt :=
        ⟨by rw [List.getD_eq_getElem?_getD, he]; rfl, lR, lL, lJ, hR, hL, hJ, hcJ, hcR, hcL, hcLt, hcRt, hnodes⟩
      obtain ⟨⟨hr, er⟩, hl, el⟩ := rotSide_wire Cat K hrs hne hrot cJ cR cL cLt cRt ha oR oL sR sL
      exact ⟨⟨er, hr⟩, el, hl⟩
    · obtain ⟨hr, hl⟩ := hrs i tR tL j k he
      exact ⟨wires_of_side_items sR (rotSide_items K hr hne hrot hR hcR hcRt),
        wires_of_side_items sL (rotSide_items K hl hne hrot hL hcL hcLt)⟩
  refine ⟨sR, sL, hw.1, hw.2, ?_, ?_, ?_, ?_⟩
  · intro s hs
    have h : oR = some s := hs
    rw [h] at sR
    exact rotInclForm_of_sideSpec Cat K he (by decide) sR
  · intro s hs
    have h : oL = some s := hs
    rw [h] at sL
    exact rotInclForm_of_sideSpec Cat K he (by decide) sL
  · intro s hs
    have h : oR = some s := hs
    rw [h] at sR
    exact rotAdjForm_of_sideSpec Cat K he (by decide) sR
  · intro s hs
    have h : oL = some s := hs
    rw [h] at sL
    exact rotAdjForm_of_sideSpec Cat K he (by decide) sL


end SymPlGH.Paper.Section14Record
