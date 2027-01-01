module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellSlotTwistWords
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamCellLifts
public import SymPlGH.Evaluation.Odd.Chains.WordTwistTransport
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# Maps of words of the cell carried by the twisted unitaries, from the family (Section 15)

See Section 15.

The letters `W`, `Wᵛ` of the family at the slots of the cell and of the cell have equal readings and the same twisted
unitaries under a slot permutation (`famCellLetterTwist_heq`). Hence maps of the family carried by the twisted unitaries
of its words give, along the equal readings, maps of words of the cell carried by the twisted unitaries of the cell
(`twCarried_of_fam`). This carries the slot action on the lifts of the family (`LiftTwist`) to the cell.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.passcY Notation.LObjY Notation.AlphY Notation.RngY Notation.CBaseY
  Notation.jCY Notation.TrWY Notation.ExtCY_2 Notation.EDagY Notation.BTw_BWd_etc Notation.uLC_WTw Notation.FmY
  Notation.c0Y Notation.ExtF Notation.uLY Notation.hLY Notation.hWY

variable (g : SlotPerm (S.outer.slotCount Y.O.sort))

/-- **The twisted unitaries of the letters of the family at the slots of the cell are those of the cell.** -/
theorem famCellLetterTwist_heq (b : Bool) : HEq (uLY b) (Y.cellLetterTwist g b) := by
  cases b <;> rfl

/-- **Maps of the family carried by the twisted unitaries of its words give carried maps of words of the cell**
(Lemma 13.27): for maps `φ`, `φ'` of words of the cell whose realizations agree along the equal readings with maps `ψ`,
`ψ'` of the family, `W_V ψ = ψ' W_U` with the twisted unitaries of the family gives `TwCarried g φ φ'`. -/
theorem twCarried_of_fam {U V : Detectors.Alpha.AWords (LObjY)}
    {φ φ' : Detectors.Alpha.aread (LObjY) U ⟶ Detectors.Alpha.aread (LObjY) V}
    {ψ ψ' : (ExtF).wordObj ((AlphY).rword U) ⟶ (ExtF).wordObj ((AlphY).rword V)}
    (h : HomTr ((hWY) ((AlphY).rword U)) ((hWY) ((AlphY).rword V)) ψ.hom ((AlphY).realize φ).hom)
    (h' : HomTr ((hWY) ((AlphY).rword U)) ((hWY) ((AlphY).rword V)) ψ'.hom ((AlphY).realize φ').hom)
    (hF : (BimCat.wordTwist (ExtF) (ExtF) (uLY) ((AlphY).rword V)).U * BimCat.mat ψ.hom =
      BimCat.mat ψ'.hom * (BimCat.wordTwist (ExtF) (ExtF) (uLY) ((AlphY).rword U)).U) :
    Y.TwCarried g φ φ' :=
  (BimCat.carried_iff_of_homTr ((hWY) ((AlphY).rword U)) ((hWY) ((AlphY).rword V))
    (BimCat.wordTwist_heq (ExtF) (ExtCY) (hLY) (uLY) (Y.cellLetterTwist g) (Y.famCellLetterTwist_heq g)
      ((AlphY).rword U))
    (BimCat.wordTwist_heq (ExtF) (ExtCY) (hLY) (uLY) (Y.cellLetterTwist g) (Y.famCellLetterTwist_heq g)
      ((AlphY).rword V)) h h').1 hF

end RNatCell

end SymPlGH.Evaluation.Odd.Record
