module

public import SymPlGH.Evaluation.Odd.Record.R.RNatCell
public import SymPlGH.Evaluation.Odd.Record.FrobNewCodes
public import SymPlGH.Evaluation.Odd.Codes.FrobFrameChain

/-!
# The slots of the cell in the regular frame of the extended family (Section 15)

Lemma 15.17, Section 13 (one
slot of each sort for each point of its code).

At the cell of a support pair (`RNatCell`) and coordinates `Cd` of the code diagrams of the family of the old and the
new codes, the slot of sort `b` numbered `j` in the outer opening is a slot of the regular frame: the point of the old
code `b` that the chain of the old reference into the regular frame places there (`FrameChain.oldPos`), numbered by
`Fintype.equivFin` as the slots of the resolved frame (`cellFrameSlot`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record.RNatCell

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S) (Cd : N.family.Coords)

/-- **The frame slot of a slot of the outer opening** (for Lemma 15.23): the slot of sort `b` numbered `j` in
the opening is the point of the old code `b` placed there by the chain of the old reference into the regular frame
(`FrameChain.oldPos`, through `Fintype.equivOfCardEq`), numbered as the slots of the resolved frame. -/
def cellFrameSlot (b : Bool) (j : Fin (Y.M.outerFamily.slotCount Y.O.sort b)) :
    Fin (Fintype.card (Cd.X (Sum.inl b))) :=
  Fintype.equivFin (Cd.X (Sum.inl b))
    ((Fintype.equivOfCardEq (FrameChain.card_old S.outer N.G N.mixed Cd Y.O b)).symm
      ⟨Y.M.outerFamily.slotAt Y.O.sort b j, Y.M.outerFamily.sort_slotAt b j⟩)

end SymPlGH.Evaluation.Odd.Record.RNatCell
