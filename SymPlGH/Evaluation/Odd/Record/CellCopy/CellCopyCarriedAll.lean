module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellVacRealTwist

/-!
# Every letter of a cell carried to every position pair (Section 15)

Lemmas 13.27 and 15.17: the identities of the wires, the
probes and the vacuum lifts of the cell are carried to every position pair `c` (`carriedAt_id_letter`), the vacuum lifts
of the shores of the cell and of `c` being intertwined by the slot exchange of `c` (`vacRealTwist_exch`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

/-- **Every letter of the cell is carried to every position pair** (Lemma 15.17). -/
theorem carriedAt_id_letter_exch (c : Fin (Y.M.outerFamily.slotCount Y.O.sort false) ×
    Fin (Y.M.outerFamily.slotCount Y.O.sort true)) (l : Bool ⊕ (Bool ⊕ Bool)) :
    CarriedAt Y c (@CategoryStruct.id (Detectors.Alpha.AWords (cellLObj Y.M Y.xfer Y.O (corner_one Y.O.res)
        (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR)
        (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL)
        (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj
        Y.keep Y.roots Y.d Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw)) _
        (FreeMonoidalCategory.of l))
      (𝟙 (copyWordAt Y c (FreeMonoidalCategory.of l))) :=
  carriedAt_id_letter Y c (vacRealTwist_exch Y c) l

end RNatCell

end SymPlGH.Evaluation.Odd.Record
