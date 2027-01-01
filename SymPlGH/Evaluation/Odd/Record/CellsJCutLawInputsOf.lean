module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJCutCompInputs
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJEndCutPassAt
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJCableJoin

/-!
# The inputs of the laws of the comparison code on the cut range at every cell (Lemma 15.17)

Lemma 15.17 (the end cut `x ↦ t_1 κ(t_2, x)` through the controlled cup), Lemma 15.17
(the end cuts `D`, the cut range `J = (D ⊗ D) J′` actual, natural for the wires, fixing the vacuum).

At every cell, the end cut through the passage of the vacuum (`cellEndCutPass`) is read from the end cut through the
passage of a component of the fine opening (`RNatCell.jEndCutPass_reads`), fixes the vacuum, has actual cut range and
is natural for the wires; the latter has the maps of an end cut (`FineCut.vacuum_endCutPass_maps`):

* `RNatCell.jCutLawInputsOf`: **the inputs of the laws of the comparison code on the cut range at a cell**;
* `cellsJCutLawInputs_of`: the same at every cell, with no premises.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Structure

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

set_option maxHeartbeats 1000000 in
/-- **The inputs of the laws of the comparison code on the cut range at the cell** (Lemma 15.17): the
end cut through the passage of the vacuum, read from the end cut through the passage of a component of the fine
opening, fixing the vacuum, with actual cut range, natural for the wires, the latter with the maps of an end cut. -/
def jCutLawInputsOf : Y.JCutLawInputs where
  c := Y.jFineCut
  Dm := cellEndCutPass Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL)
    (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res
      Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj
        Y.keep Y.roots Y.d Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer
        Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos
  Dw := Y.jFineCut.endCutPassW Y.jEndScale
  Dc := Y.jFineCut.cEndCutPass Y.jEndScale
  facts :=
    { reads := Y.jEndCutPass_reads
      hv := cellJVacReads Y
      hcab := cellJCable_holds Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res
        Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole
        Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR)
        Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv
        Y.lxfer Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos Y.jFineCut
      hact := Y.jEndCutPass_cutRange_actual
      hvac := Y.jEndCutPass_vac
      hE := fun b => cellEndCutPassPair_objNatural Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
        (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res
        Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole
        Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec
        Y.hw Y.h_vv Y.lxfer Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos b
      maps := Y.jFineCut.vacuum_endCutPass_maps }

end RNatCell

/-- **The inputs of the laws of the comparison code on the cut range at every cell** (Lemma 15.17). -/
def cellsJCutLawInputs_of :
    ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (_ : 1 < s) (finite : C.HasFiniteRawType), D.ConjugationRoots →
        ∀ (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite),
          cell.JCutLawInputs :=
  fun _C _hs _finite _roots _pair _ _ _S cell => cell.jCutLawInputsOf

end SymPlGH.Evaluation.Odd.Record
