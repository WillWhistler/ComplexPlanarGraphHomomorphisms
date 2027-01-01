module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJUnitCutVac
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJEndCutPassAt
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJVacReadsCell
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJCutCode
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The two unit cuts of the comparison code at every cell (Lemma 15.17, the reading of the diagonal, Lemma 15.17)

Lemma 15.17 (the cut range of the end cuts), Lemma 15.17 (`Λ_0 = Z`).

At a cell, for any end cut `D` read from an end cut of the component `jFineCut` with the maps of an end cut (for
instance the end cut through the passage of the vacuum, `jEndCutPass_reads`), the range of the comparison code on the
cut range fixes the two unit legs on the centre: `(ρ⁻¹ ≫ (1 ⊗ η)) ≫ e_J = (e ≫ Λ) ≫ ρ⁻¹ ≫ (1 ⊗ η)`
(`RNatCell.jCutCode_firstUnitLeg`) and `(λ⁻¹ ≫ (η ⊗ 1)) ≫ e_J = (e ≫ Λ) ≫ λ⁻¹ ≫ (η ⊗ 1)`
(`RNatCell.jCutCode_secondUnitLeg`), with `e` the vacuum of the host and `Λ` the projection onto its crossed
commutant.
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

open scoped Notation.ExtCY_2 Notation.CoY Notation.etaY Notation.EvY Notation.LamY Notation.ReadsY

set_option maxHeartbeats 2000000 in
/-- **The range of the comparison code on the cut range fixes the first unit leg on the centre at the cell**
(Lemma 15.17). -/
theorem jCutCode_firstUnitLeg (Dm : (CoY) ⟶ (CoY)) (n : ℕ) (h : Y.JCutCodeLaws Dm n)
    {Dw : Y.jFineCut.strands.hostObj ⟶ Y.jFineCut.strands.hostObj} {Dc : Y.jFineCut.cHost ⟶ Y.jFineCut.cHost}
    (hr : ReadsY Dm Dw Dc) (hm : Y.jFineCut.vacuum.EndCutMaps Dw) :
    ((ρ_ (CoY)).inv ≫ (𝟙 (CoY) ⊗ₘ (etaY))) ≫ (Y.jCutCode Dm n h).e.hom =
      ((EvY) ≫ (LamY)) ≫ (ρ_ (CoY)).inv ≫ (𝟙 (CoY) ⊗ₘ (etaY)) :=
  firstUnitCut_vac_cellOf Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos
    Y.jFineCut hr (cellJVacReads Y) hm

set_option maxHeartbeats 2000000 in
/-- **The range of the comparison code on the cut range fixes the second unit leg on the centre at the cell**
(Lemma 15.17). -/
theorem jCutCode_secondUnitLeg (Dm : (CoY) ⟶ (CoY)) (n : ℕ) (h : Y.JCutCodeLaws Dm n)
    {Dw : Y.jFineCut.strands.hostObj ⟶ Y.jFineCut.strands.hostObj} {Dc : Y.jFineCut.cHost ⟶ Y.jFineCut.cHost}
    (hr : ReadsY Dm Dw Dc) (hm : Y.jFineCut.vacuum.EndCutMaps Dw) :
    ((λ_ (CoY)).inv ≫ ((etaY) ⊗ₘ 𝟙 (CoY))) ≫ (Y.jCutCode Dm n h).e.hom =
      ((EvY) ≫ (LamY)) ≫ (λ_ (CoY)).inv ≫ ((etaY) ⊗ₘ 𝟙 (CoY)) :=
  secondUnitCut_vac_cellOf Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos
    Y.jFineCut hr (cellJVacReads Y) hm

end RNatCell

end SymPlGH.Evaluation.Odd.Record
