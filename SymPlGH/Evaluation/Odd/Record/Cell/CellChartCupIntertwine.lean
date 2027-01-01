module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellVacChartStar
public import SymPlGH.Decision.Spaces.Pair.ChartCupIntertwineR
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The chart of the twisted vacuum intertwines the Frobenius cups (Lemma 15.17)

Lemma 15.17.

At the cell, with `ψ` the chart of the twisted vacuum into `W Wᵛ`, `m₀`, `η₀` the unscaled product and unit of the
twisted vacuum and the pairing of `W` with `Wᵛ` by the contraction and the unit of `W.dualEnd s`:

* `RNatCell.cellVacChart_unit_fixed`: the image `η₀ ψ` of the unit is fixed by the involution of `W Wᵛ`;
* `RNatCell.cellVacChart_cup_intertwine`: **the cup of `W Wᵛ` bent by `ψ†` on its second leg is the cup `η₀ m₀†` of
  the twisted vacuum pushed by `ψ` on its first leg** (`chart_cup_intertwine_right`), the `*`-law of `ψ` on every
  coordinate of the twisted vacuum;
* `RNatCell.cellVacChart_midCut_cup_intertwine`: the same for `ψ` followed by the cut of the middle position of
  `W Wᵛ` by any self-adjoint endomorphism of the unit.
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
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.ExtCY_2 Notation.CrossEY Notation.MuCY Notation.VIY Notation.WY Notation.padIncl_2 Notation.padιY
  Notation.JCY Notation.SplRY_SplLY Notation.posY Notation.chiY Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2
  Notation.HutY_2 Notation.VacY Notation.Mul₀Y_2 Notation.Unit₀Y_2 Notation.HostY_2 Notation.sY Notation.dB

set_option maxHeartbeats 4000000 in
set_option linter.style.haveILetI false in
/-- **The image of the unscaled unit of the twisted vacuum is fixed by the involution of `W Wᵛ`**
(`cellVacChart_star` at the cut `Q = 1`, read through `frobRStar_pairMid`). -/
theorem cellVacChart_unit_fixed :
    letI := BimCat.endPairing (BimCat.dualEnd (WY) (sY)) (BimCat.dualEnd_snake Y.M.cellPairScale_ne)
      (BimCat.dualEnd_snakeDual Y.M.cellPairScale_ne)
    frobRStar (dB) (pairMidProd (BimCat.dualEnd (WY) (sY)).M (BimCat.dualEnd (WY) (sY)).Md)
        (η_ (BimCat.dualEnd (WY) (sY)).M (BimCat.dualEnd (WY) (sY)).Md) ((Unit₀Y).hom.hom ≫ Y.cellVacChart) =
      (Unit₀Y).hom.hom ≫ Y.cellVacChart := by
  letI := BimCat.endPairing (BimCat.dualEnd (WY) (sY)) (BimCat.dualEnd_snake Y.M.cellPairScale_ne)
    (BimCat.dualEnd_snakeDual Y.M.cellPairScale_ne)
  have hs := Y.cellVacChart_star (Q := 𝟙 _) ((dB).adjoint_id _) (by simp) (by simp)
  have h0 := frobRStar_pairMid_fixed (dB) (BimCat.dualEnd (WY) (sY)).M (BimCat.dualEnd (WY) (sY)).Md _ hs
  have e1 : ((Unit₀Y).hom.hom ≫ 𝟙 _) ≫ Y.cellVacChart = (Unit₀Y).hom.hom ≫ Y.cellVacChart :=
    congrArg (· ≫ Y.cellVacChart) (Category.comp_id _)
  exact (congrArg (frobRStar (dB) (pairMidProd (BimCat.dualEnd (WY) (sY)).M (BimCat.dualEnd (WY) (sY)).Md)
    (η_ (BimCat.dualEnd (WY) (sY)).M (BimCat.dualEnd (WY) (sY)).Md)) e1).symm.trans (h0.trans e1)

set_option maxHeartbeats 4000000 in
set_option linter.style.haveILetI false in
/-- **The chart of the twisted vacuum intertwines the Frobenius cups** (Lemma 15.17):
`u (W.dualEnd s).mul† (W Wᵛ ◁ ψ†) = η₀ m₀† (ψ ▷ H)`. -/
theorem cellVacChart_cup_intertwine :
    (BimCat.dualEnd (WY) (sY)).unit ≫ (dB).adjoint (BimCat.dualEnd (WY) (sY)).mul ≫ (_ ◁ (dB).adjoint Y.cellVacChart) =
      (Unit₀Y).hom.hom ≫ (dB).adjoint (Mul₀Y).hom.hom ≫ (Y.cellVacChart ▷ _) := by
  letI := BimCat.endPairing (BimCat.dualEnd (WY) (sY)) (BimCat.dualEnd_snake Y.M.cellPairScale_ne)
    (BimCat.dualEnd_snakeDual Y.M.cellPairScale_ne)
  have hF := Y.cellHost_unscaled
  have hcup := Y.cellVacChart_cupInvariant
  have hmul := Y.cellVacChart_mul₀
  have hiso := Y.cellVacChart_comp_adj
  have hfix := Y.cellVacChart_fixed
  have hL := Y.cellVacPos_mul_left
  have hR := Y.cellVacPos_mul_right
  have hE'a : ∀ X, (dB).adjoint (unitLeft (posY) X) = unitLeft (posY) X := fun X =>
    (unitLeft_adjoint (d := dB) _ X).trans (congrArg (fun z => unitLeft z _)
      (BimCat.adj_centralUnit _ _ (Y.M.cellPos_star Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR))))
  have hfA := pairMidProd_frobenius (dB) (BimCat.dualEnd (WY) (sY)).M (BimCat.dualEnd (WY) (sY)).Md
  have hfA' := pairMidProd_frobenius_left (dB) (BimCat.dualEnd (WY) (sY)).M (BimCat.dualEnd (WY) (sY)).Md
  have hmuA := pairMidProd_mul_unit (BimCat.dualEnd (WY) (sY)).M (BimCat.dualEnd (WY) (sY)).Md
  have humA := pairMidProd_unit_mul (BimCat.dualEnd (WY) (sY)).M (BimCat.dualEnd (WY) (sY)).Md
  have hU := Y.cellVacChart_unit_fixed
  have hRP := elemRMul_comp_range (dB) hF.2.1 (Category.id_comp _) hmul hfA hmuA (Category.id_comp _) hU
  exact chart_cup_intertwine_right (dB) hmul hiso hfix (hE'a _) hL hR rfl
    ((Category.assoc _ _ _).symm.trans (hcup.trans (Category.assoc _ _ _))) hfA' humA (Category.id_comp _) hRP

end RNatCell

end SymPlGH.Evaluation.Odd.Record
