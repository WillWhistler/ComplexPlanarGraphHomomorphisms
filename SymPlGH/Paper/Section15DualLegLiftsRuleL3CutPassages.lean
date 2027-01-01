module

public import SymPlGH.Paper.Section15StepsLiftsRuleL3CutPassages
public import SymPlGH.Paper.Section15StepsLiftsJunctionsAtPlace
public import SymPlGH.Paper.Section15StepsBothSidesJunctionRows
public import SymPlGH.Evaluation.Odd.Record.PinCable
public import SymPlGH.Paper.Section15StepsBothSidesContractionK'
public import SymPlGH.Paper.Section15StepsLiftsHostSupplyKeepsGen
public import SymPlGH.Paper.Section15StepsLiftsJunctionsAtPlaceGen
public import SymPlGH.Paper.Section15StepsLiftsLawsGen


/-!
# Lemma 15.17(a): the cut passages of a string and of an object at the strings `T^c` of the dual leg

At the charts of the shore with the dual leg in the place of the leg, for passages of the fine classes through the
strings of the dual leg returning to the place, the compressed cut passages (`cutComp`):

* `GradeZeroRangeGen.passAt_cutK'`: the passage of an object of grade zero through `T^c` is its compressed cut
  passage;
* `returning_proj_atK'`, `cutComp_unitary_atK'`: the projection of a string returning to the place is an orthogonal
  projection, and the compressed cut passage is unitary on it, for a range that it keeps;
* `cutComp_junctionK'`: the compressed cut passages pass the junctions at the place (Lemma 15.38, (7g)).

Paper: Lemma 15.17(a); Lemmas 15.38, 15.43.
-/

@[expose] public section

attribute [local simp] Function.swap



noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.TwoSorted SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Fine MarkedRectangularOperator
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid


section Object

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {d : FineCodeData M.X charts.right charts.left}
  {N : ℕ} {sort : Fin N → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  {FP : ∀ T : List Bool, FinePasses (dualLegCharts M) sort (shoreFineWires M d) pc (padded T)}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort

/-- The passage of an object of grade zero through `T^c`, cut to `T^c`, is the cut compressed passage of its
string. -/
theorem GradeZeroRangeGen.passAt_cutK' (X : GradeZeroRangeGen M (dualLegCharts M) d sort pc FP) {T : List Bool}
    (W : FinePasses (dualLegCharts M) sort (shoreFineWires M d) pc T) :
    X.passAt W * ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ returning (dualLegCharts M) sort pc T) =
      cutComp d X.word X.incl (finePassOfGen W) (returning (dualLegCharts M) sort pc T) := rfl

/-- The projection of a string returning to the place is an orthogonal projection. -/
theorem returning_proj_atK' {T : List Bool} (W : FinePasses (dualLegCharts M) sort (shoreFineWires M d) pc T) :
    (returning (dualLegCharts M) sort pc T)ᴴ = returning (dualLegCharts M) sort pc T ∧
      returning (dualLegCharts M) sort pc T * returning (dualLegCharts M) sort pc T =
        returning (dualLegCharts M) sort pc T := by
  haveI : Nonempty (fineWire d false) := FineCodeData.nonempty d false
  exact (finePassOf_onRangeGen W false).proj

/-- The cut compressed passage through `T^c` is unitary on `T^c`, for a range that it keeps. -/
theorem cutComp_unitary_atK' {L : List FineLetter} {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {ι : Matrix (stringWire d L) Xo ℂ} (hι : ιᴴ * ι = 1) {T : List Bool}
    (W : FinePasses (dualLegCharts M) sort (shoreFineWires M d) pc T)
    (hk : CutKeeps d L ι (finePassOfGen W) (returning (dualLegCharts M) sort pc T)) :
    (cutComp d L ι (finePassOfGen W) (returning (dualLegCharts M) sort pc T))ᴴ *
        cutComp d L ι (finePassOfGen W) (returning (dualLegCharts M) sort pc T) =
      (1 : Matrix Xo Xo ℂ) ⊗ₖ returning (dualLegCharts M) sort pc T ∧
    cutComp d L ι (finePassOfGen W) (returning (dualLegCharts M) sort pc T) *
        (cutComp d L ι (finePassOfGen W) (returning (dualLegCharts M) sort pc T))ᴴ =
      returning (dualLegCharts M) sort pc T ⊗ₖ (1 : Matrix Xo Xo ℂ) :=
  cutComp_unitary d hι (finePassOf_onRangeGen W) (returning_proj_atK' W) hk

/-- **The cut compressed passages pass the junctions at the place** (Lemma 15.38, (7g), a junction at the place):
`c_{T T'} (1 ⊗ ε (T^c ⊗ T'^c)) = (ε (T^c ⊗ T'^c) ⊗ 1)(c_T then c_{T'})`, for passages of the fine classes that pass
them and a range that the cut passage through `T^c` keeps. -/
theorem cutComp_junctionK' (hpc : IsPlace M sort pc)
    {FPc : ∀ T : List Bool, FinePasses (dualLegCharts M) sort (shoreFineWires M d) pc T}
    (hJ : PassesJunctionsAtPlaceGen M (dualLegCharts M) sort pc FPc) {L : List FineLetter} {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {ι : Matrix (stringWire d L) Xo ℂ} (hι : ιᴴ * ι = 1) (T T' : List Bool)
    (hk : CutKeeps d L ι (finePassOfGen (FPc T)) (returning (dualLegCharts M) sort pc T)) :
    cutComp d L ι (finePassOfGen (FPc (T ++ T'))) (returning (dualLegCharts M) sort pc (T ++ T')) *
        ((1 : Matrix Xo Xo ℂ) ⊗ₖ junctionCutGen M (dualLegCharts M) sort pc T T') =
      (junctionCutGen M (dualLegCharts M) sort pc T T' ⊗ₖ (1 : Matrix Xo Xo ℂ)) *
        successiveCarrierPassage (cutComp d L ι (finePassOfGen (FPc T)) (returning (dualLegCharts M) sort pc T))
          (cutComp d L ι (finePassOfGen (FPc T')) (returning (dualLegCharts M) sort pc T')) := by
  refine succ_of_passesHostMap ?_
  have hQ := returning_proj_atK' (FPc T)
  have hQ' := returning_proj_atK' (FPc T')
  refine cutComp_passes d hι _ _ _ (junctionCutGen M (dualLegCharts M) sort pc T T') (fun b => (finePassOf_onRangeGen (FPc T) b).hostSupply_herm)
    (fun b => (finePassOf_onRangeGen (FPc T') b).hostSupply_herm)
    (fun b => (finePassOf_onRangeGen (FPc (T ++ T')) b).hostSupply_herm) hk
    (fun b => passesHostMap_of_succ (hJ b T T')) ?_
  unfold junctionCutGen
  rw [returning_junctionCut_placeK' M sort pc hpc T T', Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hQ.2, hQ'.2]

end Object

end SymPlGH.Paper.Section15Steps
