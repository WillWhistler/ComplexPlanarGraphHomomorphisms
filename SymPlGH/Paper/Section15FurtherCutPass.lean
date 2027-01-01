module

public import SymPlGH.Paper.Section15Lemma1571ClosedSelector

/-!
# Passing the centre selectors through the doubled wire

The two insertions of the centre into the pair algebra are lifted maps.
Naturality through the two legs passes to the adjoint by unitarity.
The one-leg selector formula then gives the passage of left multiplication
by the selector through the doubled carrier.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Family

open SymPlGH.Evaluation.Odd.Codes

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Wc" => partCFamily M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "ZW" => centreWithProduct M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "JW" => pairLoopsWithProduct M xfer roots conj keep positive d hpc true

set_option quotPrecheck false in
set_option hygiene false in
local notation "Vc" => doubledCarrier M xfer roots conj keep positive d lxfer hpc

/-- The passage through the two legs is natural for the adjoint of the lift
of either insertion from the centre into the pair algebra. -/
private theorem doubledCarrier_pass_lift_adj
    {f₀ : Matrix (JW).B.X.Xo (ZW).B.X.Xo ℂ} (hf : ∃ c : ℂ, c ≠ 0 ∧ F0Map (ZW).B.X (JW).B.X (c • f₀))
    (fl : Matrix (JW).B.L (ZW).B.L ℂ) (hfl : IsLiftOf (ZW).B.base (JW).B.base f₀ fl) :
    MatrixPassNatural ((Vc).pass pieceSort) ((Vc).pass centreSortJ)
      (fl : Matrix ((Fp).code pieceSort).H ((Fp).code centreSortJ).H ℂ)ᴴ := by
  have hn := bundlePassB_natural_F0_smul M xfer roots conj keep positive d lxfer hpc (ZW).B (JW).B
    hf fl hfl [false, true]
  have hZ := bundlePass_unitary (shoreFamily_mixedLiteral (M := M)) (ZW).B.base [false, true]
  have hJ := bundlePass_unitary (shoreFamily_mixedLiteral (M := M)) (JW).B.base [false, true]
  exact MatrixPassNatural.adjoint
    (source := bundlePassB M xfer roots conj keep positive d (ZW).B [false, true])
    (target := bundlePassB M xfer roots conj keep positive d (JW).B [false, true]) hn hZ.2 hJ.1

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

/-- Left multiplication by the selector for the first centre label passes
through the doubled carrier. -/
theorem centreLabelFirst_selector_doubled_pass (x : Cs.X pieceSort) (i : Cs.X centreSortJ) :
    MatrixPassNatural (R.carrierPass (Vc)) (R.carrierPass (Vc))
      (leftMulR (frobRegAlg R)
        (centreJointSelector R (centreJLiftJ M xfer roots conj keep positive d hpc lxfer) i x)) := by
  have hf := centreLeftMap_F0 (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
    (positive := positive) (d := d) (hpc := hpc)
  have hl := centreJLift_isLift M xfer roots conj keep positive d hpc
  have hline := joint_lift_line_natural M xfer roots conj keep positive d lxfer (Wc)
    (Sum.inr (Sum.inl ())) (Sum.inr (Sum.inr true)) hf (centreJLiftJ M xfer roots conj keep positive d hpc lxfer) hl
  exact centreSelector_pass_of R (partC_code_P M xfer roots conj keep positive d hpc lxfer)
    (centreJLiftJ M xfer roots conj keep positive d hpc lxfer) hline i x (Vc)
    (doubledCarrier_pass_lift_adj M xfer roots conj keep positive d lxfer hpc hf _ hl)

/-- Left multiplication by the selector for the second centre label passes
through the doubled carrier. -/
theorem centreLabelSecond_selector_doubled_pass (x : Cs.X pieceSort) (i : Cs.X centreSortJ) :
    MatrixPassNatural (R.carrierPass (Vc)) (R.carrierPass (Vc))
      (leftMulR (frobRegAlg R)
        (centreJointSelector R (centreRightLiftJ M xfer roots conj keep positive d lxfer hpc) i x)) := by
  have hf := centreRightMap_F0 (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
    (positive := positive) (d := d) (hpc := hpc)
  have hl := centreRightLift_isLift M xfer roots conj keep positive d hpc
  have hline := joint_lift_line_natural M xfer roots conj keep positive d lxfer (Wc)
    (Sum.inr (Sum.inl ())) (Sum.inr (Sum.inr true)) hf (centreRightLiftJ M xfer roots conj keep positive d lxfer hpc) hl
  exact centreSelector_pass_of R (partC_code_P M xfer roots conj keep positive d hpc lxfer)
    (centreRightLiftJ M xfer roots conj keep positive d lxfer hpc) hline i x (Vc)
    (doubledCarrier_pass_lift_adj M xfer roots conj keep positive d lxfer hpc hf _ hl)

end Family


end SymPlGH.Paper.Section15Steps
