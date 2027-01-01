module

public import SymPlGH.Paper.Section15Lemma1571ClosedSelector
public import SymPlGH.Paper.Section15FurtherCutProjection
public import SymPlGH.Paper.Section15FurtherCutPass

/-! The further cuts by the two numbered centre labels of Lemma 15.69. -/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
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
local notation "ρ" => pieceAction M xfer roots conj keep positive d lxfer hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "DW" => strType q [false, true]

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "GG" => pieceProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "LC" => leftCut M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "NL" => numLeft M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Q₁" => centreLabelFirst M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Q₂" => centreLabelSecond M xfer roots conj keep positive d lxfer hpc R


variable (hper : 2 < period)

local notation "LE" => leftEndProj M xfer roots conj keep positive d lxfer hpc R
local notation "DR" => DoubledNumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R


local notation "RE" => rightEndProj M xfer roots conj keep positive d lxfer hpc R
local notation "NR" => numRight M xfer roots conj keep positive d lxfer hpc R
local notation "CP" => R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
local notation "LL" => liftL M xfer roots conj keep positive d hpc k
local notation "IW" => IsWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R
local notation "LW" => wordLeft M xfer roots conj keep positive d lxfer hpc R
local notation "A" => frobRegAlg R
local notation "NZ" => NumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R
local notation "INC" => InNumberedC M xfer roots conj keep positive d lxfer Wc R

set_option maxHeartbeats 2000000

/-- Information before taking the partial traces of the compressed piece. -/
def FurtherCutSelector (O : OuterOpening (shoreFamily M)) (x : Cs.X pieceSort)
    (Q : Matrix (Fin k × DW) (Fin k × DW) ℂ) : Prop :=
  DR Q ∧ Qᴴ = Q ∧ Q * Q = Q ∧ GG x * Q = Q * GG x ∧
  ∃ g : Fin k → ℂ, INC O g ∧ Q * GG x = NL g * GG x ∧
    MatrixPassNatural CP CP (leftMulR A g)

theorem centreLabelFirst_further_selector (O : OuterOpening (shoreFamily M)) (x : Cs.X pieceSort)
    (i : Cs.X centreSortJ) :
    FurtherCutSelector M xfer roots conj keep positive d lxfer hpc R hper O x (Q₁ i) := by
  have hρ := pieceAction_placeAction M xfer roots conj keep positive d lxfer hpc
  have hP := partC_code_P M xfer roots conj keep positive d hpc lxfer
  have hZ : ((Fp).code centreSortJ).PlaceAction (actionThrough (K := (ZW).code) (K' := (JW).code)
      (centreJLift M xfer roots conj keep positive d hpc) (ρ)) :=
    bundleCode_placeAction_through (W := (ZW)) (W' := (JW)) hρ
    (centreJLift_isLift M xfer roots conj keep positive d hpc)
    centreLeftMap_mul centreLeftMap_unit centreLeftMap_frob
  have hline := joint_lift_line_natural M xfer roots conj keep positive d lxfer (Wc)
    (Sum.inr (Sum.inl ())) (Sum.inr (Sum.inr true))
    (centreLeftMap_F0 (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) (hpc := hpc)) (centreJLiftJ M xfer roots conj keep positive d hpc lxfer)
    (centreJLift_isLift M xfer roots conj keep positive d hpc)
  obtain ⟨hgc, hsel, hcomm⟩ := centreSelectorLeft_of R hP (centreJLiftJ M xfer roots conj keep positive d hpc lxfer)
    hline hρ hZ i x
  have hrev := centreSelectorRight_of R hP (centreJLiftJ M xfer roots conj keep positive d hpc lxfer)
    hline hρ hZ i x
  refine ⟨(Lemma1517Stubs.centreLabelProj_realisable M xfer roots conj keep positive d lxfer hpc hper R i),
    R.openedProj_conjTranspose hZ i, R.openedProj_mul_self hZ i,
    hrev.trans (hcomm.symm.trans hsel.symm), _,
    (inNumberedC_iff M xfer roots conj keep positive d lxfer Wc R O _).mpr ⟨hgc, ?_⟩,
    hsel, centreLabelFirst_selector_doubled_pass M xfer roots conj keep positive d lxfer hpc R x i⟩
  exact (fun B => centreSelector_pass_of R hP (centreJLiftJ M xfer roots conj keep positive d hpc lxfer) hline i x _
      (bundleJointCarrier_pass_lift_adj M xfer roots conj keep positive d lxfer hpc
        (centreLeftMap_F0 (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
          (positive := positive) (d := d) (hpc := hpc)) _ (centreJLift_isLift M xfer roots conj keep positive d hpc) B))

theorem centreLabelSecond_further_selector (O : OuterOpening (shoreFamily M)) (x : Cs.X pieceSort)
    (j : Cs.X centreSortJ) :
    FurtherCutSelector M xfer roots conj keep positive d lxfer hpc R hper O x (Q₂ j) := by
  have hρ := pieceAction_placeAction M xfer roots conj keep positive d lxfer hpc
  have hP := partC_code_P M xfer roots conj keep positive d hpc lxfer
  have hZ : ((Fp).code centreSortJ).PlaceAction (actionThrough (K := (ZW).code) (K' := (JW).code)
      (centreRightLift M xfer roots conj keep positive d hpc) (ρ)) :=
    bundleCode_placeAction_through (W := (ZW)) (W' := (JW)) hρ
    (centreRightLift_isLift M xfer roots conj keep positive d hpc)
    centreRightMap_mul centreRightMap_unit centreRightMap_frob
  have hline := joint_lift_line_natural M xfer roots conj keep positive d lxfer (Wc)
    (Sum.inr (Sum.inl ())) (Sum.inr (Sum.inr true))
    (centreRightMap_F0 (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) (hpc := hpc)) (centreRightLiftJ M xfer roots conj keep positive d lxfer hpc)
    (centreRightLift_isLift M xfer roots conj keep positive d hpc)
  obtain ⟨hgc, hsel, hcomm⟩ := centreSelectorLeft_of R hP (centreRightLiftJ M xfer roots conj keep positive d lxfer hpc)
    hline hρ hZ j x
  have hrev := centreSelectorRight_of R hP (centreRightLiftJ M xfer roots conj keep positive d lxfer hpc)
    hline hρ hZ j x
  refine ⟨(centreLabelSecond_realisable M xfer roots conj keep positive d lxfer hpc R hper j),
    R.openedProj_conjTranspose hZ j, R.openedProj_mul_self hZ j,
    hrev.trans (hcomm.symm.trans hsel.symm), _,
    (inNumberedC_iff M xfer roots conj keep positive d lxfer Wc R O _).mpr ⟨hgc, ?_⟩,
    hsel, centreLabelSecond_selector_doubled_pass M xfer roots conj keep positive d lxfer hpc R x j⟩
  exact (fun B => centreSelector_pass_of R hP (centreRightLiftJ M xfer roots conj keep positive d lxfer hpc) hline j x _
      (bundleJointCarrier_pass_lift_adj M xfer roots conj keep positive d lxfer hpc
        (centreRightMap_F0 (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
          (positive := positive) (d := d) (hpc := hpc)) _ (centreRightLift_isLift M xfer roots conj keep positive d hpc)
        B))

end Family

end SymPlGH.Paper.Section15Steps
