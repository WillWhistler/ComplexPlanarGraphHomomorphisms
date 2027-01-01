module

public import SymPlGH.Paper.Section15Lemma1571ClosedCentral
public import SymPlGH.Paper.Section15PiecesChartUnitBetween
public import SymPlGH.Paper.Section15PiecesGradeCentreRealisable

/-!
# Scalarity of the two centre labels on a cut piece

For a selector with Q G = (L(g) ⊗ 1) G, the partial trace of Q G
realises the multiplication by g times the left endpoint of G.
This suffices to test scalarity on the piece.
-/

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
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "B₀" => chartSlices M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "DW" => strType q [false, true]

set_option quotPrecheck false in
set_option hygiene false in
local notation "BA" => gradeZeroAlgBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "ZB" => centreBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "uu" => zeroAlgU M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "F₁" => chartDualFactor M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "F₂" => chartWireFactor M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "rr" => centreZeroAlgActF M xfer roots conj keep positive d lxfer hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "cc" => bundleCross M xfer roots conj keep positive d (ZB) (BA)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Bsl" => chartSliceArray (B₀)

set_option quotPrecheck false in
set_option hygiene false in
local notation "s₀" => zeroAlgPairSplit M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "W₀" => ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ uu)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Iₕ" => (1 : Matrix (BA).L (BA).L ℂ)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Iᵧ" => (1 : Matrix DW DW ℂ)

set_option quotPrecheck false in
set_option hygiene false in
local notation "T₀" => chartActBeside (Fin k)
  (chartSliceArray (fun p : (BA).L × (BA).L => F₁ p.1 * F₂ p.2))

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
local notation "Ch" => pieceChartN M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Dom" => chartDomain M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Pcut" => chartDomainProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "A₀" => zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "V₀" => zeroAlgAfter M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Q₁" => centreLabelFirst M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Q₂" => centreLabelSecond M xfer roots conj keep positive d lxfer hpc R


variable (hper : 2 < period)

local notation "CLS" => ClosedLiftDiagramsScalarOn M xfer roots conj keep positive d lxfer hpc hper R
local notation "LE" => leftEndProj M xfer roots conj keep positive d lxfer hpc R
local notation "DR" => DoubledNumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R

/-- Opening the right insertion of the centre gives a realisable label projection. -/
theorem centreLabelSecond_realisable (j : Cs.X centreSortJ) : DR (Q₂ j) :=
  actionOpenedProj_realisable M xfer roots conj keep positive d lxfer hpc hper R (Sum.inr (Sum.inr (Sum.inl ())))
    (partC_through_project M xfer roots conj keep positive d hpc lxfer (Sum.inr (Sum.inl ()))
      (centreRightMap M xfer roots conj keep positive d hpc) (centreRightLift M xfer roots conj keep positive d hpc)
      (centreRightMap_F0 (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
        (positive := positive) (d := d) (hpc := hpc)) (centreRightLift_isLift M xfer roots conj keep positive d hpc)
      centreRightMap_mul centreRightMap_unit centreRightMap_frob
      (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
      (pieceAction_placeAction M xfer roots conj keep positive d lxfer hpc)
      (pieceAction_natural_all M xfer roots conj keep positive d lxfer hpc) Cs R).2
    (partCActionThrough_realisable M xfer roots conj keep positive d lxfer hpc hper (Sum.inr (Sum.inl ()))
      (let ⟨c, hc, h⟩ := centreRightMap_F0 (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
        (positive := positive) (d := d) (hpc := hpc); ⟨c, hc, F0MapC.ofF0Map h⟩)
      (centreRightLift M xfer roots conj keep positive d hpc) (centreRightLift_isLift M xfer roots conj keep positive d hpc))
    j

/-- The partial trace of the realisable product tests a selector on its actual support. -/
theorem cutPiece_scalar_of_printed_selector (O : OuterOpening (shoreFamily M)) (x : Cs.X pieceSort) {e : Fin k → ℂ}
    (hdiag : CLS e) {r : ℂ} (hr : r ≠ 0)
    (hR : Codes.ptrR (GG x) = r • leftMulR (frobRegAlg R) (LE (GG x)))
    (Q : Matrix (Fin k × DW) (Fin k × DW) ℂ) (g : Fin k → ℂ)
    (hQ : DR Q)
    (hgc : leftMulR (frobRegAlg R) g = rightMulR (frobRegAlg R) g)
    (hsel : Q * GG x = (leftMulR (frobRegAlg R) g ⊗ₖ (1 : Matrix DW DW ℂ)) * GG x)
    (hQe : Q * NL e = NL e * Q)
    (hpass : ∀ B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
        (positive := positive) (d := d) hpc,
      MatrixPassNatural (R.carrierPass (bundleJointCarrier lxfer (Wc) B))
        (R.carrierPass (bundleJointCarrier lxfer (Wc) B)) (leftMulR (frobRegAlg R) g)) :
    ∃ c : ℂ, Q * LC e (GG x) = c • LC e (GG x) := by
  have hA := frobRegAlg_assoc R

  set s := LE (GG x)
  have hgC := (inNumberedC_iff M xfer roots conj keep positive d lxfer Wc R O g).mpr ⟨hgc, hpass⟩
  have hsC := realisableCentralProj_inNumberedC M xfer roots conj keep positive d lxfer hpc hper R O
    (leftEndProj_realisable M xfer roots conj keep positive d lxfer hpc hper R x)
  have hzC := (inNumberedC_algebra M xfer roots conj keep positive d lxfer Wc R O).2.2.2.2.1 g s hgC hsC
  have hreal : DR (Q * GG x) :=
    liftNumberingRealisable_mul M xfer roots conj keep positive d lxfer hpc hper R hQ
      (pieceProj_realisable M xfer roots conj keep positive d lxfer hpc hper R x)
  have hptr := partialTraceNum_realisable M xfer roots conj keep positive d lxfer hpc hper R hreal
  have hz : NumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R
      (leftMulR (frobRegAlg R) (regAlgProd (frobRegAlg R) g s)) := by
    have heq : r⁻¹ • Codes.ptrR (Q * GG x) = leftMulR (frobRegAlg R) (regAlgProd (frobRegAlg R) g s) := by
      rw [hsel, codes_ptrR_kron_one_mul, hR, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hr,
        one_smul, leftMulR_regAlgProd _ hA]
    rw [← heq]
    exact numberingRealisable_smul M xfer roots conj keep positive d lxfer hpc hper R hptr (inv_ne_zero hr)
  obtain ⟨c, hce⟩ := hdiag _ hzC.1 (Submodule.subset_span
    (wordLeft_nil_isWordLiftMap_of_numbering M xfer roots conj keep positive d lxfer hpc hper R O hzC hz))
  have hfix : NL s * GG x = GG x :=
    (leftEndProj_spec M xfer roots conj keep positive d lxfer hpc R (GG x)).2.1
  have hsel' : Q * GG x = NL (regAlgProd (frobRegAlg R) g s) * GG x := by
    rw [hsel]
    unfold numLeft at *
    rw [leftMulR_regAlgProd _ hA, ← Matrix.mul_one (1 : Matrix DW DW ℂ), Matrix.mul_kronecker_mul,
      Matrix.mul_assoc, hfix, Matrix.mul_one]
  refine ⟨c, ?_⟩
  have hLg : NL e * NL (regAlgProd (frobRegAlg R) g s) = c • NL e := by
    unfold numLeft
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, ← leftMulR_regAlgProd _ hA, hce, leftMulR_smul',
      Matrix.smul_kronecker]
  unfold leftCut
  rw [← Matrix.mul_assoc, hQe, Matrix.mul_assoc, hsel', ← Matrix.mul_assoc, hLg, Matrix.smul_mul]

/-- The label of the centre numbered `i`, at the first letter, is a scalar on the cut piece. -/
theorem centreLabelFirst_leftCut_scalar_of_printed (O : OuterOpening (shoreFamily M)) (x : Cs.X pieceSort) (i : Cs.X centreSortJ) {e : Fin k → ℂ}
    (hdiag : CLS e) {r : ℂ} (hr : r ≠ 0)
    (hR : Codes.ptrR (GG x) = r • leftMulR (frobRegAlg R) (LE (GG x))) :
    ∃ c : ℂ, Q₁ i * LC e (GG x) = c • LC e (GG x) := by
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
  obtain ⟨hgc, hsel, -⟩ := centreSelectorLeft_of R hP (centreJLiftJ M xfer roots conj keep positive d hpc lxfer)
    hline hρ hZ i x
  exact cutPiece_scalar_of_printed_selector M xfer roots conj keep positive d lxfer hpc R hper O x hdiag hr hR _ _
    (Lemma1517Stubs.centreLabelProj_realisable M xfer roots conj keep positive d lxfer hpc hper R i) hgc hsel
    (openedProj_leftMulM_comm R hZ i e).symm
    (fun B => centreSelector_pass_of R hP (centreJLiftJ M xfer roots conj keep positive d hpc lxfer) hline i x _
      (bundleJointCarrier_pass_lift_adj M xfer roots conj keep positive d lxfer hpc
        (centreLeftMap_F0 (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
          (positive := positive) (d := d) (hpc := hpc)) _ (centreJLift_isLift M xfer roots conj keep positive d hpc) B))

/-- The label of the centre numbered `j`, at the second letter, is a scalar on the cut piece. -/
theorem centreLabelSecond_leftCut_scalar_of_printed (O : OuterOpening (shoreFamily M)) (x : Cs.X pieceSort) (j : Cs.X centreSortJ) {e : Fin k → ℂ}
    (hdiag : CLS e) {r : ℂ} (hr : r ≠ 0)
    (hR : Codes.ptrR (GG x) = r • leftMulR (frobRegAlg R) (LE (GG x))) :
    ∃ c : ℂ, Q₂ j * LC e (GG x) = c • LC e (GG x) := by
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
  obtain ⟨hgc, hsel, -⟩ := centreSelectorLeft_of R hP (centreRightLiftJ M xfer roots conj keep positive d lxfer hpc)
    hline hρ hZ j x
  exact cutPiece_scalar_of_printed_selector M xfer roots conj keep positive d lxfer hpc R hper O x hdiag hr hR _ _
    (centreLabelSecond_realisable M xfer roots conj keep positive d lxfer hpc R hper j) hgc hsel
    (openedProj_leftMulM_comm R hZ j e).symm
    (fun B => centreSelector_pass_of R hP (centreRightLiftJ M xfer roots conj keep positive d lxfer hpc) hline j x _
      (bundleJointCarrier_pass_lift_adj M xfer roots conj keep positive d lxfer hpc
        (centreRightMap_F0 (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
          (positive := positive) (d := d) (hpc := hpc)) _ (centreRightLift_isLift M xfer roots conj keep positive d hpc)
        B))

end Family

end SymPlGH.Paper.Section15Steps
