module

public import SymPlGH.Paper.Section15PiecesChartSummandPhysical
public import SymPlGH.Paper.Section15PiecesChartClosePointTrace
public import SymPlGH.Paper.Section15PiecesChartPlaceAgreeWire
public import SymPlGH.Paper.Section15BundlesCellTurnedLaws
public import SymPlGH.Paper.Section15Lemma1572ClauseOne
public import SymPlGH.Paper.Section15PiecesLabelsCommute
public import SymPlGH.Paper.Section15PiecesT3_1572
public import SymPlGH.Evaluation.Odd.Record.R.RNatCell

/-!
# The two summands of a piece (Lemma 15.71)

For a piece `Y` (the range of the projection `G = Θ_x` of a numbered label of `J`) and a central projection `e` of
`𝒩` on which the closed diagrams of the lifts are scalars, with `eY ≠ 0`: the label of the centre numbered `i`,
acting at the first letter, cuts the piece as the multiplication by a central element `g`, the one-leg selector; the
multiplication by `g` passes the lift of every object, so it is a closed diagram, hence a scalar on `e`. So each label
of the centre, at either letter, is a scalar on the cut piece `eY`, the scalar `0` or `1`. The chart of the piece then
reads the two summands numbered `i` and `j` as the product of these two scalars, and on a pair on which the chart
does not vanish both labels fix the cut piece; that pair is unique, and the unit of `𝖠` is sent to the identity `eG`
of the cut piece.

* `chart_gram_scalar_split`, `chart_apply_of_gram_mul`: the closed Gram of a chart read
  through two intertwined actions that are scalars on the cut, and the chart read through its Gram;
* `cutPiece_scalar_of_selector`, `centreLabelFirst_leftCut_scalar`, `centreLabelSecond_leftCut_scalar`: a label of
  the centre, at either letter, is a scalar on the cut piece;
* `centreLabels_fix_cutPiece_of_active`: on a pair on which the chart does not vanish, the labels numbered `i` (first
  letter) and `j` (second letter) fix the cut piece, and the chart is unchanged by the projection onto `𝖠`;
* `chartActivePair_unique`: **exactly one pair**;
* `pieceChart_unit_between_family`, `pieceChart_unit_between`: the unit of `𝖠` is sent to `eG`.

Paper: Lemma 15.71 (the proof, *The two summands of a piece*); Lemma 15.17(b).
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

/-! ### Closed Grams through scalar actions -/

section Generic

variable {U H Y J : Type} [Fintype U] [DecidableEq U] [Fintype H] [DecidableEq H]
    [Fintype Y] [DecidableEq Y] [Fintype J] [DecidableEq J]

omit [DecidableEq U] in
/-- An action intertwined by the open chart that is a scalar on the cut is that scalar on the closed Gram. -/
theorem chart_gram_scalar_one (G : Matrix (U × Y) (U × Y) ℂ) (X : Matrix J J ℂ) (F : Matrix (U × Y) (U × Y) ℂ)
    (T : Matrix (U × Y) (J × Y) ℂ) (hX : T * (X ⊗ₖ (1 : Matrix Y Y ℂ)) = F * T) {c : ℂ} (hc : G * F = c • G) :
    ptrR (Tᴴ * G * T) * X = c • ptrR (Tᴴ * G * T) := by
  rw [← ptrR_mul_kron_one, Matrix.mul_assoc _ T, hX, ← Matrix.mul_assoc, Matrix.mul_assoc Tᴴ G F, hc,
    Matrix.mul_smul, Matrix.smul_mul]
  ext a b
  simp only [ptrR, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]

/-- **The closed Gram through two scalar actions**: if the open chart intertwines `X ⊗ 1` with `F` and `X′ ⊗ 1` with
`F′`, and `G F = c G`, `G F′ = c′ G`, then the closed Gram of `G` absorbs `W^* X X′ W` as the scalar `c c′`. -/
theorem chart_gram_scalar_split
    (B : Matrix Y (H × Y) ℂ) (G : Matrix (U × Y) (U × Y) ℂ)
    (W : Matrix J (U × H) ℂ) (X X' : Matrix J J ℂ)
    (F F' : Matrix (U × Y) (U × Y) ℂ) (T : Matrix (U × Y) (J × Y) ℂ)
    (hw : Wᴴ * W = 1) (hT : chartActBeside U B * (Wᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) = T)
    (hX : T * (X ⊗ₖ (1 : Matrix Y Y ℂ)) = F * T) (hX' : T * (X' ⊗ₖ (1 : Matrix Y Y ℂ)) = F' * T)
    {c c' : ℂ} (hc : G * F = c • G) (hc' : G * F' = c' • G) :
    chartClosedGram B G * (Wᴴ * (X * X') * W) = (c * c') • chartClosedGram B G := by
  have h1 := chart_gram_scalar_one G X F T hX hc
  have h2 := chart_gram_scalar_one G X' F' T hX' hc'
  have hs : ptrR (Tᴴ * G * T) = W * chartClosedGram B G * Wᴴ := by
    rw [← hT, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one, ← Matrix.mul_assoc,
      ptrR_mul_kron_one, Matrix.mul_assoc _ _ G, Matrix.mul_assoc _ _ (chartActBeside U B),
      ptrR_kron_one_mul]
    rfl
  have h12 : ptrR (Tᴴ * G * T) * (X * X') = (c * c') • ptrR (Tᴴ * G * T) := by
    rw [← Matrix.mul_assoc, h1, Matrix.smul_mul, h2, smul_smul]
  rw [hs] at h12
  have e1 : chartClosedGram B G * (Wᴴ * (X * X') * W) =
      Wᴴ * ((W * chartClosedGram B G * Wᴴ) * (X * X')) * W := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Wᴴ W, hw, Matrix.one_mul]
  rw [e1, h12, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Wᴴ W, hw, Matrix.one_mul, Matrix.mul_one]

/-- **A chart read through its Gram**: if the Gram of `f` absorbs `P` as the scalar `c`, then `f (P v) = c f(v)`. -/
theorem chart_apply_of_gram_mul {I K : Type} [Fintype I] [DecidableEq I] [Fintype K]
    (f : (I → ℂ) →ₗ[ℂ] Matrix K K ℂ) (P : Matrix I I ℂ) {c : ℂ}
    (hg : (chartLinMatrix f)ᴴ * chartLinMatrix f * P = c • ((chartLinMatrix f)ᴴ * chartLinMatrix f)) (v : I → ℂ) :
    f (P *ᵥ v) = c • f v := by
  apply sub_eq_zero.mp
  rw [← map_smul, ← map_sub, ← Matrix.trace_conjTranspose_mul_self_eq_zero_iff, ← chart_gram_trace]
  have h0 : ((chartLinMatrix f)ᴴ * chartLinMatrix f) *ᵥ (P *ᵥ v - c • v) = 0 := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hg, Matrix.smul_mulVec, Matrix.mulVec_smul, sub_self]
  rw [h0, dotProduct_zero]

end Generic

/-! ### The labels of the centre on a cut piece -/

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

/-- **The lift of the insertion `z ↦ u ⊗ z` of the centre into `J`, as a map between the codes of the family.** -/
def centreRightLiftJ :
    Matrix ((Fp).code (Sum.inr (Sum.inr (Sum.inr true)))).H ((Fp).code (Sum.inr (Sum.inr (Sum.inl ())))).H ℂ :=
  centreRightLift M xfer roots conj keep positive d hpc

/-- **The passage of a bundle through the bundles of the centre and of `J` is natural for a lifted insertion,
adjointed**: for the lift `f̲` of a nonzero multiple of a map of `𝔉₀` from the centre to `J`, the passages of the
two bundles through every bundle carrier satisfy `P_Z (f̲^* ⊗ 1) = (1 ⊗ f̲^*) P_J`. -/
theorem bundleJointCarrier_pass_lift_adj
    {f₀ : Matrix (JW).B.X.Xo (ZW).B.X.Xo ℂ} (hf : ∃ c : ℂ, c ≠ 0 ∧ F0Map (ZW).B.X (JW).B.X (c • f₀))
    (fl : Matrix (JW).B.L (ZW).B.L ℂ) (hfl : IsLiftOf (ZW).B.base (JW).B.base f₀ fl)
    (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) hpc) :
    MatrixPassNatural ((bundleJointCarrier lxfer (Wc) B).pass pieceSort)
      ((bundleJointCarrier lxfer (Wc) B).pass centreSortJ)
      (fl : Matrix ((Fp).code pieceSort).H ((Fp).code centreSortJ).H ℂ)ᴴ := by
  have hn := bundleCross_natural_smul M xfer roots conj keep positive d lxfer (ZW).B B (JW).B hf fl hfl
  have hZu := Corner.bundleCross_unitary M xfer roots conj keep positive d (ZW).B B lxfer
  have hJu := Corner.bundleCross_unitary M xfer roots conj keep positive d (JW).B B lxfer
  exact MatrixPassNatural.adjoint (source := bundleCross M xfer roots conj keep positive d (ZW).B B)
    (target := bundleCross M xfer roots conj keep positive d (JW).B B) hn hZu.2 hJu.1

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

/-- **An operator cutting the piece by a central selector is a scalar on the cut piece** (Lemma 15.71, *the two
summands of a piece*): if `Q` commutes with `e`, `Q G = (L(g) ⊗ 1) G` for a central `g` (`L(g) = R(g)`) whose left
multiplication passes every bundle carrier, then `g` is a closed diagram of the lifts, hence a scalar `c` on `e`, and
`Q (eG) = c (eG)`. -/
theorem cutPiece_scalar_of_selector (x : Cs.X pieceSort) {e : Fin k → ℂ}
    (hdiag : ClosedDiagramsScalarOn M xfer roots conj keep positive d lxfer hpc R e)
    (Q : Matrix (Fin k × DW) (Fin k × DW) ℂ) (g : Fin k → ℂ)
    (hgc : leftMulR (frobRegAlg R) g = rightMulR (frobRegAlg R) g)
    (hsel : Q * GG x = (leftMulR (frobRegAlg R) g ⊗ₖ (1 : Matrix DW DW ℂ)) * GG x)
    (hQe : Q * NL e = NL e * Q)
    (hpass : ∀ B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
        (positive := positive) (d := d) hpc,
      MatrixPassNatural (R.carrierPass (bundleJointCarrier lxfer (Wc) B))
        (R.carrierPass (bundleJointCarrier lxfer (Wc) B)) (leftMulR (frobRegAlg R) g)) :
    ∃ c : ℂ, Q * LC e (GG x) = c • LC e (GG x) := by
  have hA := frobRegAlg_assoc R
  have hT := hdiag (leftMulR (frobRegAlg R) g)
    (fun a => by
      rw [hgc]
      exact (leftMulR_rightMulR_comm (frobRegAlg R) hA a g).symm)
    (fun a => leftMulR_rightMulR_comm (frobRegAlg R) hA g a)
    (fun B _ => hpass B)
  rw [StepsBimoduleMaps.leftMulR_mulVec_unit (frobRegAlg R) (frobRegAlg_mul_unit R) g] at hT
  obtain ⟨c, hce⟩ := hT
  refine ⟨c, ?_⟩
  have hLg : NL e * (leftMulR (frobRegAlg R) g ⊗ₖ (1 : Matrix DW DW ℂ)) = c • NL e := by
    unfold numLeft
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, ← leftMulR_regAlgProd _ hA, hce, leftMulR_smul',
      Matrix.smul_kronecker]
  unfold leftCut
  rw [← Matrix.mul_assoc, hQe, Matrix.mul_assoc, hsel, ← Matrix.mul_assoc, hLg, Matrix.smul_mul]

/-- The label of the centre numbered `i`, at the first letter, is a scalar on the cut piece. -/
theorem centreLabelFirst_leftCut_scalar (x : Cs.X pieceSort) (i : Cs.X centreSortJ) {e : Fin k → ℂ}
    (hdiag : ClosedDiagramsScalarOn M xfer roots conj keep positive d lxfer hpc R e) :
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
  exact cutPiece_scalar_of_selector M xfer roots conj keep positive d lxfer hpc R x hdiag _ _ hgc hsel
    (openedProj_leftMulM_comm R hZ i e).symm
    (fun B => centreSelector_pass_of R hP (centreJLiftJ M xfer roots conj keep positive d hpc lxfer) hline i x _
      (bundleJointCarrier_pass_lift_adj M xfer roots conj keep positive d lxfer hpc
        (centreLeftMap_F0 (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
          (positive := positive) (d := d) (hpc := hpc)) _ (centreJLift_isLift M xfer roots conj keep positive d hpc) B))

/-- The label of the centre numbered `j`, at the second letter, is a scalar on the cut piece. -/
theorem centreLabelSecond_leftCut_scalar (x : Cs.X pieceSort) (j : Cs.X centreSortJ) {e : Fin k → ℂ}
    (hdiag : ClosedDiagramsScalarOn M xfer roots conj keep positive d lxfer hpc R e) :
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
  exact cutPiece_scalar_of_selector M xfer roots conj keep positive d lxfer hpc R x hdiag _ _ hgc hsel
    (openedProj_leftMulM_comm R hZ j e).symm
    (fun B => centreSelector_pass_of R hP (centreRightLiftJ M xfer roots conj keep positive d lxfer hpc) hline j x _
      (bundleJointCarrier_pass_lift_adj M xfer roots conj keep positive d lxfer hpc
        (centreRightMap_F0 (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
          (positive := positive) (d := d) (hpc := hpc)) _ (centreRightLift_isLift M xfer roots conj keep positive d hpc)
        B))

/-- A projection that is a scalar `c` on a nonzero operator has `c = 0` or `c = 1`. -/
theorem scalar_zero_or_one_of_idem {I : Type} [Fintype I] {Q E : Matrix I I ℂ} (hQ : Q * Q = Q) (hE : E ≠ 0)
    {c : ℂ} (h : Q * E = c • E) : c = 0 ∨ c = 1 := by
  have h2 : Q * (Q * E) = Q * E := by rw [← Matrix.mul_assoc, hQ]
  rw [h, Matrix.mul_smul, h, smul_smul] at h2
  have h3 : (c * c - c) • E = 0 := by rw [sub_smul, h2, sub_self]
  have h4 : c * c - c = 0 := (smul_eq_zero.mp h3).resolve_right hE
  have h5 : c * (c - 1) = 0 := by rw [mul_sub, mul_one]; exact h4
  rcases mul_eq_zero.mp h5 with h6 | h6
  · exact Or.inl h6
  · exact Or.inr (sub_eq_zero.mp h6)

include hpc in
set_option maxHeartbeats 2000000 in
/-- **On a pair on which the chart does not vanish, the two labels fix the cut piece** (Lemma 15.71, *the two
summands of a piece*): the labels numbered `i` at the first letter and `j` at the second letter are scalars on the cut
piece; the chart reads the projection onto `𝖠 = chartDomain e i j` as the product of the two scalars, so on an active
pair both are `1`: the two labels fix `eG`, and the chart is unchanged by the projection onto `𝖠`. -/
theorem centreLabels_fix_cutPiece_of_active (O : OuterOpening (shoreFamily M)) (x : Cs.X pieceSort) {e : Fin k → ℂ}
    (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (hC : InNumberedC M xfer roots conj keep positive d lxfer (Wc) R O e)
    (hdiag : ClosedDiagramsScalarOn M xfer roots conj keep positive d lxfer hpc R e)
    (hne : LC e (GG x) ≠ 0) (i j : Cs.X centreSortJ) (ha : ∃ a ∈ Dom e i j, Ch e (GG x) a ≠ 0) :
    Q₁ i * LC e (GG x) = LC e (GG x) ∧ Q₂ j * LC e (GG x) = LC e (GG x) ∧
      ∀ v, Ch e (GG x) (Pcut e i j *ᵥ v) = Ch e (GG x) v := by
  obtain ⟨c₁, h₁⟩ := centreLabelFirst_leftCut_scalar M xfer roots conj keep positive d lxfer hpc R x i hdiag
  obtain ⟨c₂, h₂⟩ := centreLabelSecond_leftCut_scalar M xfer roots conj keep positive d lxfer hpc R x j hdiag
  have hJ := pieceAction_placeAction M xfer roots conj keep positive d lxfer hpc
  have hZ₁ : ((Fp).code centreSortJ).PlaceAction (actionThrough (K := (ZW).code) (K' := (JW).code)
      (centreJLift M xfer roots conj keep positive d hpc) (ρ)) :=
    bundleCode_placeAction_through (W := (ZW)) (W' := (JW)) hJ
      (centreJLift_isLift M xfer roots conj keep positive d hpc)
      centreLeftMap_mul centreLeftMap_unit centreLeftMap_frob
  have hZ₂ : ((Fp).code centreSortJ).PlaceAction (actionThrough (K := (ZW).code) (K' := (JW).code)
      (centreRightLift M xfer roots conj keep positive d hpc) (ρ)) :=
    bundleCode_placeAction_through (W := (ZW)) (W' := (JW)) hJ
      (centreRightLift_isLift M xfer roots conj keep positive d hpc)
      centreRightMap_mul centreRightMap_unit centreRightMap_frob
  -- the labels act on the cut piece from the right by the same scalars
  have hNe : NL e * NL e = NL e := by
    unfold numLeft
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, ← leftMulR_regAlgProd _ (frobRegAlg_assoc R), hc.2.1]
  have hright : ∀ (Q : Matrix (Fin k × DW) (Fin k × DW) ℂ) (c : ℂ), Q * NL e = NL e * Q → GG x * Q = Q * GG x →
      Q * LC e (GG x) = c • LC e (GG x) → LC e (GG x) * Q = c • LC e (GG x) := by
    intro Q c hQe hQG h
    unfold leftCut at h ⊢
    rw [Matrix.mul_assoc, hQG, ← Matrix.mul_assoc, ← hQe, Matrix.mul_assoc, h]
  have hr₁ := hright (Q₁ i) c₁ (openedProj_leftMulM_comm R hZ₁ i e).symm
    (partC_centre_J_commute M xfer roots conj keep positive d hpc lxfer hJ Cs R i x) h₁
  have hr₂ := hright (Q₂ j) c₂ (openedProj_leftMulM_comm R hZ₂ j e).symm
    (partC_centre_right_J_commute M xfer roots conj keep positive d hpc lxfer hJ Cs R j x) h₂
  -- the closed Gram of the cut piece absorbs the projection onto `𝖠` as `c₁ c₂`
  let X := ((A₀ i ⊗ₖ Iₕ).submatrix s₀ s₀)
  let Y := (V₀ j).submatrix s₀ s₀
  have hfact : Pcut e i j = liftLeft M xfer roots conj keep positive d lxfer hpc R (Z₀) e * ((W₀)ᴴ * (X * Y) * W₀) := by
    unfold X Y
    rw [Matrix.submatrix_mul_equiv]
    exact cut_conj_juxt (leftMulR (frobRegAlg R) e) (A₀ i) (V₀ j) (uu)
  have hw : (W₀)ᴴ * W₀ = 1 := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, (zeroAlgU_spec M xfer roots conj keep positive d hpc).1, Matrix.one_kronecker_one]
  have hT : chartActBeside (Fin k) (Bsl) * ((W₀)ᴴ ⊗ₖ Iᵧ) = T₀ :=
    chart_summand_direct (Fin k) (B₀) (F₁) (F₂) (uu)
      (chart_slices_direct M xfer roots conj keep positive d hpc)
  have hX : T₀ * (X ⊗ₖ Iᵧ) = Q₁ i * T₀ :=
    chart_summand_first (F₁) (F₂) (fun h => (R.z centreSortJ h i)ᴴ) (placeSlice (rr))
      (placeSlice (actionThrough (K := (ZW).code) (K' := (JW).code)
        (centreJLift M xfer roots conj keep positive d hpc) (ρ)))
      (chart_leg_first M xfer roots conj keep positive d lxfer hpc)
  have hY : T₀ * (Y ⊗ₖ Iᵧ) = Q₂ j * T₀ := by
    let BA' := bundleJointCarrier lxfer (Wc) (BA)
    have ha' : V₀ j = ∑ b, (∑ a, (R.z centreSortJ a j)ᴴ ⊗ₖ passageBlock (cc) b a) ⊗ₖ placeSlice (rr) b :=
      chart_summand_after R BA' centreSortJ (rr) j
    unfold Y
    rw [ha']
    exact chart_summand_second (F₁) (F₂) (fun h => (R.z centreSortJ h j)ᴴ) (placeSlice (rr))
      (placeSlice (actionThrough (K := (ZW).code) (K' := (JW).code)
        (centreRightLift M xfer roots conj keep positive d hpc) (ρ))) (cc)
      (chart_leg_second M xfer roots conj keep positive d lxfer hpc)
      (chart_leg_mixed M xfer roots conj keep positive d lxfer hpc)
  have hsplit := chart_gram_scalar_split (Bsl) (LC e (GG x)) (W₀) X Y (Q₁ i) (Q₂ j) (T₀) hw hT hX hY hr₁ hr₂
  have hLe : LC e (GG x) * (leftMulR (frobRegAlg R) e ⊗ₖ Iᵧ) = LC e (GG x) := by
    change LC e (GG x) * NL e = LC e (GG x)
    unfold leftCut
    rw [Matrix.mul_assoc, ← numLeft_pieceProj_comm M xfer roots conj keep positive d lxfer hpc R x e,
      ← Matrix.mul_assoc, hNe]
  have hgram : chartClosedGram (Bsl) (LC e (GG x)) * Pcut e i j = (c₁ * c₂) • chartClosedGram (Bsl) (LC e (GG x)) := by
    rw [hfact, ← Matrix.mul_assoc]
    unfold liftLeft
    rw [← chartClosedGram_mul_kron, hLe, hsplit]
  rw [← chart_close_point_gram M xfer roots conj keep positive d lxfer hpc R O x hc hC] at hgram
  have hscale := chart_apply_of_gram_mul (Ch e (GG x)) (Pcut e i j) hgram
  -- on an active pair the product of the two scalars is not zero
  have hcc : c₁ * c₂ ≠ 0 := by
    obtain ⟨a, ⟨v, rfl⟩, hav⟩ := ha
    have hav' : Ch e (GG x) (Pcut e i j *ᵥ v) ≠ 0 := hav
    intro h0
    exact hav' (by rw [hscale, h0, zero_smul])
  have hQ₁ : Q₁ i * Q₁ i = Q₁ i := R.openedProj_mul_self hZ₁ i
  have hQ₂ : Q₂ j * Q₂ j = Q₂ j := R.openedProj_mul_self hZ₂ j
  have hc₁ : c₁ = 1 := (scalar_zero_or_one_of_idem hQ₁ hne h₁).resolve_left (left_ne_zero_of_mul hcc)
  have hc₂ : c₂ = 1 := (scalar_zero_or_one_of_idem hQ₂ hne h₂).resolve_left (right_ne_zero_of_mul hcc)
  refine ⟨by rw [h₁, hc₁, one_smul], by rw [h₂, hc₂, one_smul], fun v => ?_⟩
  rw [hscale, hc₁, hc₂, one_mul, one_smul]

include hpc in
/-- **Exactly one pair** (Lemma 15.71, *the two summands of a piece*): the pair of numbered summands on whose part
`𝖠 = chartDomain e i j` the chart of the cut piece does not vanish is unique. The labels of an active pair fix the
cut piece, and the labels of the centre with different numbers are orthogonal. -/
theorem chartActivePair_unique (O : OuterOpening (shoreFamily M)) (x : Cs.X pieceSort) {e : Fin k → ℂ}
    (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (hC : InNumberedC M xfer roots conj keep positive d lxfer (Wc) R O e)
    (hdiag : ClosedDiagramsScalarOn M xfer roots conj keep positive d lxfer hpc R e)
    (hne : LC e (GG x) ≠ 0) {i j i' j' : Cs.X centreSortJ} (ha : ∃ a ∈ Dom e i j, Ch e (GG x) a ≠ 0)
    (ha' : ∃ a ∈ Dom e i' j', Ch e (GG x) a ≠ 0) :
    i = i' ∧ j = j' := by
  obtain ⟨hi, hj, -⟩ := centreLabels_fix_cutPiece_of_active M xfer roots conj keep positive d lxfer hpc R O x hc hC
    hdiag hne i j ha
  obtain ⟨hi', hj', -⟩ := centreLabels_fix_cutPiece_of_active M xfer roots conj keep positive d lxfer hpc R O x hc hC
    hdiag hne i' j' ha'
  have hJ := pieceAction_placeAction M xfer roots conj keep positive d lxfer hpc
  have hZ₁ : ((Fp).code centreSortJ).PlaceAction (actionThrough (K := (ZW).code) (K' := (JW).code)
      (centreJLift M xfer roots conj keep positive d hpc) (ρ)) :=
    bundleCode_placeAction_through (W := (ZW)) (W' := (JW)) hJ
      (centreJLift_isLift M xfer roots conj keep positive d hpc)
      centreLeftMap_mul centreLeftMap_unit centreLeftMap_frob
  have hZ₂ : ((Fp).code centreSortJ).PlaceAction (actionThrough (K := (ZW).code) (K' := (JW).code)
      (centreRightLift M xfer roots conj keep positive d hpc) (ρ)) :=
    bundleCode_placeAction_through (W := (ZW)) (W' := (JW)) hJ
      (centreRightLift_isLift M xfer roots conj keep positive d hpc)
      centreRightMap_mul centreRightMap_unit centreRightMap_frob
  constructor
  · by_contra hne'
    apply hne
    have h := R.openedProj_mul hZ₁ i i'
    simp only [hne', ↓reduceIte] at h
    rw [← hi, ← hi', ← Matrix.mul_assoc]
    change centreLabelFirst M xfer roots conj keep positive d lxfer hpc R i *
      centreLabelFirst M xfer roots conj keep positive d lxfer hpc R i' * _ = _
    unfold centreLabelFirst
    rw [h, Matrix.zero_mul]
  · by_contra hne'
    apply hne
    have h := R.openedProj_mul hZ₂ j j'
    simp only [hne', ↓reduceIte] at h
    rw [← hj, ← hj', ← Matrix.mul_assoc]
    change centreLabelSecond M xfer roots conj keep positive d lxfer hpc R j *
      centreLabelSecond M xfer roots conj keep positive d lxfer hpc R j' * _ = _
    unfold centreLabelSecond
    rw [h, Matrix.zero_mul]

include hpc in
/-- **The unit of `𝖠` is sent to the identity of the cut piece** (Lemma 15.71, *the two summands of a piece*): at a
pair on which the chart does not vanish, the chart sends the unit of `𝖠` (the lifted unit projected onto `𝖠`) to the
cut piece `eG`. -/
theorem pieceChart_unit_between_family (O : OuterOpening (shoreFamily M)) (x : Cs.X pieceSort) {e : Fin k → ℂ}
    (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (hC : InNumberedC M xfer roots conj keep positive d lxfer (Wc) R O e)
    (hdiag : ClosedDiagramsScalarOn M xfer roots conj keep positive d lxfer hpc R e)
    (hne : LC e (GG x) ≠ 0) (i j : Cs.X centreSortJ) (ha : ∃ a ∈ Dom e i j, Ch e (GG x) a ≠ 0) :
    Ch e (GG x) (chartClosePoint M xfer roots conj keep positive d lxfer hpc R e i j) = LC e (GG x) := by
  obtain ⟨-, -, hP⟩ := centreLabels_fix_cutPiece_of_active M xfer roots conj keep positive d lxfer hpc R O x hc hC
    hdiag hne i j ha
  unfold chartClosePoint
  rw [hP]
  exact pieceChartN_unit M xfer roots conj keep positive d lxfer hpc R
    (leftCut_pieceProj_idem M xfer roots conj keep positive d lxfer hpc R hc x) _
    (chart_physical_slices_unit M xfer roots conj keep positive d lxfer hpc
      (chartUnitLift_exists M xfer roots conj keep positive d hpc).choose_spec)

end Family

/-! ### At the cells -/

section Cell

open SymPlGH.Paper.Section15 SymPlGH.Evaluation.Odd.Record.RNatCell

variable {q₀ : ℕ} {P : Presentation q₀ q₀} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S₀ : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Yc : RNatCell S₀ C finite)
  {pc : CodeFamily.Tup (shoreFamily Yc.M) bundleSort → ℂ} (hpc : IsPlace Yc.M bundleSort pc)
  {Cs : (jointFamily Yc.lxfer (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror
    hpc)).Coords} {k : ℕ} (Rs : Cs.FrameResolution k) (O : OuterOpening (shoreFamily Yc.M))

/-- **The unit of `𝖠` is sent to the identity of the cut piece, at a cell** (Lemma 15.71, *the two summands of a
piece*): for a piece `Y = ran G`, `G = Θ_x`, and a central projection `e` of `𝒩` in `𝒞` on which the closed
diagrams of the lifts are scalars, with `eG ≠ 0`, at a pair `(i, j)` on which the chart does not vanish the chart
sends the unit of `𝖠` (the lifted unit projected onto `𝖠`) to `eG`. -/
theorem pieceChart_unit_between :
    ∀ (x : Cs.X pieceSort) {e : Fin k → ℂ}
      (hc : IsNumCentralProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e)
      (hC : InNumberedC Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer
        (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc) Rs O e)
      (hdiag : ClosedDiagramsScalarOn Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc
        Rs e)
      (hne : leftCut Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e
        (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs x) ≠ 0)
      (i j : Cs.X centreSortJ)
      (ha : ∃ a ∈ chartDomain Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e i j,
        pieceChartN Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e
          (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs x) a ≠ 0),
      pieceChartN Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e
          (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs x)
          (chartClosePoint Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs
            e i j) =
        leftCut Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e
          (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs x) :=
  fun x _ hc hC hdiag hne i j ha => pieceChart_unit_between_family Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive
    Yc.d.conjMirror Yc.lxfer hpc Rs O x hc hC hdiag hne i j ha

/-- **Exactly one pair, at a cell** (Lemma 15.71, *the two summands of a piece*): the pair of numbered summands on
whose part `𝖠` the chart of the cut piece does not vanish is unique. -/
theorem chartActivePair_unique_cell (x : Cs.X pieceSort) {e : Fin k → ℂ}
    (hc : IsNumCentralProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e)
    (hC : InNumberedC Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer
      (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc) Rs O e)
    (hdiag : ClosedDiagramsScalarOn Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e)
    (hne : leftCut Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e
      (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs x) ≠ 0)
    {i j i' j' : Cs.X centreSortJ}
    (ha : ∃ a ∈ chartDomain Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e i j,
      pieceChartN Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e
        (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs x) a ≠ 0)
    (ha' : ∃ a ∈ chartDomain Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e i' j',
      pieceChartN Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e
        (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs x) a ≠ 0) :
    i = i' ∧ j = j' :=
  chartActivePair_unique Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs O x hc hC
    hdiag hne ha ha'

end Cell

end SymPlGH.Paper.Section15Steps
