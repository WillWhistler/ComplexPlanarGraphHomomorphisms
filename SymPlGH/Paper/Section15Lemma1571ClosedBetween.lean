module

public import SymPlGH.Paper.Section15Lemma1571ClosedSelector

/-! # The two labels and unit of an active piece under the printed closed-diagram assumption -/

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
set_option maxHeartbeats 2000000 in
/-- **On a pair on which the chart does not vanish, the two labels fix the cut piece** (Lemma 15.71, *the two
summands of a piece*): the labels numbered `i` at the first letter and `j` at the second letter are scalars on the cut
piece; the chart reads the projection onto `𝖠 = chartDomain e i j` as the product of the two scalars, so on an active
pair both are `1`: the two labels fix `eG`, and the chart is unchanged by the projection onto `𝖠`. -/
theorem centreLabels_fix_cutPiece_of_active_of_printed (O : OuterOpening (shoreFamily M)) (x : Cs.X pieceSort) {e : Fin k → ℂ}
    (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (hC : InNumberedC M xfer roots conj keep positive d lxfer (Wc) R O e)
    (hdiag : CLS e) {r : ℂ} (hr : r ≠ 0)
    (hR : Codes.ptrR (GG x) = r • leftMulR (frobRegAlg R) (LE (GG x)))
    (hne : LC e (GG x) ≠ 0) (i j : Cs.X centreSortJ) (ha : ∃ a ∈ Dom e i j, Ch e (GG x) a ≠ 0) :
    Q₁ i * LC e (GG x) = LC e (GG x) ∧ Q₂ j * LC e (GG x) = LC e (GG x) ∧
      ∀ v, Ch e (GG x) (Pcut e i j *ᵥ v) = Ch e (GG x) v := by
  obtain ⟨c₁, h₁⟩ := centreLabelFirst_leftCut_scalar_of_printed M xfer roots conj keep positive d lxfer hpc R hper O x i hdiag hr hR
  obtain ⟨c₂, h₂⟩ := centreLabelSecond_leftCut_scalar_of_printed M xfer roots conj keep positive d lxfer hpc R hper O x j hdiag hr hR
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

/-- **Exactly one pair** (Lemma 15.71, *the two summands of a piece*): the pair of numbered summands on whose part
`𝖠 = chartDomain e i j` the chart of the cut piece does not vanish is unique. The labels of an active pair fix the
cut piece, and the labels of the centre with different numbers are orthogonal. -/
theorem chartActivePair_unique_of_printed (O : OuterOpening (shoreFamily M)) (x : Cs.X pieceSort) {e : Fin k → ℂ}
    (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (hC : InNumberedC M xfer roots conj keep positive d lxfer (Wc) R O e)
    (hdiag : CLS e) {r : ℂ} (hr : r ≠ 0)
    (hR : Codes.ptrR (GG x) = r • leftMulR (frobRegAlg R) (LE (GG x)))
    (hne : LC e (GG x) ≠ 0) {i j i' j' : Cs.X centreSortJ} (ha : ∃ a ∈ Dom e i j, Ch e (GG x) a ≠ 0)
    (ha' : ∃ a ∈ Dom e i' j', Ch e (GG x) a ≠ 0) :
    i = i' ∧ j = j' := by
  obtain ⟨hi, hj, -⟩ := centreLabels_fix_cutPiece_of_active_of_printed M xfer roots conj keep positive d lxfer hpc R hper O x hc hC
    hdiag hr hR hne i j ha
  obtain ⟨hi', hj', -⟩ := centreLabels_fix_cutPiece_of_active_of_printed M xfer roots conj keep positive d lxfer hpc R hper O x hc hC
    hdiag hr hR hne i' j' ha'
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

/-- **The unit of `𝖠` is sent to the identity of the cut piece** (Lemma 15.71, *the two summands of a piece*): at a
pair on which the chart does not vanish, the chart sends the unit of `𝖠` (the lifted unit projected onto `𝖠`) to the
cut piece `eG`. -/
theorem pieceChart_unit_between_family_of_printed (O : OuterOpening (shoreFamily M)) (x : Cs.X pieceSort) {e : Fin k → ℂ}
    (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (hC : InNumberedC M xfer roots conj keep positive d lxfer (Wc) R O e)
    (hdiag : CLS e) {r : ℂ} (hr : r ≠ 0)
    (hR : Codes.ptrR (GG x) = r • leftMulR (frobRegAlg R) (LE (GG x)))
    (hne : LC e (GG x) ≠ 0) (i j : Cs.X centreSortJ) (ha : ∃ a ∈ Dom e i j, Ch e (GG x) a ≠ 0) :
    Ch e (GG x) (chartClosePoint M xfer roots conj keep positive d lxfer hpc R e i j) = LC e (GG x) := by
  obtain ⟨-, -, hP⟩ := centreLabels_fix_cutPiece_of_active_of_printed M xfer roots conj keep positive d lxfer hpc R hper O x hc hC
    hdiag hr hR hne i j ha
  unfold chartClosePoint
  rw [hP]
  exact pieceChartN_unit M xfer roots conj keep positive d lxfer hpc R
    (leftCut_pieceProj_idem M xfer roots conj keep positive d lxfer hpc R hc x) _
    (chart_physical_slices_unit M xfer roots conj keep positive d lxfer hpc
      (chartUnitLift_exists M xfer roots conj keep positive d hpc).choose_spec)

/-- **A pair whose two labels fix the cut piece is active** (Lemma 15.71, *the two summands of a piece*): if the
label of the centre numbered `i`, at the first letter, and the label numbered `j`, at the second, both fix the cut
piece `eY ≠ 0`, the chart does not vanish on the domain `𝖠` at `(i, j)`: the labels of an active pair fix `eY`, and
labels of the centre with different numbers are orthogonal. -/
theorem chartActive_of_labels_fix_of_printed (O : OuterOpening (shoreFamily M)) (x : Cs.X pieceSort) {e : Fin k → ℂ}
    (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (hC : InNumberedC M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O e)
    (hdiag : CLS e) {r : ℂ} (hr : r ≠ 0)
    (hR : Codes.ptrR (GG x) = r • leftMulR (frobRegAlg R) (LE (GG x)))
    (hne : LC e (GG x) ≠ 0) {i j : Cs.X centreSortJ}
    (h₁ : centreLabelFirst M xfer roots conj keep positive d lxfer hpc R i * LC e (GG x) = LC e (GG x))
    (h₂ : centreLabelSecond M xfer roots conj keep positive d lxfer hpc R j * LC e (GG x) = LC e (GG x)) :
    ∃ a ∈ chartDomain M xfer roots conj keep positive d lxfer hpc R e i j,
      pieceChartN M xfer roots conj keep positive d lxfer hpc R e (GG x) a ≠ 0 := by
  obtain ⟨i₀, j₀, ha⟩ := pieceChartDomain_active M xfer roots conj keep positive d lxfer hpc R x hc hC hne
  obtain ⟨hi, hj, -⟩ := centreLabels_fix_cutPiece_of_active_of_printed M xfer roots conj keep positive d lxfer hpc R hper O x hc hC
    hdiag hr hR hne i₀ j₀ ha
  have hJ := pieceAction_placeAction M xfer roots conj keep positive d lxfer hpc
  have hZ₁ : ((jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).code centreSortJ).PlaceAction
      (actionThrough (K := (ZW).code) (K' := (JW).code)
        (centreJLift M xfer roots conj keep positive d hpc) (pieceAction M xfer roots conj keep positive d lxfer hpc)) :=
    bundleCode_placeAction_through (W := (ZW)) (W' := (JW)) hJ
      (centreJLift_isLift M xfer roots conj keep positive d hpc)
      centreLeftMap_mul centreLeftMap_unit centreLeftMap_frob
  have hZ₂ : ((jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).code centreSortJ).PlaceAction
      (actionThrough (K := (ZW).code) (K' := (JW).code)
        (centreRightLift M xfer roots conj keep positive d hpc) (pieceAction M xfer roots conj keep positive d lxfer hpc)) :=
    bundleCode_placeAction_through (W := (ZW)) (W' := (JW)) hJ
      (centreRightLift_isLift M xfer roots conj keep positive d hpc)
      centreRightMap_mul centreRightMap_unit centreRightMap_frob
  have hii : i = i₀ := by
    by_contra hne'
    apply hne
    have h := R.openedProj_mul hZ₁ i i₀
    simp only [hne', ↓reduceIte] at h
    rw [← h₁, ← hi, ← Matrix.mul_assoc]
    change centreLabelFirst M xfer roots conj keep positive d lxfer hpc R i *
      centreLabelFirst M xfer roots conj keep positive d lxfer hpc R i₀ * _ = _
    unfold centreLabelFirst
    rw [h, Matrix.zero_mul]
  have hjj : j = j₀ := by
    by_contra hne'
    apply hne
    have h := R.openedProj_mul hZ₂ j j₀
    simp only [hne', ↓reduceIte] at h
    rw [← h₂, ← hj, ← Matrix.mul_assoc]
    change centreLabelSecond M xfer roots conj keep positive d lxfer hpc R j *
      centreLabelSecond M xfer roots conj keep positive d lxfer hpc R j₀ * _ = _
    unfold centreLabelSecond
    rw [h, Matrix.zero_mul]
  subst hii hjj
  exact ha

end Family

end SymPlGH.Paper.Section15Steps
