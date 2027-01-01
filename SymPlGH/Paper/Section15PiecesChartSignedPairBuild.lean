module

public import SymPlGH.Paper.Section15PiecesChartSignedPairInputs
public import SymPlGH.Paper.Section15PiecesChartSignedPointTrace
public import SymPlGH.Paper.Section15PiecesChartDualCounit
public import SymPlGH.Paper.Section15PiecesChartSignedPairUnit
public import SymPlGH.Paper.Section15PiecesChartSummandSamePlace
public import SymPlGH.Paper.Section15PiecesChartSummandPlaceBalance
public import SymPlGH.Paper.Section15PiecesChartPlaceAgreeInputs
public import SymPlGH.Paper.Section15PiecesChartSignedClosureGram
public import SymPlGH.Paper.Section15PiecesChartSignedSummandReading
public import SymPlGH.Paper.Section15PiecesChartSignedFibreAlgSep
public import SymPlGH.Paper.Section15PiecesChartSummandDimFinal
public import SymPlGH.Paper.Section15PiecesChartStringDomainMem
public import SymPlGH.Paper.Section15PiecesChartCountsAtCells
public import SymPlGH.Paper.Section15PiecesChartDomainDagger

/-!
# The inputs of the signed reading of a cut piece at the printed family (Lemma 15.72, Step 8 and (ii))

At the family of Lemma 15.67(a) with one numbering adjoined, at a central projection `e` of `𝒩` in the numbered
centre `𝒞`, in signed coordinates `K` at `e` with coherent splittings:

* `summandCut_idem`, `summandCut_herm`, `summandElt_idem`, `summandElt_sstar`: the element `p_i` of a numbered
  summand in the fibre algebra of `𝔄` at `e` is a self-adjoint idempotent;
* `pairBalanced_of_place`, `zeroAlgPair_balance_of_balanced`, `summandCut_pair_balance_of_balanced`: the balance of
  the identification on two summands at one place;
* `cutPairCore_traceReading`: the unit and the closures through every chart, from the exact standardised unit;
* `cutSignedPairCore`: **the core inputs `CutSignedPairCore` at `K`** (with the Koszul exchange and the reading of
  the product), and `cutPieceSignedReading_of_cut`: the signed reading from core inputs and the unit and closures;
* `cutPieceSignedReading_of_printed`: **the signed reading of the algebra of the cut piece at the printed family**.

Paper: Lemma 15.72 (Step 8: the numbered summands, cut by `e`, are read as summands of the fibre algebra of `𝔄`).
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
  SymPlGH.Algebra.SuperStar
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc) (hper : 2 < period)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "LO" => LiftObj M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "BA" => gradeZeroAlgBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k) {e : Fin k → ℂ}

set_option quotPrecheck false in
set_option hygiene false in
local notation "Lf" => wordLeft M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Rt" => wordRight M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "LWP" => liftWordProd M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "COK" => cutOneKron M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Kc" => cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e

include hper in
theorem summandCut_idem (he : regAlgProd (frobRegAlg R) e e = e) (i : Cs.X centreSortJ) :
    summandCut M xfer roots conj keep positive d lxfer hpc R e i * summandCut M xfer roots conj keep positive d lxfer hpc R e i =
      summandCut M xfer roots conj keep positive d lxfer hpc R e i := by
  have hw := zeroAlgSummandWord_isWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R i
  have hid : zeroAlgSummandWord M xfer roots conj keep positive d lxfer hpc R i *
      zeroAlgSummandWord M xfer roots conj keep positive d lxfer hpc R i =
      zeroAlgSummandWord M xfer roots conj keep positive d lxfer hpc R i := by
    unfold zeroAlgSummandWord
    rw [Matrix.submatrix_mul_equiv, zeroAlgSummand_idem]
  unfold summandCut
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (zeroAlgSummandWord M xfer roots conj keep positive d lxfer hpc R i), hw.2.1 e,
    Matrix.mul_assoc, hid, ← Matrix.mul_assoc, wordLeft_idem M xfer roots conj keep positive d lxfer hpc R he]

include hper in
theorem summandCut_herm (hs : regAlgStar (frobRegAlg R) e = e) (i : Cs.X centreSortJ) :
    (summandCut M xfer roots conj keep positive d lxfer hpc R e i)ᴴ = summandCut M xfer roots conj keep positive d lxfer hpc R e i := by
  have hw := zeroAlgSummandWord_isWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R i
  have hh : (zeroAlgSummandWord M xfer roots conj keep positive d lxfer hpc R i)ᴴ =
      zeroAlgSummandWord M xfer roots conj keep positive d lxfer hpc R i := by
    unfold zeroAlgSummandWord
    rw [Matrix.conjTranspose_submatrix, zeroAlgSummand_herm]
  unfold summandCut
  rw [Matrix.conjTranspose_mul, hh, wordLeft_adj M xfer roots conj keep positive d lxfer hpc R hs, hw.2.1 e]

set_option quotPrecheck false in
set_option hygiene false in
local notation "HA" => (zeroAlgCode M xfer roots conj keep positive d hpc).H

set_option quotPrecheck false in
set_option hygiene false in
local notation "WU" => ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ zeroAlgU M xfer roots conj keep positive d hpc)

set_option maxHeartbeats 1600000 in
/-- **Two summands at one place have their cut pair in the balanced part** (Lemma 15.72, Step 8). -/
theorem pairBalanced_of_place (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    {O : OuterOpening (shoreFamily M)}
    (hCN : InNumberedC M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O e)
    (i j : Cs.X centreSortJ)
    (hpl : ∃ l r : Fin (O.n + 2), O.sort l = false ∧ O.sort r = true ∧
      CutSummandAtPlace M xfer roots conj keep positive d lxfer hpc R O e i l r ∧
      CutSummandAtPlace M xfer roots conj keep positive d lxfer hpc R O e j l r) :
    ChartPairBalanced M xfer roots conj keep positive d lxfer hpc R e i j := by
  obtain ⟨l, r, hl, hr, hi, hj⟩ := hpl
  exact zeroAlgPairCut_contained_of_place M xfer roots conj keep positive d lxfer hpc R hc
    (zeroAlgPass_leftMulR_of_inNumberedC M xfer roots conj keep positive d lxfer hpc R hc hCN)
    (zeroAlgTheta_same_place M xfer roots conj keep positive d lxfer hpc R O) i j l r hl hr hi hj

set_option maxHeartbeats 1600000 in
/-- **The balance fixes the product of the two summands, flattened**, from the cut pair in the balanced part. -/
theorem zeroAlgPair_balance_of_balanced (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (he : HMul.hMul (bundleObjectPass R (BA)) (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix HA HA ℂ)) =
      HMul.hMul ((1 : Matrix HA HA ℂ) ⊗ₖ leftMulR (frobRegAlg R) e) (bundleObjectPass R (BA)))
    (i j : Cs.X centreSortJ) (h : ChartPairBalanced M xfer roots conj keep positive d lxfer hpc R e i j) :
    WU * (WU)ᴴ * (zeroAlgPairCut M xfer roots conj keep positive d lxfer hpc R e i j).submatrix
        (zeroAlgPairSplit M xfer roots conj keep positive d hpc) (zeroAlgPairSplit M xfer roots conj keep positive d hpc) =
      (zeroAlgPairCut M xfer roots conj keep positive d lxfer hpc R e i j).submatrix
        (zeroAlgPairSplit M xfer roots conj keep positive d hpc) (zeroAlgPairSplit M xfer roots conj keep positive d hpc) := by
  unfold ChartPairBalanced at h
  have hh := (zeroAlgPairCut_idem_herm M xfer roots conj keep positive d lxfer hpc R hc he i j).2
  have hQh : ((zeroAlgPairCut M xfer roots conj keep positive d lxfer hpc R e i j).submatrix
      (zeroAlgPairSplit M xfer roots conj keep positive d hpc) (zeroAlgPairSplit M xfer roots conj keep positive d hpc))ᴴ =
      (zeroAlgPairCut M xfer roots conj keep positive d lxfer hpc R e i j).submatrix
        (zeroAlgPairSplit M xfer roots conj keep positive d hpc) (zeroAlgPairSplit M xfer roots conj keep positive d hpc) := by
    rw [Matrix.conjTranspose_submatrix, hh]
  have h2 := congrArg Matrix.conjTranspose h
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hQh] at h2
  simpa only [Matrix.mul_assoc] using h2

include hper in
set_option maxHeartbeats 1600000 in
/-- **The identification fixes the product of the two cut summands**, `Û Û^* (P_i ⊗_𝒩 P_j) = P_i ⊗_𝒩 P_j`, for a cut
pair in the balanced part. -/
theorem summandCut_pair_balance_of_balanced (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (he : HMul.hMul (bundleObjectPass R (BA)) (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix HA HA ℂ)) =
      HMul.hMul ((1 : Matrix HA HA ℂ) ⊗ₖ leftMulR (frobRegAlg R) e) (bundleObjectPass R (BA)))
    (hC : ∀ W : List LO, Rt W e = Lf W e) (i j : Cs.X centreSortJ)
    (h : ChartPairBalanced M xfer roots conj keep positive d lxfer hpc R e i j) :
    pairBal M xfer roots conj keep positive d lxfer hpc R (BA) (zeroAlgU M xfer roots conj keep positive d hpc) e *
        cutPair M xfer roots conj keep positive d lxfer hpc R (BA) e
          (zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R i) (zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R j) =
      cutPair M xfer roots conj keep positive d lxfer hpc R (BA) e
          (zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R i) (zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R j) :=
  cutPair_balance M xfer roots conj keep positive d lxfer hpc hper R (BA) hc.2.1 hc.1 hc.2.2 hC
    (zeroAlgSummand_isLiftMap M xfer roots conj keep positive d lxfer hpc hper R i)
    (zeroAlgPair_balance_of_balanced M xfer roots conj keep positive d lxfer hpc R hc he i j h)

/-! ### The unit and the closures through every chart, at the core inputs -/

set_option maxHeartbeats 1600000 in
/-- **The unit and the closures of the cut piece read through every chart** (Lemma 15.72(ii), *closures are
traces*): at core inputs whose standardised unit is `c₀ (J Σ)^* ω(u)`, `c₀ ≠ 0`, for a piece with the right closure
`r L_(sp′)`, the closed Gram of the cut chart a multiple of the projection of the domain, and the closure of every
point of the domain a multiple of `L_e`, the closure of a point is `c₀` times the trace in every chart, and so is the
closure map of the counit of `𝖠₀` read through `J Σ`. -/
theorem cutPairCore_traceReading (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (O : OuterOpening (shoreFamily M))
    (hC : InNumberedC M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O e)
    (K : CutSignedCoords (Kc)) (x : Cs.X pieceSort) (i j : Cs.X centreSortJ) {r : ℕ} (hr : 0 < r)
    (hle : regAlgProd (frobRegAlg R) e (leftEndProj M xfer roots conj keep positive d lxfer hpc R
      (pieceProj M xfer roots conj keep positive d lxfer hpc R x)) = e)
    (hR : SymPlGH.Evaluation.Odd.Codes.ptrR (pieceProj M xfer roots conj keep positive d lxfer hpc R x) =
      (r : ℂ) • leftMulR (frobRegAlg R) (leftEndProj M xfer roots conj keep positive d lxfer hpc R
        (pieceProj M xfer roots conj keep positive d lxfer hpc R x)))
    {γ : ℂ} (hg : chartClosedGram (chartSliceArray (chartSlices M xfer roots conj keep positive d hpc))
      (leftCut M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x)) =
      γ • chartDomainProj M xfer roots conj keep positive d lxfer hpc R e i j)
    (I : CutSignedPairCore M xfer roots conj keep positive d lxfer hpc hper R K i j r) {c₀ : ℂ}
    (hu : (gTensorAlg (summandAlg I.F.fibreAlgebra I.pj I.hpj I.hppj I.hpsj)
      (summandAlg I.F.fibreAlgebra I.pi I.hpi I.hppi I.hpsi)).standardize.u =
      c₀ • ((I.F.signedImageJ I.hpi I.hppi I.hpsi I.hpj I.hppj I.hpsj I.Uh * I.Sw)ᴴ *ᵥ fun s => ∑ t, K.ω [] [Z₀]
        (wordLeft M xfer roots conj keep positive d lxfer hpc R [Z₀] e *
          ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ zeroPairUnitCol M xfer roots conj keep positive d hpc)) s t))
    (hc0 : c₀ ≠ 0)
    (hscal : ∀ a ∈ chartDomain M xfer roots conj keep positive d lxfer hpc R e i j,
      IsCalcPoint M xfer roots conj keep positive d lxfer hpc hper R e a → ∃ c' : ℂ,
      SymPlGH.Evaluation.Odd.Codes.ptrR (pieceChartN M xfer roots conj keep positive d lxfer hpc R e
          (pieceProj M xfer roots conj keep positive d lxfer hpc R x) a) = c' • leftMulR (frobRegAlg R) e) :
    CutSignedPairCore.TraceReading M xfer roots conj keep positive d lxfer hpc hper R I x := by
  have h6 := pointClosure_eq_trace_pair M xfer roots conj keep positive d lxfer hpc hper R hc O hC K x i j hr hle hR hg
    I.F I.hpi I.hppi I.hpsi I.hpj I.hppj I.hpsj I.hPi I.hPj I.hri I.hrj I.hU I.hUH I.hbal I.hrange I.hd I.hτi I.hτj
    I.Sw I.hSw I.hSwH hu
  obtain ⟨-, hNi⟩ := summandAlg_gradedSimple I.F.fibreAlgebra_special hr I.hd I.hpi I.hppi I.hpsi I.hτi
  obtain ⟨-, hNj⟩ := summandAlg_gradedSimple I.F.fibreAlgebra_special hr I.hd I.hpj I.hppj I.hpsj I.hτj
  have hJ1 := I.F.signedImageJ_iso I.hpi I.hppi I.hpsi I.hpj I.hppj I.hpsj I.Uh I.hPi I.hPj I.hri I.hrj I.hU I.hUH I.hbal
  have hJ2 := I.F.signedImageJ_range I.hpi I.hppi I.hpsi I.hpj I.hppj I.hpsj I.Uh I.hPi I.hPj I.hri I.hrj
  have h1 : (I.F.signedImageJ I.hpi I.hppi I.hpsi I.hpj I.hppj I.hpsj I.Uh * I.Sw)ᴴ *
      (I.F.signedImageJ I.hpi I.hppi I.hpsi I.hpj I.hppj I.hpsj I.Uh * I.Sw) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ I.Sw, hJ1, Matrix.one_mul, I.hSw]
  have h2 : (I.F.signedImageJ I.hpi I.hppi I.hpsi I.hpj I.hppj I.hpsj I.Uh * I.Sw) *
      (I.F.signedImageJ I.hpi I.hppi I.hpsi I.hpj I.hppj I.hpsj I.Uh * I.Sw)ᴴ =
      K.ω [Z₀] [Z₀] ((chartDomainProj M xfer roots conj keep positive d lxfer hpc R e i j).submatrix
        (chartSingleLift M xfer roots conj keep positive d hpc k (Z₀)) (chartSingleLift M xfer roots conj keep positive d hpc k (Z₀))) := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc I.Sw, I.hSwH, Matrix.one_mul, hJ2]
    exact I.hrange
  intro p q Φ
  exact ⟨c₀, hc0, hu, h6 p q Φ,
    chart_dual_closure M xfer roots conj keep positive d lxfer hpc hper R hc K x i j
      (A := (gTensorAlg (summandAlg I.F.fibreAlgebra I.pj I.hpj I.hppj I.hpsj)
        (summandAlg I.F.fibreAlgebra I.pi I.hpi I.hppi I.hpsi)).standardize)
      (I.F.signedImageJ I.hpi I.hppi I.hpsi I.hpj I.hppj I.hpsj I.Uh * I.Sw) h1 h2 hu Φ (h6 p q Φ) hscal⟩

/-! ### The numbered summands in the fibre algebra at the cut -/

section Fibre

variable (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e) {O : OuterOpening (shoreFamily M)}
  (hCN : InNumberedC M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O e)
  (K : CutSignedCoords (Kc))

set_option quotPrecheck false in
set_option hygiene false in
local notation "hCw" => chart_word_agree_of_inNumberedC M xfer roots conj keep positive d lxfer hpc R O hCN

set_option quotPrecheck false in
set_option hygiene false in
local notation "FD" => signedFibreData M xfer roots conj keep positive d lxfer hpc hper R hc.2.1 hc.2.2 hc.1 hCw K

set_option quotPrecheck false in
set_option hygiene false in
local notation "SF" => signedFibreAlg M xfer roots conj keep positive d lxfer hpc hper R hc.2.1 hc.2.2 hc.1 hCw K

set_option quotPrecheck false in
set_option hygiene false in
local notation "SE" => summandElt M xfer roots conj keep positive d lxfer hpc hper R hc.2.1 hc.2.2 hc.1 hCw K

/-- The element of a numbered summand is idempotent. -/
theorem summandElt_idem (i : Cs.X centreSortJ) : (SF).mul (SE i) (SE i) = SE i :=
  (FD).mul_self_of_reading (summandCut_mem M xfer roots conj keep positive d lxfer hpc hper R e i)
    (summandCut_idem M xfer roots conj keep positive d lxfer hpc hper R hc.2.1 i)
    (signedFibreAlg_summand_leftMat M xfer roots conj keep positive d lxfer hpc hper R hc.2.1 hc.2.2 hc.1 hCw K i)

/-- The element of a numbered summand is self-adjoint. -/
theorem summandElt_sstar (i : Cs.X centreSortJ) : (SF).sstar (SE i) = SE i :=
  (FD).sstar_of_reading (summandCut_mem M xfer roots conj keep positive d lxfer hpc hper R e i)
    (summandCut_herm M xfer roots conj keep positive d lxfer hpc hper R hc.2.2 i)
    (signedFibreAlg_summand_leftMat M xfer roots conj keep positive d lxfer hpc hper R hc.2.1 hc.2.2 hc.1 hCw K i)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Uw" => pairIdent M xfer roots conj keep positive d lxfer hpc R (BA) (zeroAlgU M xfer roots conj keep positive d hpc) e

set_option quotPrecheck false in
set_option hygiene false in
local notation "HM" => fun (i j : Cs.X centreSortJ) => cutPair_mems M xfer roots conj keep positive d lxfer hpc hper R (BA)
  (zeroAlgU_spec M xfer roots conj keep positive d hpc) hc.2.1 hc.1 hc.2.2 hCw
  (zeroAlgSummand_isLiftMap M xfer roots conj keep positive d lxfer hpc hper R i)
  (zeroAlgSummand_isLiftMap M xfer roots conj keep positive d lxfer hpc hper R j)

set_option quotPrecheck false in
set_option hygiene false in
local notation "SA" => fun (i : Cs.X centreSortJ) => summandAlg (SF) (SE i)
  (summandElt_evenCentral M xfer roots conj keep positive d lxfer hpc hper R hc.2.1 hc.2.2 hc.1 hCw K i)
  (summandElt_idem M xfer roots conj keep positive d lxfer hpc hper R hc hCN K i)
  (summandElt_sstar M xfer roots conj keep positive d lxfer hpc hper R hc hCN K i)

set_option maxHeartbeats 1600000 in
/-- **The core inputs of the signed reading at the cut** (Lemma 15.72, Step 8): the fibre algebra of `𝔄` at `e`, the
elements of the numbered summands `i`, `j`, the identification `Û` of rule (L2), the summands of the dimension `r`
(from a fine cut whose vacuum has the dimension `r`), for two summands with the cut pair in the balanced part, with the Koszul
exchange `Σ` and the reading of the product of `𝖠₀` on `B_j ⊗ B_i^{sop}` through `J Σ`. -/
def cutSignedPairCore (i j : Cs.X centreSortJ) {r : ℕ} (hr : 0 < r) (cF : FineCut d)
    (hg : (cF.vacuum.V.dB : ℂ) = r)
    (hb : ChartPairBalanced M xfer roots conj keep positive d lxfer hpc R e i j) :
    CutSignedPairCore M xfer roots conj keep positive d lxfer hpc hper R K i j r where
  F := FD
  pi := SE i
  pj := SE j
  hpi := summandElt_evenCentral M xfer roots conj keep positive d lxfer hpc hper R hc.2.1 hc.2.2 hc.1 hCw K i
  hppi := summandElt_idem M xfer roots conj keep positive d lxfer hpc hper R hc hCN K i
  hpsi := summandElt_sstar M xfer roots conj keep positive d lxfer hpc hper R hc hCN K i
  hpj := summandElt_evenCentral M xfer roots conj keep positive d lxfer hpc hper R hc.2.1 hc.2.2 hc.1 hCw K j
  hppj := summandElt_idem M xfer roots conj keep positive d lxfer hpc hper R hc hCN K j
  hpsj := summandElt_sstar M xfer roots conj keep positive d lxfer hpc hper R hc hCN K j
  Pi := summandCut M xfer roots conj keep positive d lxfer hpc R e i
  Pj := summandCut M xfer roots conj keep positive d lxfer hpc R e j
  hPi := summandCut_mem M xfer roots conj keep positive d lxfer hpc hper R e i
  hPj := summandCut_mem M xfer roots conj keep positive d lxfer hpc hper R e j
  hri := signedFibreAlg_summand_leftMat M xfer roots conj keep positive d lxfer hpc hper R hc.2.1 hc.2.2 hc.1 hCw K i
  hrj := signedFibreAlg_summand_leftMat M xfer roots conj keep positive d lxfer hpc hper R hc.2.1 hc.2.2 hc.1 hCw K j
  Uh := Uw
  hU := ((HM) i j).1
  hUH := ((HM) i j).2.1
  hbal := SignedFrobData.omega_hbal (ω := K) (X := [BA]) Uw ((HM) i j).1 ((HM) i j).2.1 ((HM) i j).2.2.2.2.1 ((HM) i j).2.2.2.2.2
    (summandCut_pair_balance_of_balanced M xfer roots conj keep positive d lxfer hpc hper R hc
      (zeroAlgPass_leftMulR_of_inNumberedC M xfer roots conj keep positive d lxfer hpc R hc hCN) hCw i j
      hb)
  hrange := by
    erw [← K.adj _ ((HM) i j).1, ← K.comp _ _ ((HM) i j).2.2.2.2.1 ((HM) i j).2.1,
      ← K.comp _ _ ((HM) i j).1 ((HM) i j).2.2.2.2.2,
      ← chartDomainProj_eq_pairConj M xfer roots conj keep positive d lxfer hpc hper R hc hCw i j]
    rfl
  hd := signedFibre_blocks_k M xfer roots conj keep positive d lxfer hpc hper R hc.2.1 hc.2.2 hc.1 hCw (FD)
    rfl rfl rfl rfl rfl rfl
    (signedFibreData_sepMemsCut M xfer roots conj keep positive d lxfer hpc hper R hc.2.1 hc.2.2 hc.1 hCw K) cF hr hg
  hτi := (summandElt_τ_vacuum M xfer roots conj keep positive d lxfer hpc hper R hc.2.1 hc.2.2 hc.1 hCw K cF i).trans hg
  hτj := (summandElt_τ_vacuum M xfer roots conj keep positive d lxfer hpc hper R hc.2.1 hc.2.2 hc.1 hCw K cF j).trans hg
  Sw := koszulSwapN (SA i) (SA j)
  hSw := koszulSwapN_unitary
  hSwH := koszulSwapN_unitary'
  hSwγ := γ_koszulSwapN
  hmul := by
    obtain ⟨c, hc0, h⟩ := pairAlgOp_std_mulReading M xfer roots conj keep positive d lxfer hpc hper R K hc.2.1 hc.1 hCw
      hc.2.2 (FD) rfl (summandElt_evenCentral M xfer roots conj keep positive d lxfer hpc hper R hc.2.1 hc.2.2 hc.1 hCw K i)
      (summandElt_idem M xfer roots conj keep positive d lxfer hpc hper R hc hCN K i)
      (summandElt_sstar M xfer roots conj keep positive d lxfer hpc hper R hc hCN K i)
      (summandElt_evenCentral M xfer roots conj keep positive d lxfer hpc hper R hc.2.1 hc.2.2 hc.1 hCw K j)
      (summandElt_idem M xfer roots conj keep positive d lxfer hpc hper R hc hCN K j)
      (summandElt_sstar M xfer roots conj keep positive d lxfer hpc hper R hc hCN K j)
      (summandCut_mem M xfer roots conj keep positive d lxfer hpc hper R e i)
      (summandCut_mem M xfer roots conj keep positive d lxfer hpc hper R e j)
      (signedFibreAlg_summand_leftMat M xfer roots conj keep positive d lxfer hpc hper R hc.2.1 hc.2.2 hc.1 hCw K i)
      (signedFibreAlg_summand_leftMat M xfer roots conj keep positive d lxfer hpc hper R hc.2.1 hc.2.2 hc.1 hCw K j)
      (SignedFrobData.omega_hbal (ω := K) (X := [BA]) Uw ((HM) i j).1 ((HM) i j).2.1 ((HM) i j).2.2.2.2.1 ((HM) i j).2.2.2.2.2
        (summandCut_pair_balance_of_balanced M xfer roots conj keep positive d lxfer hpc hper R hc
          (zeroAlgPass_leftMulR_of_inNumberedC M xfer roots conj keep positive d lxfer hpc R hc hCN) hCw i j
          hb))
    have hs : (((gTensorAlg (SA j) (SA i)).standardScale : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr FinSuperStarAlgebra.standardScale_ne_zero
    refine ⟨(((gTensorAlg (SA j) (SA i)).standardScale : ℝ) : ℂ) * c, mul_ne_zero hs hc0, fun y y' => ?_⟩
    have h' := h y y'
    rw [FinSuperStarAlgebra.standardize_mul] at h'
    calc (gTensorAlg (SA j) (SA i)).mul y y' =
        (((gTensorAlg (SA j) (SA i)).standardScale : ℝ) : ℂ) •
          ((((gTensorAlg (SA j) (SA i)).standardScale : ℝ) : ℂ)⁻¹ • (gTensorAlg (SA j) (SA i)).mul y y') := by
          rw [smul_smul, mul_inv_cancel₀ hs, one_smul]
      _ = _ := by erw [h', smul_smul]; rfl

/-- **The signed reading of the algebra of a cut piece at the cut** (Lemma 15.72(ii)): from the core inputs at `K`
with the unit and the closures read through every chart. -/
theorem cutPieceSignedReading_of_cut (x : Cs.X pieceSort) (i j : Cs.X centreSortJ) {r : ℕ} (hr : 0 < r)
    (Ic : CutSignedPairCore M xfer roots conj keep positive d lxfer hpc hper R K i j r) (htr : CutSignedPairCore.TraceReading M xfer roots conj keep positive d lxfer hpc hper R Ic x) :
    CutPieceSignedReading M xfer roots conj keep positive d lxfer hpc hper R K x e i j r :=
  cutPieceSignedReading_of_pairInputs M xfer roots conj keep positive d lxfer hpc hper R K x i j hr ⟨Ic, htr⟩

include hc hCN in
set_option maxHeartbeats 1600000 in
/-- **The signed reading of the algebra of a cut piece at the cut, from the printed inputs** (Lemma 15.72(ii)): at
a central projection `e` of `𝒩` in `𝒞`, for two numbered summands with the cut pair in the balanced part whose cuts have the trace
`r` the dimension of the vacuum of a fine cut, a piece with the right closure `r L_(sp′)` and the closed Gram of the
cut chart a multiple of the projection of the domain,
in every signed coordinates `K` at `e` the algebra of the cut piece is `End(ℂ^{p|q})`, `p + q = r`. -/
theorem cutPieceSignedReading_of_printed (x : Cs.X pieceSort) (i j : Cs.X centreSortJ) {r : ℕ} (hr : 0 < r)
    (cF : FineCut d) (hg : (cF.vacuum.V.dB : ℂ) = r)
    (hb : ChartPairBalanced M xfer roots conj keep positive d lxfer hpc R e i j)
    (hle : regAlgProd (frobRegAlg R) e (leftEndProj M xfer roots conj keep positive d lxfer hpc R
      (pieceProj M xfer roots conj keep positive d lxfer hpc R x)) = e)
    (hR : SymPlGH.Evaluation.Odd.Codes.ptrR (pieceProj M xfer roots conj keep positive d lxfer hpc R x) =
      (r : ℂ) • leftMulR (frobRegAlg R) (leftEndProj M xfer roots conj keep positive d lxfer hpc R
        (pieceProj M xfer roots conj keep positive d lxfer hpc R x)))
    {γ : ℂ} (hgr : chartClosedGram (chartSliceArray (chartSlices M xfer roots conj keep positive d hpc))
      (leftCut M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x)) =
      γ • chartDomainProj M xfer roots conj keep positive d lxfer hpc R e i j)
    :
    CutPieceSignedReading M xfer roots conj keep positive d lxfer hpc hper R K x e i j r := by
  have hagree : leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (Z₀).L (Z₀).L ℂ) =
      SymPlGH.Paper.numberedRightAct (frobRegAlg R)
        (frobRefPass R (bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) (Z₀))) e := by
    obtain ⟨hc1, hp⟩ := (inNumberedC_iff M xfer roots conj keep positive d lxfer
      (partCFamily M xfer roots conj keep positive d hpc) R O e).mp hCN
    exact ((agree_iff_passNatural R (bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) (Z₀))
      e hc1).mpr (hp (Z₀))).symm
  have hscal : ∀ a ∈ chartDomain M xfer roots conj keep positive d lxfer hpc R e i j,
      IsCalcPoint M xfer roots conj keep positive d lxfer hpc hper R e a → ∃ c' : ℂ,
      SymPlGH.Evaluation.Odd.Codes.ptrR (pieceChartN M xfer roots conj keep positive d lxfer hpc R e
          (pieceProj M xfer roots conj keep positive d lxfer hpc R x) a) = c' • leftMulR (frobRegAlg R) e :=
    fun a _ hpt => ptrR_pieceChartN_calcPoint_scalar M xfer roots conj keep positive d lxfer hpc hper R hc hagree K x a hpt
  obtain ⟨c₀, hc0, hu⟩ := pairAlgOp_std_unitReading M xfer roots conj keep positive d lxfer hpc hper R K hc.2.1 hc.1 hCw
      hc.2.2 (FD) rfl (summandElt_evenCentral M xfer roots conj keep positive d lxfer hpc hper R hc.2.1 hc.2.2 hc.1 hCw K i)
      (summandElt_idem M xfer roots conj keep positive d lxfer hpc hper R hc hCN K i)
      (summandElt_sstar M xfer roots conj keep positive d lxfer hpc hper R hc hCN K i)
      (summandElt_evenCentral M xfer roots conj keep positive d lxfer hpc hper R hc.2.1 hc.2.2 hc.1 hCw K j)
      (summandElt_idem M xfer roots conj keep positive d lxfer hpc hper R hc hCN K j)
      (summandElt_sstar M xfer roots conj keep positive d lxfer hpc hper R hc hCN K j)
      (summandCut_mem M xfer roots conj keep positive d lxfer hpc hper R e i)
      (summandCut_mem M xfer roots conj keep positive d lxfer hpc hper R e j)
      (signedFibreAlg_summand_leftMat M xfer roots conj keep positive d lxfer hpc hper R hc.2.1 hc.2.2 hc.1 hCw K i)
      (signedFibreAlg_summand_leftMat M xfer roots conj keep positive d lxfer hpc hper R hc.2.1 hc.2.2 hc.1 hCw K j)
      (SignedFrobData.omega_hbal (ω := K) (X := [BA]) Uw ((HM) i j).1 ((HM) i j).2.1 ((HM) i j).2.2.2.2.1 ((HM) i j).2.2.2.2.2
        (summandCut_pair_balance_of_balanced M xfer roots conj keep positive d lxfer hpc hper R hc
          (zeroAlgPass_leftMulR_of_inNumberedC M xfer roots conj keep positive d lxfer hpc R hc hCN) hCw i j
          hb))
  exact cutPieceSignedReading_of_cut M xfer roots conj keep positive d lxfer hpc hper R K x i j hr
    (cutSignedPairCore M xfer roots conj keep positive d lxfer hpc hper R hc hCN K i j hr cF hg hb)
    (cutPairCore_traceReading M xfer roots conj keep positive d lxfer hpc hper R hc O hCN K x i j hr hle hR hgr
      (cutSignedPairCore M xfer roots conj keep positive d lxfer hpc hper R hc hCN K i j hr cF hg hb) hu hc0 hscal)

end Fibre

end SymPlGH.Paper.Section15Steps
