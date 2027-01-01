module

public import SymPlGH.Paper.Section15PiecesChartSignedPairRead
public import SymPlGH.Paper.Section15PiecesChartRegularUnitCore
public import SymPlGH.Paper.Section15PiecesChartSignedFibreAlgCut

/-!
# The coordinates read the unit of the summand (Lemma 15.72(ii))

At the family of Lemma 15.67(a) with one numbering adjoined, at a cut `e` with signed coordinates `K`, with the fibre
algebra `F` of `𝔄` at `e` whose product and unit are the readings of `μ = L_e (1 ⊗ m)` and `η = L_e (1 ⊗ u)`:

* `zeroPairMulWord_unitR`: the unit of `𝖠₀` on the words is a right unit of its product;
* `pairUnit_rightUnit`: its reading `w` is a right unit of the reading of the product of `𝖠₀`;
* `pairIdent_gram`: the reading `W` of the identification `Û` is an isometry;
* `pairUnit_eq`: **`w = s W^* (η ⊗ η)`**, `s = fineCount d true · fineCount d false`;
* `pairAlgOp_unit_eq`: `J′^* w = (s^{1/2} c)^2` times the unit of `B_j ⊗ B_i^{sop}`;
* `pairAlgOp_std_unitReading`: **the unit of the standardised `B_j ⊗ B_i^{sop}` is a nonzero multiple of `J′^* w`**.

Paper: Lemma 15.72(ii) (the coordinates read the product and the unit of the summand); Lemma 15.72, Step 8.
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
  SymPlGH.Algebra.SuperStar SymPlGH.Algebra.SuperStar.FinSuperStarAlgebra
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
local notation "BA" => gradeZeroAlgBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k) {e : Fin k → ℂ}

set_option quotPrecheck false in
set_option hygiene false in
local notation "Kc" => cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e

set_option quotPrecheck false in
set_option hygiene false in
local notation "sZ" => chartSingleLift M xfer roots conj keep positive d hpc k (Z₀)

set_option quotPrecheck false in
set_option hygiene false in
local notation "W₀" => zeroAlgU M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Uh₀" => pairIdent M xfer roots conj keep positive d lxfer hpc R (BA) (W₀) e

set_option quotPrecheck false in
set_option hygiene false in
local notation "PZ" => K.ω [Z₀, Z₀] [Z₀] (wordLeft M xfer roots conj keep positive d lxfer hpc R [Z₀] e *
  ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ zeroPairMulWord M xfer roots conj keep positive d hpc))

set_option quotPrecheck false in
set_option hygiene false in
local notation "jW" => (K.ω [Z₀] [BA, BA] (Uh₀))ᴴ

set_option quotPrecheck false in
set_option hygiene false in
local notation "mZ" => (zeroAlgScale M d)⁻¹ • ChartRegularPair.image K (zeroMulWord M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "s₂" => K.split [BA] [BA]

variable (K : CutSignedCoords (Kc))
  (he : regAlgProd (frobRegAlg R) e e = e) (hc : RegAlgCentral (frobRegAlg R) e)
  (hC : ∀ W : List (LiftObj M xfer roots conj keep positive d hpc),
    wordRight M xfer roots conj keep positive d lxfer hpc R W e = wordLeft M xfer roots conj keep positive d lxfer hpc R W e)
  (hs : regAlgStar (frobRegAlg R) e = e)

set_option quotPrecheck false in
set_option hygiene false in
local notation "ζ₀" => zeroPairUnitCol M xfer roots conj keep positive d hpc

/-- The tensor of the identity of a letter with a map from the empty word is the map beside the identity. -/
theorem wordTensor_one_eq_pairOneKron (B : LiftObj M xfer roots conj keep positive d hpc)
    (X : Matrix (wordL M xfer roots conj keep positive d hpc [B]) (wordL M xfer roots conj keep positive d hpc []) ℂ) :
    wordTensor M xfer roots conj keep positive d hpc
      (1 : Matrix (wordL M xfer roots conj keep positive d hpc [B]) (wordL M xfer roots conj keep positive d hpc [B]) ℂ) X =
      pairOneKron M xfer roots conj keep positive d hpc B X := by
  ext ⟨a, b, u⟩ ⟨c, v⟩
  have : Subsingleton (wordL M xfer roots conj keep positive d hpc []) := inferInstanceAs (Subsingleton Unit)
  show (1 : Matrix (wordL M xfer roots conj keep positive d hpc [B]) (wordL M xfer roots conj keep positive d hpc [B]) ℂ)
      (a, _) (c, _) * X (b, u) v = (1 : Matrix B.L B.L ℂ) a c * X (b, u) v
  simp [Matrix.one_apply, eq_iff_true_of_subsingleton]

/-- **The unit of `𝖠₀` on the words is a right unit of its product**: `m (1 ⊗ u) = 1` on `[𝖠₀]`. -/
theorem zeroPairMulWord_unitR :
    zeroPairMulWord M xfer roots conj keep positive d hpc *
      unitRightW M xfer roots conj keep positive d hpc (Z₀) (ζ₀) = 1 := by
  have hU := (chartProductLift_exists M xfer roots conj keep positive d hpc).choose_spec.choose_spec.1
  have hml := (chartProductLift_exists M xfer roots conj keep positive d hpc).choose_spec.choose_spec.2
  have hfl := (chartUnitLift_exists M xfer roots conj keep positive d hpc).choose_spec
  have hlaws := chart_pairs_laws d (Z₀).X.iso (chartInclusion_range M xfer roots conj keep positive d hpc)
  have hs : (loopScale d true : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (loopProj_spec d true).1.ne'
  have h := codeWord_unitR M xfer roots conj keep positive d hpc (Z₀)
    (chartLiftCode M xfer roots conj keep positive d hpc hU hml hfl (loopScale d true : ℂ) hlaws).frob
  rw [chartLiftCode_m, chartLiftCode_unit] at h
  have e1 : codeMulWord M xfer roots conj keep positive d hpc (Z₀)
      ((loopScale d true : ℂ)⁻¹ • ((chartProductLift_exists M xfer roots conj keep positive d hpc).choose_spec.choose *
        ((chartProductLift_exists M xfer roots conj keep positive d hpc).choose)ᴴ)) =
      (loopScale d true : ℂ)⁻¹ • zeroPairMulWord M xfer roots conj keep positive d hpc := by
    unfold codeMulWord
    rw [Matrix.smul_kronecker, Matrix.submatrix_smul]
    rfl
  have e2 : unitRightW M xfer roots conj keep positive d hpc (Z₀) (codeUnitWord M xfer roots conj keep positive d hpc (Z₀)
      ((loopScale d true : ℂ) • bundleUnitVec M xfer roots conj keep positive d hpc (Z₀)
        (chartUnitLift_exists M xfer roots conj keep positive d hpc).choose)) =
      (loopScale d true : ℂ) • unitRightW M xfer roots conj keep positive d hpc (Z₀) (ζ₀) := by
    unfold unitRightW pairOneKron
    rw [← Matrix.kronecker_smul]
    congr 1
  rw [e1, e2, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hs, one_smul] at h
  exact h

include hper in
/-- The unit of `𝖠₀` on the words, cut by `e`, is read in signed coordinates. -/
theorem pairUnit_reads :
    ChartRegularPair.Reads M xfer roots conj keep positive d lxfer hpc hper R K (ζ₀)
      (K.ω [] [Z₀] (cutOneKron M xfer roots conj keep positive d lxfer hpc R e (ζ₀))) :=
  ChartRegularPair.reads_of_smul K (ζ₀) (unitCol_isWordLiftMap M xfer roots conj keep positive d lxfer hpc hper (Z₀)
    (chartUnit_F0 M xfer roots conj keep positive d hpc) _
    (chartUnitLift_exists M xfer roots conj keep positive d hpc).choose_spec R)

include hper in
/-- The product of `𝖠₀` on the words, cut by `e`, is read in signed coordinates. -/
theorem pairMul_reads :
    ChartRegularPair.Reads M xfer roots conj keep positive d lxfer hpc hper R K
      (zeroPairMulWord M xfer roots conj keep positive d hpc) (PZ) := by
  have hU := (chartProductLift_exists M xfer roots conj keep positive d hpc).choose_spec.choose_spec.1
  have hml := (chartProductLift_exists M xfer roots conj keep positive d hpc).choose_spec.choose_spec.2
  exact ChartRegularPair.reads_of_smul K _
    (prodWord_isWordLiftMap M xfer roots conj keep positive d lxfer hpc hper hU (cm := 1) one_ne_zero
      (by rw [one_smul]; exact chartProduct_F0 M xfer roots conj keep positive d hpc) hml R)

set_option quotPrecheck false in
set_option hygiene false in
local notation "wv" => fun s => ∑ t, K.ω [] [Z₀] (wordLeft M xfer roots conj keep positive d lxfer hpc R [Z₀] e *
  ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ zeroPairUnitCol M xfer roots conj keep positive d hpc)) s t

include he hc hC in
/-- **The reading `w` of the unit of `𝖠₀` is a right unit of the reading of its product**. -/
theorem pairUnit_rightUnit (x : K.S [Z₀] → ℂ) :
    PZ *ᵥ (fun s => x (K.split [Z₀] [Z₀] s).1 * (wv) (K.split [Z₀] [Z₀] s).2) = x := by
  have hT := ChartRegularPair.Reads.tensor he hc hC (ChartRegularPair.reads_id K [Z₀])
    (pairUnit_reads M xfer roots conj keep positive d lxfer hpc hper R K)
  rw [wordTensor_one_eq_pairOneKron] at hT
  have hcomp := ChartRegularPair.Reads.comp he (pairMul_reads M xfer roots conj keep positive d lxfer hpc hper R K) hT
  have heq := ChartRegularPair.Reads.eq hcomp (ChartRegularPair.reads_id K [Z₀])
    (zeroPairMulWord_unitR M xfer roots conj keep positive d hpc)
  have hv := congrArg (fun A => A *ᵥ x) heq
  simp only [one_mulVec] at hv
  rw [← mulVec_mulVec] at hv
  refine Eq.trans (congrArg (fun v => PZ *ᵥ v) ?_) hv
  symm
  erw [Matrix.submatrix_mulVec_equiv]
  have hx : x ∘ (K.split [Z₀] []).symm = SymPlGH.Algebra.SuperStar.vecTensor x (fun _ => (1 : ℂ)) := by
    funext ⟨a, i⟩
    have h := K.split_unitR [Z₀] [] rfl ((K.split [Z₀] []).symm (a, i))
    rw [Equiv.apply_symm_apply] at h
    simp only [Function.comp_apply, SymPlGH.Algebra.SuperStar.vecTensor, mul_one]
    exact congrArg x h.symm
  erw [hx, kron_mulVec_vecTensor, one_mulVec]
  funext s
  simp only [Function.comp_apply, SymPlGH.Algebra.SuperStar.vecTensor, Matrix.mulVec, dotProduct, mul_one]
  rfl

include he hs in
/-- The identification `Û` followed by its adjoint is the identity of the word of the juxtaposition, cut by `e`. -/
theorem pairIdent_adj_mul (B : LiftObj M xfer roots conj keep positive d hpc) {U : Matrix (B.L × B.L) (B.juxt B).L ℂ}
    (hU : Uᴴ * U = 1) :
    (pairIdent M xfer roots conj keep positive d lxfer hpc R B U e)ᴴ * pairIdent M xfer roots conj keep positive d lxfer hpc R B U e =
      wordLeft M xfer roots conj keep positive d lxfer hpc R [B.juxt B] e := by
  rw [pairIdent_conjTranspose M xfer roots conj keep positive d lxfer hpc R B hs, pairIdent, Matrix.mul_assoc,
    ← Matrix.mul_assoc (wordLeft M xfer roots conj keep positive d lxfer hpc R [B, B] e),
    wordLeft_idem M xfer roots conj keep positive d lxfer hpc R he,
    wordLeft_one_kron_comm M xfer roots conj keep positive d lxfer hpc R e, ← Matrix.mul_assoc,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, ← juxtWordMap_conjTranspose,
    juxtWordMap_gram M xfer roots conj keep positive d hpc B B hU, one_smul, Matrix.one_kronecker_one,
    Matrix.one_mul]

set_option maxHeartbeats 1000000 in
include he hs in
/-- **The reading `W` of the identification `Û` is an isometry**: `W^* W = 1`. -/
theorem pairIdent_gram (x : K.S [Z₀] → ℂ) : jW *ᵥ ((K.ω [Z₀] [BA, BA] (Uh₀)) *ᵥ x) = x := by
  have hu := zeroAlgU_spec M xfer roots conj keep positive d hpc
  have hm := pairIdent_mem M xfer roots conj keep positive d lxfer hpc hper R (BA) hu e
  have hmH := cutLiftCalc_adj_mem M xfer roots conj keep positive d lxfer hpc hper R hs hm
  have hid := K.id [Z₀]
  rw [mulVec_mulVec, ← K.adj _ hm, ← K.comp _ _ hm hmH,
    pairIdent_adj_mul M xfer roots conj keep positive d lxfer hpc R he hs (BA) hu.1]
  erw [hid, one_mulVec]

set_option quotPrecheck false in
set_option hygiene false in
local notation "Bi" => summandAlg F.fibreAlgebra pi hpi hppi hpsi

set_option quotPrecheck false in
set_option hygiene false in
local notation "Bj" => summandAlg F.fibreAlgebra pj hpj hppj hpsj

set_option quotPrecheck false in
set_option hygiene false in
local notation "Vi" => summandIso F.fibreAlgebra pi hppi hpsi

set_option quotPrecheck false in
set_option hygiene false in
local notation "Vj" => summandIso F.fibreAlgebra pj hppj hpsj

set_option quotPrecheck false in
set_option hygiene false in
local notation "VV" => (F.summandPairIso hpi hppi hpsi hpj hppj hpsj :
  Matrix (K.S [BA, BA]) (Fin (F.pairAlg hpi hppi hpsi hpj hppj hpsj).N) ℂ)

set_option quotPrecheck false in
set_option hygiene false in
local notation "JOp" => F.signedImageJOp hpi hppi hpsi hpj hppj hpsj (Uh₀)

set_option quotPrecheck false in
set_option hygiene false in
local notation "ΣN" => koszulSwapN (summandAlg F.fibreAlgebra pi hpi hppi hpsi) (summandAlg F.fibreAlgebra pj hpj hppj hpsj)

variable (F : SignedFrobData K [BA] [])
  (hFμ : F.μ = cutOneKron M xfer roots conj keep positive d lxfer hpc R e (zeroMulWord M xfer roots conj keep positive d hpc))
  {pi pj : Fin F.fibreAlgebra.N → ℂ}
  (hpi : F.fibreAlgebra.EvenCentral pi) (hppi : F.fibreAlgebra.mul pi pi = pi) (hpsi : F.fibreAlgebra.sstar pi = pi)
  (hpj : F.fibreAlgebra.EvenCentral pj) (hppj : F.fibreAlgebra.mul pj pj = pj) (hpsj : F.fibreAlgebra.sstar pj = pj)
  {Pi Pj : Matrix ((liftFrame M xfer roots conj keep positive d lxfer hpc R).L [BA])
    ((liftFrame M xfer roots conj keep positive d lxfer hpc R).L [BA]) ℂ}
  (hPi : Pi ∈ (Kc).maps [BA] [BA]) (hPj : Pj ∈ (Kc).maps [BA] [BA])
  (hri : (K.ω [BA] [BA] Pi).submatrix F.fibreAlgebraE.symm F.fibreAlgebraE.symm = F.fibreAlgebra.leftMat pi)
  (hrj : (K.ω [BA] [BA] Pj).submatrix F.fibreAlgebraE.symm F.fibreAlgebraE.symm = F.fibreAlgebra.leftMat pj)
  (hbal : K.ω [Z₀] [BA, BA] (Uh₀) * (K.ω [Z₀] [BA, BA] (Uh₀))ᴴ *
      K.ω [BA, BA] [BA, BA] ((liftFrame M xfer roots conj keep positive d lxfer hpc R).prodMap Pi Pj) =
    K.ω [BA, BA] [BA, BA] ((liftFrame M xfer roots conj keep positive d lxfer hpc R).prodMap Pi Pj))



set_option quotPrecheck false in
set_option hygiene false in
local notation "AOp" => F.pairAlgOp hpi hppi hpsi hpj hppj hpsj

set_option quotPrecheck false in
set_option hygiene false in
local notation "ηv" => fun t : K.S [BA] => K.ω [] [BA] F.η t F.i0

/-- The reading of the unit of the fibre algebra, `ω(η) = c u`. -/
theorem fibreUnit_eq (t : K.S [BA]) : K.ω [] [BA] F.η t F.i0 = F.c * F.fibreAlgebra.u (F.fibreAlgebraE t) := by
  rw [F.fibreAlgebra_u]
  simp only [Pi.smul_apply, smul_eq_mul, Equiv.symm_apply_apply]
  rw [← mul_assoc, mul_inv_cancel₀ F.c_ne, one_mul]

/-- The reading of the unit of the fibre algebra is even. -/
theorem fibreUnit_par (t : K.S [BA]) (ht : K.ω [] [BA] F.η t F.i0 ≠ 0) : K.par [BA] t = 0 := by
  rw [fibreUnit_eq] at ht
  exact F.fibre_par (isHom_u (A := F.fibreAlgebra)) t (right_ne_zero_of_mul ht)

include hFμ in
/-- **The reading of the unit of the fibre algebra is a right unit of the product of `𝔄`**, up to `s^{-1/2}`. -/
theorem fibreUnit_right (x : K.S [BA] → ℂ) :
    (mZ) *ᵥ (fun u => x (s₂ u).1 * (ηv) (s₂ u).2) = (zeroAlgScale M d)⁻¹ • x := by
  have himg : ChartRegularPair.image K (zeroMulWord M xfer roots conj keep positive d hpc) = K.ω _ _ F.μ := by
    rw [hFμ]; rfl
  rw [smul_mulVec, himg]
  congr 1
  have h := F.omega_mu_mulVec (x ∘ F.fibreAlgebraE.symm) (F.c • F.fibreAlgebra.u)
  rw [FinSuperStarAlgebra.mul_smul, FinSuperStarAlgebra.mul_one'] at h
  refine Eq.trans ?_ (h.trans ?_)
  · congr 1
    funext u
    beta_reduce
    erw [fibreUnit_eq M xfer roots conj keep positive d lxfer hpc hper R K F]
    simp only [Function.comp_apply, Equiv.symm_apply_apply, Pi.smul_apply, smul_eq_mul]
  · funext t
    simp only [Function.comp_apply, Equiv.symm_apply_apply, Pi.smul_apply, smul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ F.c_ne, one_mul]

include hFμ in
/-- **The reading of the unit of the fibre algebra is a left unit of the product of `𝔄`**, up to `s^{-1/2}`. -/
theorem fibreUnit_left (x : K.S [BA] → ℂ) :
    (mZ) *ᵥ (fun u => (ηv) (s₂ u).1 * x (s₂ u).2) = (zeroAlgScale M d)⁻¹ • x := by
  have himg : ChartRegularPair.image K (zeroMulWord M xfer roots conj keep positive d hpc) = K.ω _ _ F.μ := by
    rw [hFμ]; rfl
  rw [smul_mulVec, himg]
  congr 1
  have h := F.omega_mu_mulVec (F.c • F.fibreAlgebra.u) (x ∘ F.fibreAlgebraE.symm)
  rw [FinSuperStarAlgebra.smul_mul, FinSuperStarAlgebra.one_mul'] at h
  refine Eq.trans ?_ (h.trans ?_)
  · congr 1
    funext u
    beta_reduce
    erw [fibreUnit_eq M xfer roots conj keep positive d lxfer hpc hper R K F]
    simp only [Function.comp_apply, Equiv.symm_apply_apply, Pi.smul_apply, smul_eq_mul]
  · funext t
    simp only [Function.comp_apply, Equiv.symm_apply_apply, Pi.smul_apply, smul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ F.c_ne, one_mul]

include he hc hC hs hFμ in
/-- **The reading of the unit of `𝖠₀`**: `w = s W^* (ω(η) ⊗ ω(η))`, `s = (s^{1/2})^2`. -/
theorem pairUnit_eq :
    (wv) = (zeroAlgScale M d) ^ 2 • (jW *ᵥ fun t => (ηv) (s₂ t).1 * (ηv) (s₂ t).2) := by
  have SL := ChartRegularPair.chart_regular_pair_choice M xfer roots conj keep positive d lxfer hpc hper R K he hc hC hs
  have hprod : ∀ b : K.S [BA, BA] → ℂ,
      PZ *ᵥ (fun s => (jW *ᵥ fun t => (ηv) (s₂ t).1 * (ηv) (s₂ t).2) (K.split [Z₀] [Z₀] s).1 *
        (jW *ᵥ b) (K.split [Z₀] [Z₀] s).2) =
      jW *ᵥ (((zeroAlgScale M d)⁻¹ * (zeroAlgScale M d)⁻¹) • b) := fun b =>
    (ChartRegularPair.SignedLaw.mulVec SL _ b).trans (congrArg _
      (ChartRegularPair.product_mulVec_units K (BA) _ (fibreUnit_par M xfer roots conj keep positive d lxfer hpc hper R K F)
        (fibreUnit_par M xfer roots conj keep positive d lxfer hpc hper R K F)
        (fibreUnit_right M xfer roots conj keep positive d lxfer hpc hper R K F hFμ)
        (fibreUnit_left M xfer roots conj keep positive d lxfer hpc hper R K F hFμ) b))
  have hw := pairIdent_gram M xfer roots conj keep positive d lxfer hpc hper R K he hs (wv)
  have h2 := hprod ((K.ω [Z₀] [BA, BA] (Uh₀)) *ᵥ (wv))
  rw [hw, mulVec_smul, hw] at h2
  have h1 := pairUnit_rightUnit M xfer roots conj keep positive d lxfer hpc hper R K he hc hC
    (jW *ᵥ fun t => (ηv) (s₂ t).1 * (ηv) (s₂ t).2)
  rw [h1] at h2
  have hz := zeroAlgScale_ne M d
  rw [h2, smul_smul, show zeroAlgScale M d ^ 2 * ((zeroAlgScale M d)⁻¹ * (zeroAlgScale M d)⁻¹) = 1 by field_simp,
    one_smul]

include hPi hPj hri hrj hbal in
/-- `J′^* W^* = Σ^* (V_i ⊗ V_j)^*`, on vectors. -/
theorem signedImageJOp_conjTranspose_jW (a : K.S [BA, BA] → ℂ) :
    (JOp)ᴴ *ᵥ (jW *ᵥ a) = (ΣN)ᴴ *ᵥ ((F.summandPairIso hpi hppi hpsi hpj hppj hpsj)ᴴ *ᵥ a) := by
  have hfix := F.summandPairIso_fix hpi hppi hpsi hpj hppj hpsj (Uh₀) hPi hPj hri hrj hbal
  have hfix' := congrArg Matrix.conjTranspose hfix
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose] at hfix'
  rw [mulVec_mulVec, mulVec_mulVec]
  congr 1
  rw [SignedFrobData.signedImageJOp, SignedFrobData.signedImageJ, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]
  congr 1

include he hc hC hs hFμ hPi hPj hri hrj hbal in
/-- **`J′^* w = (s^{1/2} c)^2 u`**, `u` the unit of `B_j ⊗ B_i^{sop}`: the coordinates read the unit of the summand. -/
theorem pairAlgOp_unit_eq : (JOp)ᴴ *ᵥ (wv) = (zeroAlgScale M d * F.c) ^ 2 • (AOp).u := by
  rw [pairUnit_eq M xfer roots conj keep positive d lxfer hpc hper R K he hc hC hs F hFμ, mulVec_smul,
    signedImageJOp_conjTranspose_jW M xfer roots conj keep positive d lxfer hpc hper R K F hpi hppi hpsi hpj hppj hpsj
      hPi hPj hri hrj hbal]
  have hA : (fun t : K.S [BA, BA] => K.ω [] [BA] F.η (s₂ t).1 F.i0 * K.ω [] [BA] F.η (s₂ t).2 F.i0) =
      fun t => (F.c • F.fibreAlgebra.u) (F.fibreAlgebraE (s₂ t).1) * (F.c • F.fibreAlgebra.u) (F.fibreAlgebraE (s₂ t).2) := by
    funext t
    erw [fibreUnit_eq M xfer roots conj keep positive d lxfer hpc hper R K F,
      fibreUnit_eq M xfer roots conj keep positive d lxfer hpc hper R K F]
    rfl
  erw [hA]
  erw [F.summandPairIso_conjTranspose_mulVec hpi hppi hpsi hpj hppj hpsj]
  rw [mulVec_smul, mulVec_smul, F.summandIso_conjTranspose_u hpi hppi hpsi, F.summandIso_conjTranspose_u hpj hppj hpsj,
    vecTensor_smul_left, vecTensor_smul_right, ofP_smul, ofP_smul, mulVec_smul, mulVec_smul,
    koszulSwapN_conjTranspose_pure (isHom_u (A := summandAlg F.fibreAlgebra pi hpi hppi hpsi))
      (isHom_u (A := summandAlg F.fibreAlgebra pj hpj hppj hpsj))]
  simp only [smul_smul, Bool.false_and, Bool.false_eq_true, ite_false, mul_one]
  congr 1
  ring

include he hc hC hs hFμ hPi hPj hri hrj hbal in
/-- **The unit of the standardised `B_j ⊗ B_i^{sop}`** is `σ (s^{1/2} c)^{-2}` times `J′^* w`, `σ` the standard
scale. -/
theorem pairAlgOp_std_unit_eq :
    (AOp).standardize.u = (((AOp).standardScale : ℂ) * ((zeroAlgScale M d * F.c) ^ 2)⁻¹) • ((JOp)ᴴ *ᵥ (wv)) := by
  rw [pairAlgOp_unit_eq M xfer roots conj keep positive d lxfer hpc hper R K he hc hC hs F hFμ hpi hppi hpsi hpj hppj
    hpsj hPi hPj hri hrj hbal, smul_smul, mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero 2 (mul_ne_zero (zeroAlgScale_ne M d) F.c_ne)), mul_one]
  rfl

include he hc hC hs hFμ hPi hPj hri hrj hbal in
/-- **Lemma 15.72(ii), the reading of the unit** (conjunct of `CutPieceSignedReading`) at
`Sg = (B_j ⊗ B_i^{sop})` standardised and `J′ = W^* (V_i ⊗ V_j) Σ`. -/
theorem pairAlgOp_std_unitReading :
    ∃ c : ℂ, c ≠ 0 ∧ (AOp).standardize.u = c • ((JOp)ᴴ *ᵥ fun s => ∑ t, K.ω [] [Z₀]
      (wordLeft M xfer roots conj keep positive d lxfer hpc R [Z₀] e *
        ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ zeroPairUnitCol M xfer roots conj keep positive d hpc)) s t) :=
  ⟨_, mul_ne_zero (Complex.ofReal_ne_zero.mpr FinSuperStarAlgebra.standardScale_ne_zero)
      (inv_ne_zero (pow_ne_zero 2 (mul_ne_zero (zeroAlgScale_ne M d) F.c_ne))),
    pairAlgOp_std_unit_eq M xfer roots conj keep positive d lxfer hpc hper R K he hc hC hs F hFμ hpi hppi hpsi hpj hppj
      hpsj hPi hPj hri hrj hbal⟩

end SymPlGH.Paper.Section15Steps
