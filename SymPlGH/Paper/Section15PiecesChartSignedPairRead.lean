module

public import SymPlGH.Paper.Section15PiecesChartSignedReading
public import SymPlGH.Paper.Section15PiecesChartSignedPairOp
public import SymPlGH.Paper.Section15PiecesChartSignedPairPure
public import SymPlGH.Paper.Section15PiecesChartRegularPairChoice
public import SymPlGH.Algebra.SuperStar.Rescale

/-!
# The coordinates read the product of the summand (Lemma 15.72(ii))

At the family of Lemma 15.67(a) with one numbering adjoined, at a cut `e` with signed coordinates `K`, with the fibre
algebra `F` of `𝔄` at `e` whose product is the reading of the product `μ = L_e (1 ⊗ m)` of `𝔄`, two numbered summands
`p_i`, `p_j` of `F` with their maps `P_i`, `P_j` of the calculus, and the identification `Û` of `𝖠₀` with `𝔄 ⊗ 𝔄`
(`pairIdent`) whose balance fixes `P_i ⊗ P_j`:

* `splitTensorL`: the tensor of two vectors in split coordinates, bilinear;
* `pairMul_legs`: the reading of the product of `𝖠₀` on the images of two pairs of homogeneous legs is the image of
  `(-1)^{(α₁ + α₂) β₁} (b₁ a₁) ⊗ (a₂ b₂)`;
* `pairMul_core`: compressed by `J′ = W^* (V_i ⊗ V_j) Σ`, it is the Koszul exchange of the product of
  `B_i^{sop} ⊗ B_j`, with the factor `(s^{1/2} c)^{-2}`;
* `pairAlgOp_mulReading`: **the product of `B_j ⊗ B_i^{sop}` is `(s^{1/2} c)^2` times the reading
  `J′^* ω(μ)(J′ ⊗ J′)` of the product of `𝖠₀`**;
* `pairAlgOp_mulReading_exact`: for `c = 1`, the rescaling of `B_j ⊗ B_i^{sop}` by `s` has the product exactly the
  reading.

Paper: Lemma 15.72(ii) (the coordinates read the product and the unit of the summand: the product of `Z₀` compressed by
`J` is the graded tensor product of the products of the summands, up to a nonzero constant); Lemma 15.72, Step 8 (the
product of the two actions, the first with the opposite product).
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

/-- **The tensor of two vectors in split coordinates**, `(a, b) ↦ (s ↦ a s₁ b s₂)`, bilinear. -/
def splitTensorL {S U : Type} (sp : S ≃ U × U) : (U → ℂ) →ₗ[ℂ] (U → ℂ) →ₗ[ℂ] (S → ℂ) :=
  LinearMap.mk₂ ℂ (fun a b s => a (sp s).1 * b (sp s).2)
    (fun _ _ _ => by funext s; simp only [Pi.add_apply]; ring)
    (fun _ _ _ => by funext s; simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ => by funext s; simp only [Pi.add_apply]; ring)
    (fun _ _ _ => by funext s; simp only [Pi.smul_apply, smul_eq_mul]; ring)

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

include he hc hC hs in
/-- **The reading of the product of `𝖠₀` on two pairs of homogeneous legs**: on the images under `W^*` of
`a₁ ⊗ a₂` and `a₁′ ⊗ a₂′`, legs of the parities `α₁`, `α₂`, `β₁`, it is the image of
`(-1)^{(α₁ + α₂) β₁} (a₁′ a₁) ⊗ (a₂ a₂′)`, the products of `𝔄` being `s^{-1/2}` times the readings of `m`. -/
theorem pairMul_legs (a1 a2 a1' a2' : K.S [BA] → ℂ) {α1 α2 β1 : ZMod 2}
    (h1 : ∀ s, a1 s ≠ 0 → K.par [BA] s = α1) (h2 : ∀ s, a2 s ≠ 0 → K.par [BA] s = α2)
    (h3 : ∀ s, a1' s ≠ 0 → K.par [BA] s = β1) :
    PZ *ᵥ (fun s => (jW *ᵥ fun t => a1 (s₂ t).1 * a2 (s₂ t).2) (K.split [Z₀] [Z₀] s).1 *
        (jW *ᵥ fun t => a1' (s₂ t).1 * a2' (s₂ t).2) (K.split [Z₀] [Z₀] s).2) =
      jW *ᵥ ((-1 : ℂ) ^ ((α1 + α2) * β1).val • fun z =>
        (mZ *ᵥ fun u => a1' (s₂ u).1 * a1 (s₂ u).2) (s₂ z).1 *
          (mZ *ᵥ fun u => a2 (s₂ u).1 * a2' (s₂ u).2) (s₂ z).2) := by
  have SL := ChartRegularPair.chart_regular_pair_choice M xfer roots conj keep positive d lxfer hpc hper R K he hc hC hs
  refine (ChartRegularPair.SignedLaw.mulVec SL _ _).trans ?_
  congr 1
  exact ChartRegularPair.product_mulVec_pure K (BA) _ h1 h2 h3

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

include hPi hPj hri hrj hbal in
/-- `J′^* W^* (V_i ⊗ V_j) = Σ^*`, on vectors. -/
theorem signedImageJOp_conjTranspose_mulVec (v : Fin (F.pairAlg hpi hppi hpsi hpj hppj hpsj).N → ℂ) :
    (JOp)ᴴ *ᵥ (jW *ᵥ (VV *ᵥ v)) = (ΣN)ᴴ *ᵥ v := by
  have hfix := F.summandPairIso_fix hpi hppi hpsi hpj hppj hpsj (Uh₀) hPi hPj hri hrj hbal
  rw [Matrix.mul_assoc] at hfix
  rw [mulVec_mulVec, mulVec_mulVec]
  congr 1
  rw [SignedFrobData.signedImageJOp, SignedFrobData.signedImageJ, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]
  erw [hfix, F.summandPairIso_iso, Matrix.mul_one]

include he hc hC hs hFμ hPi hPj hri hrj hbal in
/-- **The compressed reading of the product of `𝖠₀` on tensors of homogeneous vectors**: on the images
`W^* (V_i ⊗ V_j)(x₁ ⊗ x₂)` and `W^* (V_i ⊗ V_j)(x₁′ ⊗ x₂′)`, compressed by `J′`, it is
`(s^{1/2} c)^{-2} (-1)^{(|x₁| + |x₂|)|x₁′|}` times the Koszul exchange of `(x₁′ x₁) ⊗ (x₂ x₂′)`. -/
theorem pairMul_core {b1 b2 b1' b2' : Bool} {x1 x1' : Fin (Bi).N → ℂ} {x2 x2' : Fin (Bj).N → ℂ}
    (hx1 : IsHom (Bi) b1 x1) (hx2 : IsHom (Bj) b2 x2) (hx1' : IsHom (Bi) b1' x1') (hx2' : IsHom (Bj) b2' x2') :
    (JOp)ᴴ *ᵥ (PZ *ᵥ fun s => (jW *ᵥ (VV *ᵥ ofP _ _ (SymPlGH.Algebra.SuperStar.vecTensor x1 x2))) (K.split [Z₀] [Z₀] s).1 *
        (jW *ᵥ (VV *ᵥ ofP _ _ (SymPlGH.Algebra.SuperStar.vecTensor x1' x2'))) (K.split [Z₀] [Z₀] s).2) =
      (((zeroAlgScale M d)⁻¹ * F.c⁻¹) ^ 2 * (-1 : ℂ) ^ ((boolZ b1 + boolZ b2) * boolZ b1').val) •
        ((ΣN)ᴴ *ᵥ ofP _ _ (SymPlGH.Algebra.SuperStar.vecTensor ((Bi).mul x1' x1) ((Bj).mul x2 x2'))) := by
  rw [F.summandPairIso_ofP hpi hppi hpsi hpj hppj hpsj x1 x2, F.summandPairIso_ofP hpi hppi hpsi hpj hppj hpsj x1' x2']
  have h := pairMul_legs M xfer roots conj keep positive d lxfer hpc hper R K he hc hC hs
    (fun t => ((Vi) *ᵥ x1) (F.fibreAlgebraE t)) (fun t => ((Vj) *ᵥ x2) (F.fibreAlgebraE t))
    (fun t => ((Vi) *ᵥ x1') (F.fibreAlgebraE t)) (fun t => ((Vj) *ᵥ x2') (F.fibreAlgebraE t))
    (F.summandIso_fibre_par hpi hppi hpsi hx1) (F.summandIso_fibre_par hpj hppj hpsj hx2)
    (F.summandIso_fibre_par hpi hppi hpsi hx1')
  beta_reduce at h
  refine Eq.trans (congrArg (fun v => (JOp)ᴴ *ᵥ v) h) ?_
  have himg : ChartRegularPair.image K (zeroMulWord M xfer roots conj keep positive d hpc) = K.ω _ _ F.μ := by
    rw [hFμ]; rfl
  rw [smul_mulVec, smul_mulVec, himg]
  erw [F.omega_mu_mulVec, F.omega_mu_mulVec]
  rw [ ← summandIso_mul hpi hppi hpsi,
    ← summandIso_mul hpj hppj hpsj]
  have hv : ((-1 : ℂ) ^ ((boolZ b1 + boolZ b2) * boolZ b1').val • fun z : K.S [BA, BA] =>
      ((zeroAlgScale M d)⁻¹ • fun s => F.c⁻¹ * ((Vi) *ᵥ (Bi).mul x1' x1) (F.fibreAlgebraE s)) (s₂ z).1 *
        ((zeroAlgScale M d)⁻¹ • fun s => F.c⁻¹ * ((Vj) *ᵥ (Bj).mul x2 x2') (F.fibreAlgebraE s)) (s₂ z).2) =
      (((zeroAlgScale M d)⁻¹ * F.c⁻¹) ^ 2 * (-1 : ℂ) ^ ((boolZ b1 + boolZ b2) * boolZ b1').val) •
        (VV *ᵥ ofP _ _ (SymPlGH.Algebra.SuperStar.vecTensor ((Bi).mul x1' x1) ((Bj).mul x2 x2'))) := by
    rw [F.summandPairIso_ofP hpi hppi hpsi hpj hppj hpsj]
    generalize (-1 : ℂ) ^ ((boolZ b1 + boolZ b2) * boolZ b1').val = σ
    funext z
    simp only [_root_.Pi.smul_apply, smul_eq_mul]
    ring
  refine Eq.trans (congrArg (fun v => (JOp)ᴴ *ᵥ (jW *ᵥ v)) hv) ?_
  rw [mulVec_smul, mulVec_smul,
    signedImageJOp_conjTranspose_mulVec M xfer roots conj keep positive d lxfer hpc hper R K F hpi hppi hpsi hpj hppj hpsj
      hPi hPj hri hrj hbal]

set_option quotPrecheck false in
set_option hygiene false in
local notation "AOp" => F.pairAlgOp hpi hppi hpsi hpj hppj hpsj

include he hc hC hs hFμ hPi hPj hri hrj hbal in
/-- **The product of `B_j ⊗ B_i^{sop}` is `(s^{1/2} c)^2` times the compressed reading of the product of `𝖠₀`**:
`y y′ = (s^{1/2} c)^2 J′^* ω(μ)(J′ y ⊗ J′ y′)`, `J′ = W^* (V_i ⊗ V_j) Σ`. -/
theorem pairAlgOp_mul_eq (y y' : Fin (AOp).N → ℂ) :
    (AOp).mul y y' = (zeroAlgScale M d * F.c) ^ 2 • ((JOp)ᴴ *ᵥ (PZ *ᵥ fun s =>
      ((JOp) *ᵥ y) (K.split [Z₀] [Z₀] s).1 * ((JOp) *ᵥ y') (K.split [Z₀] [Z₀] s).2)) := by
  let f : (Fin (AOp).N → ℂ) →ₗ[ℂ] (Fin (AOp).N → ℂ) →ₗ[ℂ] (Fin (AOp).N → ℂ) :=
    LinearMap.mk₂ ℂ (fun y y' => (AOp).mul y y') (fun x y z => (AOp).add_mul x y z)
      (fun c x y => (AOp).smul_mul c x y) (fun x y z => (AOp).mul_add x y z) (fun c x y => (AOp).mul_smul c x y)
  let g : (Fin (AOp).N → ℂ) →ₗ[ℂ] (Fin (AOp).N → ℂ) →ₗ[ℂ] (Fin (AOp).N → ℂ) :=
    (zeroAlgScale M d * F.c) ^ 2 • ((splitTensorL (K.split [Z₀] [Z₀])).compl₁₂ (Matrix.mulVecLin (JOp))
      (Matrix.mulVecLin (JOp))).compr₂ (Matrix.mulVecLin ((JOp)ᴴ * PZ))
  have hg : ∀ y y', g y y' = (zeroAlgScale M d * F.c) ^ 2 • ((JOp)ᴴ *ᵥ (PZ *ᵥ fun s =>
      ((JOp) *ᵥ y) (K.split [Z₀] [Z₀] s).1 * ((JOp) *ᵥ y') (K.split [Z₀] [Z₀] s).2)) := fun y y' => by
    simp only [g, LinearMap.smul_apply, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, Matrix.mulVecLin_apply,
      splitTensorL, LinearMap.mk₂_apply, ← mulVec_mulVec]
    rfl
  have hJ : ∀ {a b : Bool} (x : Fin (Bj).N → ℂ) (y : Fin (Bi).N → ℂ), IsHom (Bj) a x → IsHom (Bi) b y →
      (JOp) *ᵥ ofP _ _ (SymPlGH.Algebra.SuperStar.vecTensor x y) =
        jW *ᵥ (VV *ᵥ ofP _ _ (SymPlGH.Algebra.SuperStar.vecTensor ((if a && b then -1 else 1 : ℂ) • y) x)) := by
    intro a b x y hx hy
    rw [SignedFrobData.signedImageJOp, SignedFrobData.signedImageJ, ← mulVec_mulVec, ← mulVec_mulVec,
      koszulSwapN_pure hy hx, vecTensor_smul_left, ofP_smul]
    rfl
  have hzs := zeroAlgScale_ne M d
  have hcF := F.c_ne
  rw [← hg]
  refine bilin_eq_of_pure f g (fun a b a' b' x y x' y' hx hy hx' hy' => ?_) y y'
  rw [hg]
  change (AOp).mul _ _ = _
  rw [hJ x y hx hy, hJ x' y' hx' hy',
    pairMul_core M xfer roots conj keep positive d lxfer hpc hper R K he hc hC hs F hFμ hpi hppi hpsi hpj hppj hpsj
      hPi hPj hri hrj hbal (isHom_smul hy _) hx (isHom_smul hy' _) hx',
    FinSuperStarAlgebra.smul_mul, FinSuperStarAlgebra.mul_smul, vecTensor_smul_left, vecTensor_smul_left, ofP_smul,
    ofP_smul, mulVec_smul, mulVec_smul, koszulSwapN_conjTranspose_pure (isHom_mul hy' hy) (isHom_mul hx hx')]
  change gTensorM (Bj) (Bi) *ᵥ SymPlGH.Algebra.SuperStar.vecTensor _ _ = _
  rw [gTensorM_mulVec, toP_ofP, toP_ofP, ← one_smul ℂ (SymPlGH.Algebra.SuperStar.vecTensor x y), ← one_smul ℂ (SymPlGH.Algebra.SuperStar.vecTensor x' y'),
    tmul_pure x hy hx' hy' 1 1, ofP_smul]
  simp only [smul_smul]
  congr 1
  have hk : (zeroAlgScale M d * F.c) ^ 2 * ((zeroAlgScale M d)⁻¹ * F.c⁻¹) ^ 2 = 1 := by
    field_simp
  have hk' : ∀ t : ℂ, (zeroAlgScale M d * F.c) ^ 2 * (((zeroAlgScale M d)⁻¹ * F.c⁻¹) ^ 2 * t) = t := fun t => by
    rw [← mul_assoc, hk, one_mul]
  rw [mul_assoc (((zeroAlgScale M d)⁻¹ * F.c⁻¹) ^ 2), hk', one_mul, one_mul]
  have v0 : (0 : ZMod 2).val = 0 := rfl
  have v1 : (1 : ZMod 2).val = 1 := rfl
  have v2 : (1 + 1 : ZMod 2) = 0 := by decide
  cases a <;> cases b <;> cases a' <;> cases b' <;> simp [gSign, pSign, boolZ, v0, v1, v2]

include he hc hC hs hFμ hPi hPj hri hrj hbal in
/-- **The product of the standardised `B_j ⊗ B_i^{sop}`** is `σ⁻¹ (s^{1/2} c)^2` times the compressed reading of the
product of `𝖠₀`, `σ` the standard scale. -/
theorem pairAlgOp_std_mul_eq (y y' : Fin (AOp).N → ℂ) :
    (AOp).standardize.mul y y' = (((AOp).standardScale : ℂ)⁻¹ * (zeroAlgScale M d * F.c) ^ 2) •
      ((JOp)ᴴ *ᵥ (PZ *ᵥ fun s =>
        ((JOp) *ᵥ y) (K.split [Z₀] [Z₀] s).1 * ((JOp) *ᵥ y') (K.split [Z₀] [Z₀] s).2)) := by
  rw [FinSuperStarAlgebra.standardize_mul,
    pairAlgOp_mul_eq M xfer roots conj keep positive d lxfer hpc hper R K he hc hC hs F hFμ hpi hppi hpsi hpj hppj hpsj
      hPi hPj hri hrj hbal, smul_smul]

include he hc hC hs hFμ hPi hPj hri hrj hbal in
/-- **Lemma 15.72(ii), the reading of the product** (conjunct of `CutPieceSignedReading`) at
`Sg = (B_j ⊗ B_i^{sop})` standardised and `J′ = W^* (V_i ⊗ V_j) Σ`. -/
theorem pairAlgOp_std_mulReading :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ y y' : Fin (AOp).standardize.N → ℂ, (AOp).standardize.mul y y' = c • ((JOp)ᴴ *ᵥ
      (K.ω [Z₀, Z₀] [Z₀] (wordLeft M xfer roots conj keep positive d lxfer hpc R [Z₀] e *
        ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ zeroPairMulWord M xfer roots conj keep positive d hpc)) *ᵥ
      fun s => ((JOp) *ᵥ y) (K.split [Z₀] [Z₀] s).1 * ((JOp) *ᵥ y') (K.split [Z₀] [Z₀] s).2)) :=
  ⟨_, mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr FinSuperStarAlgebra.standardScale_ne_zero))
      (pow_ne_zero 2 (mul_ne_zero (zeroAlgScale_ne M d) F.c_ne)),
    pairAlgOp_std_mul_eq M xfer roots conj keep positive d lxfer hpc hper R K he hc hC hs F hFμ hpi hppi hpsi hpj hppj
      hpsj hPi hPj hri hrj hbal⟩

end SymPlGH.Paper.Section15Steps
