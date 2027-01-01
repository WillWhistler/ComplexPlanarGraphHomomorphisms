module

public import SymPlGH.Paper.Section15PiecesChartCountsAtCells
public import SymPlGH.Paper.Section15PiecesChartSignedAssembly
public import SymPlGH.Paper.Section15PiecesChartSignedProduct
public import SymPlGH.Paper.Section15PiecesChartDomainLeft
public import SymPlGH.Paper.Section15PiecesChartSignedFibreJ

/-!
# The signed reading of the domain at a pair of numbered summands (Lemma 15.72, Step 8)

At the family of Lemma 15.67(a) with one numbering adjoined, at a cut `e` with signed coordinates `K`, for numbered
summands `i`, `j` with the core inputs `CutSignedPairCore` at `K`: the domain `𝖠` at `(i, j)` is read on the graded
product `Sg = B_j ⊗ B_i^{sop}` of the two summand fibres through `J′ = J Σ`. The cut chart Gram `(L_e ⊗ 1) Gr`, a map of
the calculus, read in `K` and compressed by `J′`, commutes with the left and the right multiplications of `Sg`, given
that it commutes with the cut projection of the domain and with the product of `𝖠₀` on either leg.

* `kron_split_mulVec`: a Kronecker product read through a splitting, on the tensor of two vectors;
* `gTensor_comm_of_reading`: **an operator `G` of the signed image commuting with the range projection of `J′` and
  passing the reading of the product on either leg is, compressed by `J′`, a map commuting with `gLeft` and `gRight`**;
* `zeroPairMulCut_mem`: the product of `𝖠₀`, cut by `e`, is a map of the calculus;
* `cutGram_signed_proj`, `cutGram_signed_left`, `cutGram_signed_right`: the readings in `K` of the commutation of the
  cut Gram with the cut projection of the domain and with the product of `𝖠₀` on either leg;
* `CutSignedPairCore`: the inputs of `CutSignedPairInputs` through the reading of the product;
* `chartPairSigned_of_pairCore`: **the signed reading of the domain at `(i, j)` (`ChartPairSigned`) from
  `CutSignedPairCore`**.

Paper: Lemma 15.72 (Step 8, (15.chartgram): the chart Gram commutes with the two actions of the product of the
summands; in the coordinates it is a bimodule map of a graded-simple algebra, hence a scalar); Lemma 15.72(ii).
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

/-! ### Maps of the graded product commuting with the two multiplications -/

section Generic

variable {B B' : FinSuperStarAlgebra}

/-- A Kronecker product read through a splitting, applied to the tensor of two vectors. -/
theorem kron_split_mulVec {S S₂ : Type} [Fintype S] [DecidableEq S] [Fintype S₂] [DecidableEq S₂]
    (sp : S₂ ≃ S × S) (X Y : Matrix S S ℂ) (v w : S → ℂ) :
    (X ⊗ₖ Y).submatrix sp sp *ᵥ (fun s => v (sp s).1 * w (sp s).2) =
      fun s => (X *ᵥ v) (sp s).1 * (Y *ᵥ w) (sp s).2 := by
  rw [submatrix_mulVec_equiv]
  have e : ((fun s => v (sp s).1 * w (sp s).2) ∘ sp.symm) = SymPlGH.Algebra.SuperStar.vecTensor v w := by
    funext p
    simp [SymPlGH.Algebra.SuperStar.vecTensor]
  rw [e, kron_mulVec_vecTensor]
  rfl

/-- **An operator of the signed image passing the reading of the product commutes with the two multiplications of
the graded product** (Lemma 15.72, Step 8): for an isometry `J` from the coordinates of `Sg = B ⊗ B′^{sop}` into a
space `S`, with the product of `Sg` read as `c J^* μ (J ⊗ J)` through a splitting of `S₂` as `S × S`, an operator `G`
of `S` commuting with the range projection `J J^*` and with `G μ = μ (1 ⊗ G) = μ (G ⊗ 1)`, compressed by `J` in the
product coordinates of `B ⊗ B′`, commutes with the left and the right multiplications `gLeft`, `gRight`. -/
theorem gTensor_comm_of_reading {S S₂ : Type} [Fintype S] [DecidableEq S] [Fintype S₂] [DecidableEq S₂]
    (sp : S₂ ≃ S × S) (J : Matrix S (Fin (gTensorAlg B B').N) ℂ) (Mu : Matrix S S₂ ℂ) (G : Matrix S S ℂ)
    (hiso : Jᴴ * J = 1) (hQ : J * Jᴴ * G = G * (J * Jᴴ))
    (hmul : ∃ c : ℂ, ∀ y y' : Fin (gTensorAlg B B').N → ℂ, (gTensorAlg B B').mul y y' =
      c • (Jᴴ *ᵥ (Mu *ᵥ fun s => (J *ᵥ y) (sp s).1 * (J *ᵥ y') (sp s).2)))
    (hl : G * Mu = Mu * ((1 : Matrix S S ℂ) ⊗ₖ G).submatrix sp sp)
    (hr : G * Mu = Mu * (G ⊗ₖ (1 : Matrix S S ℂ)).submatrix sp sp) :
    (∀ x y, ((J.submatrix id (gTensorE B B'))ᴴ * G * J.submatrix id (gTensorE B B')) * gLeft B B' x y =
      gLeft B B' x y * ((J.submatrix id (gTensorE B B'))ᴴ * G * J.submatrix id (gTensorE B B'))) ∧
    (∀ x y, ((J.submatrix id (gTensorE B B'))ᴴ * G * J.submatrix id (gTensorE B B')) * gRight B B' x y =
      gRight B B' x y * ((J.submatrix id (gTensorE B B'))ᴴ * G * J.submatrix id (gTensorE B B'))) := by
  obtain ⟨c, hc⟩ := hmul
  set T := Jᴴ * G * J with hTdef
  -- the compression passes the range projection
  have hJP : Jᴴ * (J * Jᴴ) = Jᴴ := by rw [← Matrix.mul_assoc, hiso, Matrix.one_mul]
  have hPJ : J * Jᴴ * J = J := by rw [Matrix.mul_assoc, hiso, Matrix.mul_one]
  have hJG : Jᴴ * G * (J * Jᴴ) = Jᴴ * G := by
    rw [Matrix.mul_assoc, ← hQ, ← Matrix.mul_assoc, hJP]
  have hGJ : J * Jᴴ * (G * J) = G * J := by
    rw [← Matrix.mul_assoc, hQ, Matrix.mul_assoc, hPJ]
  have hTJ : ∀ X : S → ℂ, T *ᵥ (Jᴴ *ᵥ X) = Jᴴ *ᵥ (G *ᵥ X) := by
    intro X
    rw [hTdef, mulVec_mulVec, Matrix.mul_assoc (Jᴴ * G), hJG, ← mulVec_mulVec]
  have hJT : ∀ w, J *ᵥ (T *ᵥ w) = G *ᵥ (J *ᵥ w) := by
    intro w
    rw [hTdef, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (J * Jᴴ), hGJ,
      ← mulVec_mulVec]
  have hGl : ∀ v w : S → ℂ, G *ᵥ (Mu *ᵥ fun s => v (sp s).1 * w (sp s).2) =
      Mu *ᵥ fun s => v (sp s).1 * (G *ᵥ w) (sp s).2 := by
    intro v w
    rw [mulVec_mulVec, hl, ← mulVec_mulVec, kron_split_mulVec, one_mulVec]
  have hGr : ∀ v w : S → ℂ, G *ᵥ (Mu *ᵥ fun s => v (sp s).1 * w (sp s).2) =
      Mu *ᵥ fun s => (G *ᵥ v) (sp s).1 * w (sp s).2 := by
    intro v w
    rw [mulVec_mulVec, hr, ← mulVec_mulVec, kron_split_mulVec, one_mulVec]
  -- `T` commutes with the left and the right multiplications of `Sg`
  have hTL : ∀ a w, T *ᵥ (gTensorAlg B B').mul a w = (gTensorAlg B B').mul a (T *ᵥ w) := by
    intro a w
    rw [hc, hc, mulVec_smul, hTJ, hGl, hJT]
  have hTR : ∀ a w, T *ᵥ (gTensorAlg B B').mul w a = (gTensorAlg B B').mul (T *ᵥ w) a := by
    intro a w
    rw [hc, hc, mulVec_smul, hTJ, hGr, hJT]
  -- the product coordinates
  set e := gTensorE B B'
  have hsub : (J.submatrix id e)ᴴ * G * J.submatrix id e = T.submatrix e e := by
    rw [conjTranspose_submatrix, hTdef, Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
      Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, Matrix.submatrix_id_id]
  have hTp : ∀ v, T.submatrix e e *ᵥ v = toP B B' (T *ᵥ ofP B B' v) := by
    intro v
    rw [submatrix_mulVec_equiv]
    rfl
  have hmulP : ∀ z w, gMulL B B' z *ᵥ w = toP B B' ((gTensorAlg B B').mul (ofP B B' z) (ofP B B' w)) := by
    intro z w
    have h : toP B B' ((gTensorAlg B B').mul (ofP B B' z) (ofP B B' w)) =
        gMulL B B' (toP B B' (ofP B B' z)) *ᵥ toP B B' (ofP B B' w) :=
      gTensorAlg_mul (B := B) (B' := B') (ofP B B' z) (ofP B B' w)
    rw [toP_ofP, toP_ofP] at h
    exact h.symm
  have hPL : ∀ z w, T.submatrix e e *ᵥ (gMulL B B' z *ᵥ w) = gMulL B B' z *ᵥ (T.submatrix e e *ᵥ w) := by
    intro z w
    rw [hmulP, hTp, ofP_toP, hTL, hTp, hmulP, ofP_toP]
  have hPR : ∀ z w, T.submatrix e e *ᵥ (gMulL B B' z *ᵥ w) = gMulL B B' (T.submatrix e e *ᵥ z) *ᵥ w := by
    intro z w
    rw [hmulP, hTp, ofP_toP, hTR, hTp, hmulP, ofP_toP]
  rw [hsub]
  refine ⟨fun x y => Matrix.ext_iff_mulVec.mpr fun w => ?_, fun x y => Matrix.ext_iff_mulVec.mpr fun w => ?_⟩
  · rw [← mulVec_mulVec, ← mulVec_mulVec, ← gMulL_vecTensor, hPL]
  · rw [← mulVec_mulVec, ← mulVec_mulVec, gRight_mulVec_eq_gMulL, gRight_mulVec_eq_gMulL, hPR]

end Generic

/-! ### The cut chart Gram in the signed coordinates -/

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
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k) {e : Fin k → ℂ}

set_option quotPrecheck false in
set_option hygiene false in
local notation "Kc" => cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e

set_option quotPrecheck false in
set_option hygiene false in
local notation "wL" => chartSingleLift M xfer roots conj keep positive d hpc k (Z₀)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Pcut" => chartDomainProj M xfer roots conj keep positive d lxfer hpc R e i j

set_option quotPrecheck false in
set_option hygiene false in
local notation "Qcut" => (Pcut).submatrix wL wL

set_option quotPrecheck false in
set_option hygiene false in
local notation "Gr" => pieceChartGram₀ M xfer roots conj keep positive d lxfer hpc R x

set_option quotPrecheck false in
set_option hygiene false in
local notation "L₀" => liftLeft M xfer roots conj keep positive d lxfer hpc R Z₀

set_option quotPrecheck false in
set_option hygiene false in
local notation "Gcut" => (L₀ e * Gr).submatrix wL wL

set_option quotPrecheck false in
set_option hygiene false in
local notation "Lw" => wordLeft M xfer roots conj keep positive d lxfer hpc R [Z₀] e

set_option quotPrecheck false in
set_option hygiene false in
local notation "μe" => wordLeft M xfer roots conj keep positive d lxfer hpc R [Z₀] e *
  ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ zeroPairMulWord M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "WP" => liftWordProd M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "LL2" => liftL M xfer roots conj keep positive d hpc k [Z₀, Z₀]

set_option quotPrecheck false in
set_option hygiene false in
local notation "WPl" => @id (Matrix LL2 LL2 ℂ) (WP (Lw) Gcut)

set_option quotPrecheck false in
set_option hygiene false in
local notation "WPr" => @id (Matrix LL2 LL2 ℂ) (WP Gcut (Lw))

set_option quotPrecheck false in
set_option hygiene false in
local notation "spl" => @id (K.S [Z₀, Z₀] ≃ K.S [Z₀] × K.S [Z₀]) (K.split [Z₀] [Z₀])

set_option quotPrecheck false in
set_option hygiene false in
local notation "BA" => gradeZeroAlgBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "LF" => liftFrame M xfer roots conj keep positive d lxfer hpc R

/-- **The core inputs of the signed reading of the domain at two numbered summands** (Lemma 15.72, Step 8), in
signed coordinates `K` at `e`: the fibre algebra `F` of `𝔄` (`SignedFrobData` on `[𝔄]`), two even central
self-adjoint idempotents `p_i`, `p_j` of `F` read from maps `P_i`, `P_j` of the calculus, a map `Û` of the calculus
from `[𝖠₀]` to `[𝔄, 𝔄]` whose balance fixes `P_i ⊗ P_j` and with `Û^* (P_i ⊗ P_j) Û` read as the projection of the
domain of the chart, all summands of `F` of the dimension `r` and `τ p_i = τ p_j = r`, an even unitary `Σ` from the
coordinates of `Sg = B_j ⊗ B_i^{sop}` to those of `B_i ⊗ B_j^{sop}`, and, on `Sg` through `J Σ` with
`J = W^* (V_i ⊗ V_j)`, the reading of the product of `𝖠₀`. -/
structure CutSignedPairCore (K : CutSignedCoords (Kc)) (i j : Cs.X centreSortJ) (r : ℕ) where
  F : SignedFrobData K [BA] []
  pi : Fin F.fibreAlgebra.N → ℂ
  pj : Fin F.fibreAlgebra.N → ℂ
  hpi : F.fibreAlgebra.EvenCentral pi
  hppi : F.fibreAlgebra.mul pi pi = pi
  hpsi : F.fibreAlgebra.sstar pi = pi
  hpj : F.fibreAlgebra.EvenCentral pj
  hppj : F.fibreAlgebra.mul pj pj = pj
  hpsj : F.fibreAlgebra.sstar pj = pj
  Pi : Matrix ((LF).L [BA]) ((LF).L [BA]) ℂ
  Pj : Matrix ((LF).L [BA]) ((LF).L [BA]) ℂ
  hPi : Pi ∈ (Kc).maps [BA] [BA]
  hPj : Pj ∈ (Kc).maps [BA] [BA]
  hri : (K.ω [BA] [BA] Pi).submatrix F.fibreAlgebraE.symm F.fibreAlgebraE.symm = F.fibreAlgebra.leftMat pi
  hrj : (K.ω [BA] [BA] Pj).submatrix F.fibreAlgebraE.symm F.fibreAlgebraE.symm = F.fibreAlgebra.leftMat pj
  Uh : Matrix ((LF).L [BA, BA]) ((LF).L [Z₀]) ℂ
  hU : Uh ∈ (Kc).maps [Z₀] [BA, BA]
  hUH : Uhᴴ ∈ (Kc).maps [BA, BA] [Z₀]
  hbal : K.ω [Z₀] [BA, BA] Uh * (K.ω [Z₀] [BA, BA] Uh)ᴴ * K.ω [BA, BA] [BA, BA] ((LF).prodMap Pi Pj) =
    K.ω [BA, BA] [BA, BA] ((LF).prodMap Pi Pj)
  hrange : (K.ω [Z₀] [BA, BA] Uh)ᴴ * K.ω [BA, BA] [BA, BA] ((LF).prodMap Pi Pj) * K.ω [Z₀] [BA, BA] Uh =
    K.ω [Z₀] [Z₀] ((chartDomainProj M xfer roots conj keep positive d lxfer hpc R e i j).submatrix wL wL)
  hd : ∀ (Z : F.fibreAlgebra.EvenBlocks) l, Z.k l = r
  hτi : F.fibreAlgebra.τ pi = r
  hτj : F.fibreAlgebra.τ pj = r
  Sw : Matrix (Fin (F.pairAlg hpi hppi hpsi hpj hppj hpsj).N)
    (Fin (gTensorAlg (summandAlg F.fibreAlgebra pj hpj hppj hpsj) (summandAlg F.fibreAlgebra pi hpi hppi hpsi)).N) ℂ
  hSw : Swᴴ * Sw = 1
  hSwH : Sw * Swᴴ = 1
  hSwγ : (F.pairAlg hpi hppi hpsi hpj hppj hpsj).γ * Sw =
    Sw * (gTensorAlg (summandAlg F.fibreAlgebra pj hpj hppj hpsj) (summandAlg F.fibreAlgebra pi hpi hppi hpsi)).γ
  hmul : ∃ c : ℂ, c ≠ 0 ∧ ∀ y y' : Fin (gTensorAlg (summandAlg F.fibreAlgebra pj hpj hppj hpsj)
      (summandAlg F.fibreAlgebra pi hpi hppi hpsi)).N → ℂ,
    (gTensorAlg (summandAlg F.fibreAlgebra pj hpj hppj hpsj) (summandAlg F.fibreAlgebra pi hpi hppi hpsi)).mul y y' =
      c • ((F.signedImageJ hpi hppi hpsi hpj hppj hpsj Uh * Sw)ᴴ *ᵥ
      (K.ω [Z₀, Z₀] [Z₀]
        (wordLeft M xfer roots conj keep positive d lxfer hpc R [Z₀] e *
          ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ zeroPairMulWord M xfer roots conj keep positive d hpc)) *ᵥ
        fun s => ((F.signedImageJ hpi hppi hpsi hpj hppj hpsj Uh * Sw) *ᵥ y) (K.split [Z₀] [Z₀] s).1 *
          ((F.signedImageJ hpi hppi hpsi hpj hppj hpsj Uh * Sw) *ᵥ y') (K.split [Z₀] [Z₀] s).2))

/-- **The product of `𝖠₀`, cut by `e`, is a map of the calculus of the lifts at `e`**:
`(L_e ⊗ 1)(1_𝒩 ⊗ m̲) : [𝖠₀, 𝖠₀] → [𝖠₀]`. -/
theorem zeroPairMulCut_mem (e : Fin k → ℂ) :
    wordLeft M xfer roots conj keep positive d lxfer hpc R [Z₀] e *
        ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ zeroPairMulWord M xfer roots conj keep positive d hpc) ∈
      (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps [Z₀, Z₀] [Z₀] := by
  obtain ⟨b, hb0, hb⟩ := prodWord_isWordLiftMap M xfer roots conj keep positive d lxfer hpc hper
    (chartProductLift_exists M xfer roots conj keep positive d hpc).choose_spec.choose_spec.1 (cm := 1)
    one_ne_zero (by rw [one_smul]; exact chartProduct_F0 M xfer roots conj keep positive d hpc)
    (chartProductLift_exists M xfer roots conj keep positive d hpc).choose_spec.choose_spec.2 R
  have hmem : wordLeft M xfer roots conj keep positive d lxfer hpc R [Z₀] e *
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (b • zeroPairMulWord M xfer roots conj keep positive d hpc)) ∈
      (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps [Z₀, Z₀] [Z₀] :=
    Submodule.subset_span ⟨_, hb, rfl⟩
  have h := Submodule.smul_mem _ b⁻¹ hmem
  rwa [Matrix.kronecker_smul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hb0, one_smul] at h

variable (x : Cs.X pieceSort) (i j : Cs.X centreSortJ)

include hper in
/-- **The cut Gram commutes with the cut projection of the domain in the signed coordinates** (Lemma 15.72,
Step 8): if the whole Gram commutes with the self-adjoint projection `P` of the domain at `(i, j)`, the readings of
`(L_e ⊗ 1) Gr` and `P` in `K` commute. -/
theorem cutGram_signed_proj (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (hh : (Pcut)ᴴ = Pcut) (hcomm : Gr * Pcut = Pcut * Gr) (K : CutSignedCoords (Kc)) :
    K.ω [Z₀] [Z₀] Qcut * K.ω [Z₀] [Z₀] Gcut = K.ω [Z₀] [Z₀] Gcut * K.ω [Z₀] [Z₀] Qcut := by
  have hG := pieceChartGram₀_cut_mem M xfer roots conj keep positive d lxfer hpc hper R x (e := e)
  have hQ := chartDomainProj_mem_cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e i j
  have hL := chartDomainProj_left M xfer roots conj keep positive d lxfer hpc R hc i j
  have hLd : L₀ e = leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (Z₀).L (Z₀).L ℂ) := rfl
  have hLh : (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (Z₀).L (Z₀).L ℂ))ᴴ =
      leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (Z₀).L (Z₀).L ℂ) := by
    rw [Matrix.conjTranspose_kronecker, frobRegAlg_leftMulR_adj, hc.2.2, Matrix.conjTranspose_one]
  have hR : Pcut * (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (Z₀).L (Z₀).L ℂ)) = Pcut := by
    have h := congrArg Matrix.conjTranspose hL
    rwa [Matrix.conjTranspose_mul, hh, hLh] at h
  have hLG := (pieceChartGram₀_isLiftMap M xfer roots conj keep positive d lxfer hpc hper R x).2.1 e
  rw [hLd] at hLG
  have hm' : Pcut * (L₀ e * Gr) = L₀ e * Gr * Pcut := by
    rw [hLd, ← Matrix.mul_assoc, hR, Matrix.mul_assoc, ← hcomm, ← Matrix.mul_assoc, ← hLG, Matrix.mul_assoc, hL]
  have hm : Qcut * Gcut = Gcut * Qcut := by
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, hm']
  rw [← K.comp _ _ hG hQ, ← K.comp _ _ hQ hG, hm]

include hper in
/-- **The cut Gram passes the product of `𝖠₀` on the second leg, in the signed coordinates** (Lemma 15.72,
Step 8): if `(L_e ⊗ 1) Gr` after the cut product `μ` of `𝖠₀` is `μ` after `1 ⊗ (L_e ⊗ 1) Gr` (the product over
`𝒩` of the identity and the cut Gram), then `ω(G) ω(μ) = ω(μ) (1 ⊗ ω(G))` through the splitting of `[𝖠₀, 𝖠₀]`. -/
theorem cutGram_signed_left (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (halike : ∀ W : List (LiftObj M xfer roots conj keep positive d hpc),
      wordRight M xfer roots conj keep positive d lxfer hpc R W e =
        wordLeft M xfer roots conj keep positive d lxfer hpc R W e)
    (hGl : Gcut * (μe) = (μe) * WPl) (K : CutSignedCoords (Kc)) :
    K.ω [Z₀] [Z₀] Gcut * K.ω [Z₀, Z₀] [Z₀] (μe) =
      K.ω [Z₀, Z₀] [Z₀] (μe) * ((1 : Matrix (K.S [Z₀]) (K.S [Z₀]) ℂ) ⊗ₖ K.ω [Z₀] [Z₀] Gcut).submatrix
        spl spl := by
  have hG := pieceChartGram₀_cut_mem M xfer roots conj keep positive d lxfer hpc hper R x (e := e)
  have hμ := zeroPairMulCut_mem M xfer roots conj keep positive d lxfer hpc hper R e
  have hid := cutLiftCalc_idm_mem M xfer roots conj keep positive d lxfer hpc hper R e [Z₀]
  have hP : WPl ∈ (Kc).maps [Z₀, Z₀] [Z₀, Z₀] :=
    cutLiftCalc_prod_mem M xfer roots conj keep positive d lxfer hpc hper R hc.2.1 hc.1 halike hid hG
  have h1 : K.ω [Z₀, Z₀] [Z₀] (Gcut * (μe)) = K.ω [Z₀] [Z₀] Gcut * K.ω [Z₀, Z₀] [Z₀] (μe) :=
    K.comp _ _ hμ hG
  have h2 : K.ω [Z₀, Z₀] [Z₀] ((μe) * WPl) =
      K.ω [Z₀, Z₀] [Z₀] (μe) * K.ω [Z₀, Z₀] [Z₀, Z₀] WPl :=
    K.comp _ _ hP hμ
  have h3 : K.ω [Z₀, Z₀] [Z₀, Z₀] WPl =
      (K.ω [Z₀] [Z₀] (Lw) ⊗ₖ K.ω [Z₀] [Z₀] Gcut).submatrix spl spl :=
    K.prod _ _ hid hG
  have h4 : K.ω [Z₀] [Z₀] (Lw) = 1 := K.id [Z₀]
  rw [← h1, hGl, h2, h3, h4]

include hper in
/-- **The cut Gram passes the product of `𝖠₀` on the first leg, in the signed coordinates** (Lemma 15.72,
Step 8): if `(L_e ⊗ 1) Gr` after the cut product `μ` of `𝖠₀` is `μ` after `(L_e ⊗ 1) Gr ⊗ 1`, then
`ω(G) ω(μ) = ω(μ) (ω(G) ⊗ 1)` through the splitting of `[𝖠₀, 𝖠₀]`. -/
theorem cutGram_signed_right (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (halike : ∀ W : List (LiftObj M xfer roots conj keep positive d hpc),
      wordRight M xfer roots conj keep positive d lxfer hpc R W e =
        wordLeft M xfer roots conj keep positive d lxfer hpc R W e)
    (hGr : Gcut * (μe) = (μe) * WPr) (K : CutSignedCoords (Kc)) :
    K.ω [Z₀] [Z₀] Gcut * K.ω [Z₀, Z₀] [Z₀] (μe) =
      K.ω [Z₀, Z₀] [Z₀] (μe) * (K.ω [Z₀] [Z₀] Gcut ⊗ₖ (1 : Matrix (K.S [Z₀]) (K.S [Z₀]) ℂ)).submatrix
        spl spl := by
  have hG := pieceChartGram₀_cut_mem M xfer roots conj keep positive d lxfer hpc hper R x (e := e)
  have hμ := zeroPairMulCut_mem M xfer roots conj keep positive d lxfer hpc hper R e
  have hid := cutLiftCalc_idm_mem M xfer roots conj keep positive d lxfer hpc hper R e [Z₀]
  have hP : WPr ∈ (Kc).maps [Z₀, Z₀] [Z₀, Z₀] :=
    cutLiftCalc_prod_mem M xfer roots conj keep positive d lxfer hpc hper R hc.2.1 hc.1 halike hG hid
  have h1 : K.ω [Z₀, Z₀] [Z₀] (Gcut * (μe)) = K.ω [Z₀] [Z₀] Gcut * K.ω [Z₀, Z₀] [Z₀] (μe) :=
    K.comp _ _ hμ hG
  have h2 : K.ω [Z₀, Z₀] [Z₀] ((μe) * WPr) =
      K.ω [Z₀, Z₀] [Z₀] (μe) * K.ω [Z₀, Z₀] [Z₀, Z₀] WPr :=
    K.comp _ _ hP hμ
  have h3 : K.ω [Z₀, Z₀] [Z₀, Z₀] WPr =
      (K.ω [Z₀] [Z₀] Gcut ⊗ₖ K.ω [Z₀] [Z₀] (Lw)).submatrix spl spl :=
    K.prod _ _ hG hid
  have h4 : K.ω [Z₀] [Z₀] (Lw) = 1 := K.id [Z₀]
  rw [← h1, hGr, h2, h3, h4]

include hper in
/-- **The signed reading of the domain at a pair of numbered summands, from the inputs of the pair** (Lemma 15.72,
Step 8 and (ii)): from the core inputs `CutSignedPairCore` at `K` with `r > 0`, at a central projection `e` of `𝒩` whose two
actions agree on the words of the lifts, with the whole Gram commuting with the self-adjoint projection of the
domain at `(i, j)` and the cut Gram `(L_e ⊗ 1) Gr` passing the cut product of `𝖠₀` on either leg, the domain at
`(i, j)` is read on `B_j ⊗ B_i^{sop}` through `J Σ`, an isometry carrying the parity, on which the reading of the cut
Gram commutes with both multiplications, of dimension `r²`. -/
theorem chartPairSigned_of_pairCore (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (halike : ∀ W : List (LiftObj M xfer roots conj keep positive d hpc),
      wordRight M xfer roots conj keep positive d lxfer hpc R W e =
        wordLeft M xfer roots conj keep positive d lxfer hpc R W e)
    (K : CutSignedCoords (Kc)) {r : ℕ} (hr : 0 < r)
    (I : CutSignedPairCore M xfer roots conj keep positive d lxfer hpc hper R K i j r)
    (hh : (Pcut)ᴴ = Pcut) (hcomm : Gr * Pcut = Pcut * Gr)
    (hGl : Gcut * (μe) = (μe) * WPl) (hGr : Gcut * (μe) = (μe) * WPr) :
    ChartPairSigned M xfer roots conj keep positive d lxfer hpc hper R x e K i j (r : ℂ) := by
  obtain ⟨hBi, hNi⟩ := summandAlg_gradedSimple I.F.fibreAlgebra_special hr I.hd I.hpi I.hppi I.hpsi I.hτi
  obtain ⟨hBj, hNj⟩ := summandAlg_gradedSimple I.F.fibreAlgebra_special hr I.hd I.hpj I.hppj I.hpsj I.hτj
  have hJ1 := I.F.signedImageJ_iso I.hpi I.hppi I.hpsi I.hpj I.hppj I.hpsj I.Uh I.hPi I.hPj I.hri I.hrj I.hU I.hUH I.hbal
  have hJ2 := I.F.signedImageJ_range I.hpi I.hppi I.hpsi I.hpj I.hppj I.hpsj I.Uh I.hPi I.hPj I.hri I.hrj
  have hJ3 := I.F.signedImageJ_parity I.hpi I.hppi I.hpsi I.hpj I.hppj I.hpsj I.Uh I.hU
  set Bj := summandAlg I.F.fibreAlgebra I.pj I.hpj I.hppj I.hpsj
  set Bi := summandAlg I.F.fibreAlgebra I.pi I.hpi I.hppi I.hpsi
  set J' := I.F.signedImageJ I.hpi I.hppi I.hpsi I.hpj I.hppj I.hpsj I.Uh * I.Sw with hJ'
  have hiso : J'ᴴ * J' = 1 := by
    rw [hJ', Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ I.Sw, hJ1, Matrix.one_mul, I.hSw]
  have hrange : J' * J'ᴴ = K.ω [Z₀] [Z₀] Qcut := by
    rw [hJ', Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc I.Sw, I.hSwH, Matrix.one_mul, hJ2]
    exact I.hrange
  have hpar : parityOpS (K.par [Z₀]) * J' = J' * (gTensorAlg Bj Bi).γ := by
    rw [hJ', ← Matrix.mul_assoc, hJ3, Matrix.mul_assoc, I.hSwγ, Matrix.mul_assoc]
  have hQ : J' * J'ᴴ * K.ω [Z₀] [Z₀] Gcut = K.ω [Z₀] [Z₀] Gcut * (J' * J'ᴴ) := by
    rw [hrange]
    exact cutGram_signed_proj M xfer roots conj keep positive d lxfer hpc hper R x i j hc hh hcomm K
  obtain ⟨c, -, hmul⟩ := I.hmul
  obtain ⟨hl', hr'⟩ := gTensor_comm_of_reading spl J' (K.ω [Z₀, Z₀] [Z₀] (μe))
    (K.ω [Z₀] [Z₀] Gcut) hiso hQ ⟨c, hmul⟩
    (cutGram_signed_left M xfer roots conj keep positive d lxfer hpc hper R x hc halike hGl K)
    (cutGram_signed_right M xfer roots conj keep positive d lxfer hpc hper R x hc halike hGr K)
  set E := gTensorE Bj Bi
  refine ⟨Bj, Bi, J'.submatrix id E, hBj, hBi, ?_, ?_, ?_, hl', hr', ?_⟩
  · rw [conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id, hrange]
  · rw [conjTranspose_submatrix, ← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, hiso,
      Matrix.submatrix_one_equiv]
  · have hγ : gParity Bj Bi = ((gTensorAlg Bj Bi).γ).submatrix E E := by
      change gParity Bj Bi = ((gParity Bj Bi).submatrix E.symm E.symm).submatrix E E
      rw [Matrix.submatrix_submatrix, Equiv.symm_comp_self, Matrix.submatrix_id_id]
    rw [hγ, Matrix.submatrix_mul_equiv, ← hpar]
    rfl
  · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hNi, hNj]
    push_cast
    ring

end SymPlGH.Paper.Section15Steps
