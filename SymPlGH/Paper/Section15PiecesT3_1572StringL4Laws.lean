module

public import SymPlGH.Paper.Section15PiecesT3_1572StringL4Frame

/-!
# Lemma 15.76 (T3): the laws of the presentation beside a string of legs

* `stringPresentLift_mul`: the lift is multiplicative up to the identity of the frame word,
  `(i A iᴴ)(i B iᴴ) = i (A W B) iᴴ` beside `T`;
* `stringPresentLift_iota`: the extension `(ι ⊗ 1) X (ι ⊗ 1)ᴴ` lifts to `J_T X J_Tᴴ`;
* `stringPresentJ_iso`: `J_T` is an isometry;
* `stringCompress_natural`: a passage natural for `J X Jᴴ` is carried by the isometry `J` to a passage natural for `X`.

Paper: Lemma 15.67 (the projection rule with the larger numbering); Lemma 15.72(iii).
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
open SymPlGH.Paper.Section15Steps.FrameChainRange (thetaPassOf adjoinedThetaPass)
open SymPlGH.Evaluation.Odd.Codes.FrameChain (newCellWord)
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-- **A passage natural for `J X Jᴴ` is carried by an isometry `J` to a passage natural for `X`**:
if `K (1 ⊗ J X Jᴴ) = (J X Jᴴ ⊗ 1) K` and `Jᴴ J = 1`, then `K′ = (Jᴴ ⊗ 1) K (1 ⊗ J)` has `K′ (1 ⊗ X) = (X ⊗ 1) K′`. -/
theorem stringCompress_natural {A Bt Y : Type} [Fintype A] [DecidableEq A] [Fintype Bt] [DecidableEq Bt] [Fintype Y]
    [DecidableEq Y] (J : Matrix A Bt ℂ) (hJ : Jᴴ * J = 1) (K : Matrix (A × Y) (Y × A) ℂ) (X : Matrix Bt Bt ℂ)
    (hK : K * ((1 : Matrix Y Y ℂ) ⊗ₖ (J * X * Jᴴ)) = ((J * X * Jᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) * K) :
    (Jᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * K * ((1 : Matrix Y Y ℂ) ⊗ₖ J) * ((1 : Matrix Y Y ℂ) ⊗ₖ X) =
      (X ⊗ₖ (1 : Matrix Y Y ℂ)) * ((Jᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * K * ((1 : Matrix Y Y ℂ) ⊗ₖ J)) := by
  have e1 : ((1 : Matrix Y Y ℂ) ⊗ₖ J) * ((1 : Matrix Y Y ℂ) ⊗ₖ X) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ (J * X * Jᴴ)) * ((1 : Matrix Y Y ℂ) ⊗ₖ J) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    congr 1
    rw [Matrix.mul_assoc (J * X), hJ, Matrix.mul_one]
  have e2 : (Jᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * ((J * X * Jᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) =
      (X ⊗ₖ (1 : Matrix Y Y ℂ)) * (Jᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    congr 1
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hJ, Matrix.one_mul]
  rw [Matrix.mul_assoc _ ((1 : Matrix Y Y ℂ) ⊗ₖ J), e1, ← Matrix.mul_assoc, Matrix.mul_assoc _ K, hK,
    ← Matrix.mul_assoc, e2]
  simp only [Matrix.mul_assoc]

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
  {k : ℕ} {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords}
  (R : Cs.FrameResolution k) (O : OuterOpening (shoreFamily M))

set_option quotPrecheck false in
set_option hygiene false in
local notation "Wc" => partCFamily M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "sA" => adjoinedSortOf M xfer roots conj keep positive d lxfer Wc Cs O

set_option quotPrecheck false in
set_option hygiene false in
local notation "TA" => adjoinedLegs M xfer roots conj keep positive d lxfer Wc Cs


set_option quotPrecheck false in
set_option hygiene false in
local notation "PF" => bundlePresent M xfer roots conj keep positive d lxfer Wc Cs O

set_option quotPrecheck false in
set_option hygiene false in
local notation "WI" => frameWordId (shoreFamily M) (bundleFamily lxfer Wc) (bundleMixed lxfer Wc) Cs

/-- **The lift beside `T` is multiplicative up to the identity of the frame word**: `(i A iᴴ)(i B iᴴ) = i (A W B) iᴴ`,
`W = iᴴ i`. -/
theorem stringPresentLift_mul (T : List Bool) (A B : Matrix (Cs.frameCode.H × strType q T) (Cs.frameCode.H × strType q T) ℂ) :
    stringPresentLift M xfer roots conj keep positive d lxfer hpc O T A *
        stringPresentLift M xfer roots conj keep positive d lxfer hpc O T B =
      stringPresentLift M xfer roots conj keep positive d lxfer hpc O T
        (A * ((WI) ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)) * B) := by
  unfold stringPresentLift SymPlGH.Evaluation.Odd.Codes.FrameChain.adjoinedLift
  rw [Matrix.submatrix_mul_equiv]
  congr 1
  have h : ((PF) ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ))ᴴ * ((PF) ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)) =
      (WI) ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ) := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      SymPlGH.Evaluation.Odd.Codes.FrameChain.adjoinedPresent_iso _ _ _ _ _ _ _ _ _
        (bundleEmb_iso M xfer roots conj keep positive d lxfer Wc)]
  calc _ = ((PF) ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)) * A *
        (((PF) ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ))ᴴ * ((PF) ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ))) * B *
        ((PF) ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ))ᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [h]; simp only [Matrix.mul_assoc]

/-- **`J_T` is an isometry.** -/
theorem stringPresentJ_iso (T : List Bool) :
    (stringPresentJ M xfer roots conj keep positive d lxfer hpc R O T)ᴴ * stringPresentJ M xfer roots conj keep positive d lxfer hpc R O T = 1 := by
  unfold stringPresentJ
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, adjoinedJ_iso, Matrix.one_mul, Matrix.one_kronecker_one]

/-- **The extension `(ι ⊗ 1) X (ι ⊗ 1)ᴴ` lifts to `J_T X J_Tᴴ`.** -/
theorem stringPresentLift_iota (T : List Bool) (X : Matrix (Fin k × strType q T) (Fin k × strType q T) ℂ) :
    stringPresentLift M xfer roots conj keep positive d lxfer hpc O T
        ((R.ι ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)) * X * (R.ι ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ))ᴴ) =
      stringPresentJ M xfer roots conj keep positive d lxfer hpc R O T * X *
        (stringPresentJ M xfer roots conj keep positive d lxfer hpc R O T)ᴴ := by
  have hJ : ((PF) ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)) * (R.ι ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)) =
      (((adjoinedJ M xfer roots conj keep positive d lxfer Wc R O) ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)).submatrix
        (Prod.map (Prod.map id (adjoinedLegsEquiv M xfer roots conj keep positive d lxfer Wc Cs)) id) id) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
    ext ⟨⟨a, w⟩, t⟩ ⟨i, t'⟩
    simp [adjoinedJ, presentJ, Matrix.kroneckerMap_apply, SymPlGH.Evaluation.Odd.Codes.FrameChain.Jw]
  unfold stringPresentLift SymPlGH.Evaluation.Odd.Codes.FrameChain.adjoinedLift
  have e : ((PF) ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)) *
        ((R.ι ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)) * X * (R.ι ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ))ᴴ) *
        ((PF) ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ))ᴴ =
      (((PF) ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)) * (R.ι ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ))) * X *
        (((PF) ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)) * (R.ι ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)))ᴴ := by
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [e, hJ]
  unfold stringPresentJ
  set K := (adjoinedJ M xfer roots conj keep positive d lxfer Wc R O) ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)
  have hsub : ∀ {I : Type} (f : I → _) , (K.submatrix f id) * X * (K.submatrix f id)ᴴ = (K * X * Kᴴ).submatrix f f := by
    intro I f
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul _ _ f id f Function.bijective_id,
      Matrix.submatrix_mul _ _ f id id Function.bijective_id, Matrix.submatrix_id_id]
  rw [hsub, hsub, Matrix.submatrix_submatrix]
  congr 1 <;> (funext ⟨a, s⟩; refine Prod.ext (Prod.ext rfl ?_) rfl; simp [frameStrEquiv])

end SymPlGH.Paper.Section15Steps
