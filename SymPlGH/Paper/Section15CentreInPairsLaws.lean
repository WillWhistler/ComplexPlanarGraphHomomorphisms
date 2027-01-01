module

public import SymPlGH.Paper.Section15CentreInPairsCompressed
public import SymPlGH.Paper.Section15BundlesPartCFamily

@[expose] public section

/-!
# Lemmas 15.66, 15.67: the two insertions of the centre in `J`, on the objects of the bundles

With `s = √c_Z` and `t = √c_J` (the Grams of the compressed products of the centre and of `J`), the insertions
`f = (t/s) ι_J^* (ι_Z · ⊗ 𝟙)` and `g = (t/s) ι_J^* (𝟙 ⊗ ι_Z ·)` (`centreLeftMap`, `centreRightMap`) are maps of `𝔉₀`
from the centre to `J` and homomorphisms of the products and units of the two bundles with products:
`f m_Z = m_J (f ⊗ f)` and `f u_Z = u_J`. The left insertion keeps the Frobenius forms,
`u_J^* m_J (f ⊗ 1) = u_Z^* m_Z (1 ⊗ f^*)`; and the pairing of the product of the two insertions with the unit of `J`
is a multiple of the product of the pairings with the unit of the centre,
`u_J^* m_J (f ⊗ g) = (t² / s⁴) (u_Z^* ⊗ u_Z^*)` (`centreInsert_count`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

/-- The ratio `t / s` of the square roots of the Grams of the products of `J` and of the centre. -/
def centreInsertRatio : ℂ :=
  (((Real.sqrt (pairLoopsScale M xfer roots conj keep positive d hpc true) : ℝ) : ℂ)) /
    (((Real.sqrt (centreScale M xfer roots conj keep positive d hpc) : ℝ) : ℂ))

/-- **The scalar of the count**, `κ = t² / s⁴ = c_J / c_Z²`. -/
def centreInsertScale : ℂ :=
  ((pairLoopsScale M xfer roots conj keep positive d hpc true : ℝ) : ℂ) /
    ((centreScale M xfer roots conj keep positive d hpc : ℝ) : ℂ) ^ 2

/-- **The left insertion of the centre in `J`**: `z ↦ (t/s) ι_J^* (ι_Z z ⊗ 𝟙)`. -/
def centreLeftMap :
    Matrix (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).B.X.Xo
      (centreWithProduct M xfer roots conj keep positive d hpc).B.X.Xo ℂ :=
  centreInsertRatio M xfer roots conj keep positive d hpc •
    centreLeft₀ d true (centreBundle M xfer roots conj keep positive d hpc).X.incl
      (pairLoopsBundle M xfer roots conj keep positive d hpc true).X.incl

/-- **The right insertion of the centre in `J`**: `z ↦ (t/s) ι_J^* (𝟙 ⊗ ι_Z z)`. -/
def centreRightMap :
    Matrix (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).B.X.Xo
      (centreWithProduct M xfer roots conj keep positive d hpc).B.X.Xo ℂ :=
  centreInsertRatio M xfer roots conj keep positive d hpc •
    centreRight₀ d true (centreBundle M xfer roots conj keep positive d hpc).X.incl
      (pairLoopsBundle M xfer roots conj keep positive d hpc true).X.incl

theorem centreWithProduct_m :
    (centreWithProduct M xfer roots conj keep positive d hpc).m =
      (((Real.sqrt (centreScale M xfer roots conj keep positive d hpc) : ℝ) : ℂ))⁻¹ •
        centreMul₀ d true (centreBundle M xfer roots conj keep positive d hpc).X.incl := rfl

theorem centreWithProduct_u :
    (centreWithProduct M xfer roots conj keep positive d hpc).u =
      (((Real.sqrt (centreScale M xfer roots conj keep positive d hpc) : ℝ) : ℂ)) •
        centreUnit₀ d true (centreBundle M xfer roots conj keep positive d hpc).X.incl := rfl

theorem pairLoopsWithProduct_m :
    (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).m =
      (((Real.sqrt (pairLoopsScale M xfer roots conj keep positive d hpc true) : ℝ) : ℂ))⁻¹ •
        pairsMul₀ d true (pairLoopsBundle M xfer roots conj keep positive d hpc true).X.incl := rfl

theorem pairLoopsWithProduct_u :
    (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).u =
      (((Real.sqrt (pairLoopsScale M xfer roots conj keep positive d hpc true) : ℝ) : ℂ)) •
        pairsUnit₀ d true (pairLoopsBundle M xfer roots conj keep positive d hpc true).X.incl := rfl

section Laws

variable {M xfer roots conj keep positive d hpc}

theorem centreIncl_iso : (centreBundle M xfer roots conj keep positive d hpc).X.inclᴴ *
    (centreBundle M xfer roots conj keep positive d hpc).X.incl = 1 :=
  (centreBundle M xfer roots conj keep positive d hpc).X.iso

theorem centreIncl_range : (centreBundle M xfer roots conj keep positive d hpc).X.incl *
    (centreBundle M xfer roots conj keep positive d hpc).X.inclᴴ = centreProj d true :=
  centreRange_range xfer conj keep

theorem pairLoopsIncl_iso : (pairLoopsBundle M xfer roots conj keep positive d hpc true).X.inclᴴ *
    (pairLoopsBundle M xfer roots conj keep positive d hpc true).X.incl = 1 :=
  (pairLoopsBundle M xfer roots conj keep positive d hpc true).X.iso

theorem pairLoopsIncl_range : (pairLoopsBundle M xfer roots conj keep positive d hpc true).X.incl *
    (pairLoopsBundle M xfer roots conj keep positive d hpc true).X.inclᴴ = pairLoopsProj d true :=
  pairLoopsRange_range xfer conj keep true

theorem star_sqrt_cast (r : ℝ) : star (((Real.sqrt r : ℝ) : ℂ)) = ((Real.sqrt r : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.conj_ofReal]

end Laws

variable {M xfer roots conj keep positive d hpc}

/-- **The left insertion is a homomorphism of the products**: `f m_Z = m_J (f ⊗ f)`. -/
theorem centreLeftMap_mul :
    centreLeftMap M xfer roots conj keep positive d hpc * (centreWithProduct M xfer roots conj keep positive d hpc).m =
      (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).m *
        (centreLeftMap M xfer roots conj keep positive d hpc ⊗ₖ centreLeftMap M xfer roots conj keep positive d hpc) := by
  have hs := centreScale_sqrt_ne M xfer roots conj keep positive d hpc
  have ht := pairLoopsScale_sqrt_ne M xfer roots conj keep positive d hpc true
  rw [centreWithProduct_m, pairLoopsWithProduct_m]
  unfold centreLeftMap centreInsertRatio
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
  rw [centreLeft₀_mul centreIncl_iso centreIncl_range pairLoopsIncl_range]
  congr 1
  field_simp

/-- **The right insertion is a homomorphism of the products**: `g m_Z = m_J (g ⊗ g)`. -/
theorem centreRightMap_mul :
    centreRightMap M xfer roots conj keep positive d hpc * (centreWithProduct M xfer roots conj keep positive d hpc).m =
      (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).m *
        (centreRightMap M xfer roots conj keep positive d hpc ⊗ₖ centreRightMap M xfer roots conj keep positive d hpc) := by
  have hs := centreScale_sqrt_ne M xfer roots conj keep positive d hpc
  have ht := pairLoopsScale_sqrt_ne M xfer roots conj keep positive d hpc true
  rw [centreWithProduct_m, pairLoopsWithProduct_m]
  unfold centreRightMap centreInsertRatio
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
  rw [centreRight₀_mul centreIncl_iso centreIncl_range pairLoopsIncl_range]
  congr 1
  field_simp

/-- **The left insertion carries the unit of the centre to the unit of `J`**: `f u_Z = u_J`. -/
theorem centreLeftMap_unit :
    centreLeftMap M xfer roots conj keep positive d hpc * (centreWithProduct M xfer roots conj keep positive d hpc).u =
      (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).u := by
  have hs := centreScale_sqrt_ne M xfer roots conj keep positive d hpc
  rw [centreWithProduct_u, pairLoopsWithProduct_u]
  unfold centreLeftMap centreInsertRatio
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [centreLeft₀_unit centreIncl_iso centreIncl_range]
  congr 1
  field_simp

/-- **The right insertion carries the unit of the centre to the unit of `J`**: `g u_Z = u_J`. -/
theorem centreRightMap_unit :
    centreRightMap M xfer roots conj keep positive d hpc * (centreWithProduct M xfer roots conj keep positive d hpc).u =
      (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).u := by
  have hs := centreScale_sqrt_ne M xfer roots conj keep positive d hpc
  rw [centreWithProduct_u, pairLoopsWithProduct_u]
  unfold centreRightMap centreInsertRatio
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [centreRight₀_unit centreIncl_iso centreIncl_range]
  congr 1
  field_simp

/-- **The left insertion keeps the Frobenius forms** (the premise of an action read through it):
`u_J^* m_J (f ⊗ 1) = u_Z^* m_Z (1 ⊗ f^*)`. -/
theorem centreLeftMap_frob :
    (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).uᴴ *
        (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).m *
        (centreLeftMap M xfer roots conj keep positive d hpc ⊗ₖ
          (1 : Matrix (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).B.X.Xo
            (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).B.X.Xo ℂ)) =
      (centreWithProduct M xfer roots conj keep positive d hpc).uᴴ *
        (centreWithProduct M xfer roots conj keep positive d hpc).m *
        ((1 : Matrix (centreWithProduct M xfer roots conj keep positive d hpc).B.X.Xo
            (centreWithProduct M xfer roots conj keep positive d hpc).B.X.Xo ℂ) ⊗ₖ
          (centreLeftMap M xfer roots conj keep positive d hpc)ᴴ) := by
  have hs := centreScale_sqrt_ne M xfer roots conj keep positive d hpc
  have ht := pairLoopsScale_sqrt_ne M xfer roots conj keep positive d hpc true
  have hF := centreLeft₀_frob (centreIncl_iso (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive) (d := d) (hpc := hpc)) (centreIncl_range (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive) (d := d) (hpc := hpc))
    (pairLoopsIncl_iso (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive) (d := d) (hpc := hpc)) (pairLoopsIncl_range (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive) (d := d) (hpc := hpc))
  have hU := centreLeft₀_unit (ιJ := (pairLoopsBundle M xfer roots conj keep positive d hpc true).X.incl)
    (centreIncl_iso (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive) (d := d) (hpc := hpc)) (centreIncl_range (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive) (d := d) (hpc := hpc))
  have key := congrArg (fun A => (centreUnit₀ d true (centreBundle M xfer roots conj keep positive d hpc).X.incl)ᴴ * A) hF
  simp only [← Matrix.mul_assoc, ← Matrix.conjTranspose_mul, hU] at key
  rw [centreWithProduct_u, pairLoopsWithProduct_u, centreWithProduct_m, pairLoopsWithProduct_m]
  unfold centreLeftMap centreInsertRatio
  simp only [Matrix.conjTranspose_smul, star_sqrt_cast, star_div₀, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
  rw [key]
  congr 1
  field_simp

/-- **The count of the two insertions**: `u_J^* m_J (f ⊗ g) = κ (u_Z^* ⊗ u_Z^*)`, `κ = t² / s⁴`. -/
theorem centreInsert_count :
    (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).uᴴ *
        (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).m *
        (centreLeftMap M xfer roots conj keep positive d hpc ⊗ₖ centreRightMap M xfer roots conj keep positive d hpc) =
      centreInsertScale M xfer roots conj keep positive d hpc •
        (((centreWithProduct M xfer roots conj keep positive d hpc).uᴴ ⊗ₖ
          (centreWithProduct M xfer roots conj keep positive d hpc).uᴴ).submatrix (fun _ => ((), ())) id) := by
  have hs := centreScale_sqrt_ne M xfer roots conj keep positive d hpc
  have ht := pairLoopsScale_sqrt_ne M xfer roots conj keep positive d hpc true
  have hP := pairsUnit₀_centrePair₀ (ιZ := (centreBundle M xfer roots conj keep positive d hpc).X.incl)
    (pairLoopsIncl_range (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive) (d := d) (hpc := hpc))
  have hM := centreLeft₀_mul_right (centreIncl_iso (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive) (d := d) (hpc := hpc)) (centreIncl_range (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive) (d := d) (hpc := hpc)) (pairLoopsIncl_range (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive) (d := d) (hpc := hpc))
  rw [centreWithProduct_u, pairLoopsWithProduct_u, pairLoopsWithProduct_m]
  unfold centreLeftMap centreRightMap centreInsertRatio centreInsertScale
  simp only [Matrix.conjTranspose_smul, star_sqrt_cast, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_kronecker,
    Matrix.kronecker_smul, smul_smul]
  rw [Matrix.mul_assoc, hM, hP]
  have e1 : (((Real.sqrt (pairLoopsScale M xfer roots conj keep positive d hpc true) : ℝ) : ℂ)) ^ 2 =
      ((pairLoopsScale M xfer roots conj keep positive d hpc true : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (pairLoopsScale_pos M xfer roots conj keep positive d hpc true).le]
  have e2 : (((Real.sqrt (centreScale M xfer roots conj keep positive d hpc) : ℝ) : ℂ)) ^ 2 =
      ((centreScale M xfer roots conj keep positive d hpc : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (centreScale_pos M xfer roots conj keep positive d hpc).le]
  have hk : (((Real.sqrt (pairLoopsScale M xfer roots conj keep positive d hpc true) : ℝ) : ℂ)) / (((Real.sqrt (centreScale M xfer roots conj keep positive d hpc) : ℝ) : ℂ)) * ((((Real.sqrt (pairLoopsScale M xfer roots conj keep positive d hpc true) : ℝ) : ℂ)) / (((Real.sqrt (centreScale M xfer roots conj keep positive d hpc) : ℝ) : ℂ))) * ((((Real.sqrt (pairLoopsScale M xfer roots conj keep positive d hpc true) : ℝ) : ℂ))⁻¹ * (((Real.sqrt (pairLoopsScale M xfer roots conj keep positive d hpc true) : ℝ) : ℂ))) =
      ((pairLoopsScale M xfer roots conj keep positive d hpc true : ℝ) : ℂ) /
        ((centreScale M xfer roots conj keep positive d hpc : ℝ) : ℂ) ^ 2 * ((((Real.sqrt (centreScale M xfer roots conj keep positive d hpc) : ℝ) : ℂ)) * (((Real.sqrt (centreScale M xfer roots conj keep positive d hpc) : ℝ) : ℂ))) := by
    rw [← e1, ← e2]; field_simp
  ext u ⟨a, c⟩
  simp only [Matrix.smul_apply, Matrix.submatrix_apply, smul_eq_mul, Pi.smul_apply, Matrix.kroneckerMap_apply,
    id]
  linear_combination
    ((centreUnit₀ d true (centreBundle M xfer roots conj keep positive d hpc).X.incl)ᴴ () a *
      (centreUnit₀ d true (centreBundle M xfer roots conj keep positive d hpc).X.incl)ᴴ () c) * hk

theorem pairLeftIns_eq_juxt :
    pairLeftIns d true = ((1 : Matrix (stringWire d (loopWord true)) (stringWire d (loopWord true)) ℂ) ⊗ₖ
      loopOnes d true).submatrix (stringAppendEquiv d (loopWord true) (loopWord true))
        (stringAppendEquiv d (loopWord true) []) := by
  ext r x
  simp only [pairLeftIns, Matrix.of_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_one]
  rfl

theorem pairRightIns_eq_juxt :
    pairRightIns d true = (loopOnes d true ⊗ₖ
      (1 : Matrix (stringWire d (loopWord true)) (stringWire d (loopWord true)) ℂ)).submatrix
        (stringAppendEquiv d (loopWord true) (loopWord true)) (stringAppendEquiv d [] (loopWord true)) := by
  ext r x
  simp only [pairRightIns, Matrix.of_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, one_mul]
  rfl

theorem centreInsertRatio_ne : centreInsertRatio M xfer roots conj keep positive d hpc ≠ 0 :=
  div_ne_zero (pairLoopsScale_sqrt_ne M xfer roots conj keep positive d hpc true)
    (centreScale_sqrt_ne M xfer roots conj keep positive d hpc)

/-- **The left insertion is a nonzero multiple of a map of `𝔉₀`**: the compression of `1 ⊗ 𝟙`. -/
theorem centreLeftMap_F0 :
    ∃ c : ℂ, c ≠ 0 ∧ F0Map (centreWithProduct M xfer roots conj keep positive d hpc).B.X
      (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).B.X
      (c • centreLeftMap M xfer roots conj keep positive d hpc) := by
  refine ⟨(centreInsertRatio M xfer roots conj keep positive d hpc)⁻¹,
    inv_ne_zero (centreInsertRatio_ne (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) (hpc := hpc)), ?_⟩
  have h := F0Map.of_raw xfer conj keep (centreWithProduct M xfer roots conj keep positive d hpc).B.X
    (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).B.X
    (FineMap.juxt (FineMap.id (loopWord true)) (loopOnes_fineMap true))
  unfold centreLeftMap
  rw [smul_smul, inv_mul_cancel₀ (centreInsertRatio_ne (M := M) (xfer := xfer) (roots := roots) (conj := conj)
    (keep := keep) (positive := positive) (d := d) (hpc := hpc)), one_smul, centreLeft₀, pairLeftIns_eq_juxt]
  exact h

/-- **The right insertion is a nonzero multiple of a map of `𝔉₀`**: the compression of `𝟙 ⊗ 1`. -/
theorem centreRightMap_F0 :
    ∃ c : ℂ, c ≠ 0 ∧ F0Map (centreWithProduct M xfer roots conj keep positive d hpc).B.X
      (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).B.X
      (c • centreRightMap M xfer roots conj keep positive d hpc) := by
  refine ⟨(centreInsertRatio M xfer roots conj keep positive d hpc)⁻¹,
    inv_ne_zero (centreInsertRatio_ne (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) (hpc := hpc)), ?_⟩
  have h := F0Map.of_raw xfer conj keep (centreWithProduct M xfer roots conj keep positive d hpc).B.X
    (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).B.X
    (FineMap.juxt (loopOnes_fineMap true) (FineMap.id (loopWord true)))
  unfold centreRightMap
  rw [smul_smul, inv_mul_cancel₀ (centreInsertRatio_ne (M := M) (xfer := xfer) (roots := roots) (conj := conj)
    (keep := keep) (positive := positive) (d := d) (hpc := hpc)), one_smul, centreRight₀, pairRightIns_eq_juxt]
  exact h

end SymPlGH.Paper.Section15Steps
