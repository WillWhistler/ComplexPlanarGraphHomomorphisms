module

public import SymPlGH.Paper.Section15PiecesChartSummandRightFrob

/-!
# The right centre insertion preserves the two Frobenius forms
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Compressed

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} {d : FineCodeData X CR CL}
  {Xz Xj : Type} [Fintype Xz] [DecidableEq Xz] [Fintype Xj] [DecidableEq Xj]
  {ιZ : Matrix (stringWire d (loopWord true)) Xz ℂ} {ιJ : Matrix (stringWire d (pairWord true)) Xj ℂ}

theorem chart_centreRight₀_frob (hZ : ιZᴴ * ιZ = 1) (hZp : ιZ * ιZᴴ = centreProj d true)
    (hJ : ιJᴴ * ιJ = 1) (hJp : ιJ * ιJᴴ = pairLoopsProj d true) :
    (centreRight₀ d true ιZ ιJ)ᴴ * pairsMul₀ d true ιJ *
        (centreRight₀ d true ιZ ιJ ⊗ₖ (1 : Matrix Xj Xj ℂ)) =
      centreMul₀ d true ιZ * ((1 : Matrix Xz Xz ℂ) ⊗ₖ (centreRight₀ d true ιZ ιJ)ᴴ) := by
  have hI := incl_centreRight₀ hZ hZp hJp
  have hEι : pairLoopsProj d true * ιJ = ιJ := by rw [← hJp, Matrix.mul_assoc, hJ, Matrix.mul_one]
  have hLh : (centreRight₀ d true ιZ ιJ)ᴴ * ιJᴴ = (pairRightIns d true * ιZ)ᴴ := by
    rw [← Matrix.conjTranspose_mul, hI]
  have he : ιZ * (centreRight₀ d true ιZ ιJ)ᴴ = (pairRightIns d true)ᴴ * ιJ := by
    rw [centreRight₀, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, ← Matrix.mul_assoc, hZp, ← hEι]
    simp only [← Matrix.mul_assoc, centre_pairRightIns_adj]
  calc
    _ = ((centreRight₀ d true ιZ ιJ)ᴴ * ιJᴴ) * pairsMul d true *
        ((ιJ * centreRight₀ d true ιZ ιJ) ⊗ₖ ιJ) := by
        rw [pairsMul₀]
        simp only [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    _ = ιZᴴ * ((pairRightIns d true)ᴴ * pairsMul d true *
          (pairRightIns d true ⊗ₖ (1 : Matrix (stringWire d (pairWord true)) (stringWire d (pairWord true)) ℂ))) *
          (ιZ ⊗ₖ ιJ) := by
        rw [hLh, hI, Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    _ = _ := by
        rw [chart_pairRightIns_adj_pairsMul, centreMul₀]
        simp only [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, he]

end Compressed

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

variable {M xfer roots conj keep positive d hpc}

/-- The right insertion respects the Frobenius forms of the normalized products. -/
theorem centreRightMap_frob :
    (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).uᴴ *
        (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).m *
        (centreRightMap M xfer roots conj keep positive d hpc ⊗ₖ
          (1 : Matrix (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).B.X.Xo
            (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).B.X.Xo ℂ)) =
      (centreWithProduct M xfer roots conj keep positive d hpc).uᴴ *
        (centreWithProduct M xfer roots conj keep positive d hpc).m *
        ((1 : Matrix (centreWithProduct M xfer roots conj keep positive d hpc).B.X.Xo
            (centreWithProduct M xfer roots conj keep positive d hpc).B.X.Xo ℂ) ⊗ₖ
          (centreRightMap M xfer roots conj keep positive d hpc)ᴴ) := by
  have hs := centreScale_sqrt_ne M xfer roots conj keep positive d hpc
  have ht := pairLoopsScale_sqrt_ne M xfer roots conj keep positive d hpc true
  have hF := chart_centreRight₀_frob (centreIncl_iso (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive) (d := d) (hpc := hpc)) (centreIncl_range (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive) (d := d) (hpc := hpc))
    (pairLoopsIncl_iso (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive) (d := d) (hpc := hpc)) (pairLoopsIncl_range (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive) (d := d) (hpc := hpc))
  have hU := centreRight₀_unit (ιJ := (pairLoopsBundle M xfer roots conj keep positive d hpc true).X.incl)
    (centreIncl_iso (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive) (d := d) (hpc := hpc)) (centreIncl_range (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive) (d := d) (hpc := hpc))
  have key := congrArg (fun A => (centreUnit₀ d true (centreBundle M xfer roots conj keep positive d hpc).X.incl)ᴴ * A) hF
  simp only [← Matrix.mul_assoc, ← Matrix.conjTranspose_mul, hU] at key
  rw [centreWithProduct_u, pairLoopsWithProduct_u, centreWithProduct_m, pairLoopsWithProduct_m]
  unfold centreRightMap centreInsertRatio
  simp only [Matrix.conjTranspose_smul, star_sqrt_cast, star_div₀, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
  rw [key]
  congr 1
  field_simp

end SymPlGH.Paper.Section15Steps
