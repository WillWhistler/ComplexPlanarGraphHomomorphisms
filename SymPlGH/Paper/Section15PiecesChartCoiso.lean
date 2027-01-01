module

public import SymPlGH.Paper.Section15PiecesChart1572
public import SymPlGH.Paper.Section15BundlesLabelsActGram
public import SymPlGH.Paper.Section15PairsOfLoopsHatGram
public import SymPlGH.Paper.Section15LoopsEndCutForm

/-!
# The Gram of the ordinary chart slices

The two factors of the chart are independent copies of the grade-zero
algebra. Reading the grade-zero cup gives the Gram on either leg, since
the cup is symmetric. The lift preserves the resulting squared scalar.
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Record
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces
open SymPlGH.Evaluation.Odd.Codes (placeSlice sum_kronecker_place kronecker_sum_place)
open scoped Matrix Kronecker Classical

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

/-- Reading a family on the columns of an inclusion inserts its range
projection on the first leg of the cup. -/
private theorem chart_column_gram {I J W : Type} [Fintype I] [Fintype J] [Fintype W]
    (ι : Matrix I J ℂ) (H : I → Matrix W W ℂ) (V : Matrix I I ℂ)
    (hs : Vᵀ = V) (hadj : ∀ a, ∑ u, V u a • H u = (H a)ᴴ) :
    ∑ x, (∑ a, ι a x • H a) * (∑ a, ι a x • H a)ᴴ =
      ∑ a, ∑ u, (ι * ιᴴ * V) a u • (H a * H u) := by
  have hv (u b : I) : V u b = V b u := congrFun (congrFun hs b) u
  calc ∑ x, (∑ a, ι a x • H a) * (∑ a, ι a x • H a)ᴴ
      = ∑ a, ∑ b, (ι * ιᴴ) a b • (H a * (H b)ᴴ) := by
        simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.sum_mul]
        simp only [Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← Finset.sum_smul, Matrix.mul_apply]
        congr 1
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ = _ := by
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [← hadj, Matrix.mul_sum, Matrix.mul_smul, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← Finset.sum_smul, Matrix.mul_apply]
        simp only [hv u]

private theorem chart_kron_gram {J Y : Type} [Fintype J] [Fintype Y] [DecidableEq Y]
    (L R : J → Matrix Y Y ℂ) (a : ℂ) (hL : ∑ x, L x * (L x)ᴴ = a • 1)
    (hR : ∑ x, R x * (R x)ᴴ = a • 1) :
    ∑ x, ∑ y, (L x ⊗ₖ R y) * (L x ⊗ₖ R y)ᴴ = (a ^ 2) • 1 := by
  simp only [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
  simp only [← kronecker_sum_place, ← sum_kronecker_place, hL, hR]
  rw [Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.one_kronecker_one, smul_smul, pow_two]

section GradeZero

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} (d : FineCodeData X CR CL)
  (F : MaskedDoubleHadamardForm CR) (G : MaskedDoubleHadamardForm CL) (b : Bool)

include F G

private theorem chart_cup_hat :
    ∑ a, ∑ u, loopCupMat d b a u • (loopHat d b a * loopHat d b u) =
      (loopScale d b : ℂ) • 1 := by
  have hc (z : stringWire d (loopWord b)) :
      ∑ a, ∑ u, loopCupMat d b a u * loopMul d b z (a,u) = (loopScale d b : ℂ) := by
    have h := congrFun (congrFun (loopMul_cup d b) z) ()
    rw [← loopLeft_eq, Matrix.mul_apply, Fintype.sum_prod_type] at h
    simp only [Matrix.smul_apply, loopOnes, Matrix.of_apply, smul_eq_mul, mul_one] at h
    rw [loopScale_eq]
    refine Eq.trans ?_ h
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun u _ => ?_
    rw [mul_comm]
    simp only [loopCupMat, Matrix.of_apply, loopCup, Matrix.mulVec, dotProduct, Matrix.mul_apply]
  calc ∑ a, ∑ u, loopCupMat d b a u • (loopHat d b a * loopHat d b u)
      = ∑ z, (∑ a, ∑ u, loopCupMat d b a u * loopMul d b z (a,u)) • loopHat d b z := by
        simp only [loopHat_mul d F G, Finset.smul_sum, smul_smul, Finset.sum_smul]
        conv_rhs => rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by simp only [hc, ← Finset.smul_sum, sum_loopHat]

private theorem chart_cup_hat_transpose :
    ∑ a, ∑ u, loopCupMat d b a u • ((loopHat d b a)ᵀ * (loopHat d b u)ᵀ) =
      (loopScale d b : ℂ) • 1 := by
  have h := congrArg Matrix.transpose (chart_cup_hat d F G b)
  simp only [Matrix.transpose_sum, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_one] at h
  refine Eq.trans ?_ h
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun u _ => ?_
  rw [show loopCupMat d b u a = loopCupMat d b a u from congrFun (congrFun (loopCupMat_transpose d b) a) u]

/-- The action of the juxtaposed grade-zero ranges has Gram
`|Γ|⁻²` on the doubled wire. -/
theorem pairHatAct_gradeZero_gram {J : Type} [Fintype J]
    (ι : Matrix (stringWire d (loopWord b)) J ℂ) (hp : ι * ιᴴ = gradeZeroProj d (loopWord b)) :
    let A := pairHatAct d b ((ι ⊗ₖ ι).submatrix (pairSplit d b) id)
    ∑ x, A x * (A x)ᴴ = ((loopScale d b : ℂ) ^ 2) • 1 := by
  let L := fun x : J => ∑ a, ι a x • (loopHat d b a)ᵀ
  let R := fun x : J => ∑ a, ι a x • loopHat d b a
  have hL : ∑ x, L x * (L x)ᴴ = (loopScale d b : ℂ) • 1 := by
    have hadj (a : stringWire d (loopWord b)) :
        ∑ u, loopCupV d b u a • (loopHat d b u)ᵀ = ((loopHat d b a)ᵀ)ᴴ := by
      rw [Matrix.conjTranspose_transpose_eq_transpose_conjTranspose, ← sum_loopCupV_smul_loopHat d F G,
        Matrix.transpose_sum]
      simp only [Matrix.transpose_smul]
    dsimp only [L]
    rw [chart_column_gram ι (fun a => (loopHat d b a)ᵀ) _ (loopCupV_symm d b) hadj,
      hp, ← loopCupMat_eq, chart_cup_hat_transpose d F G]
  have hR : ∑ x, R x * (R x)ᴴ = (loopScale d b : ℂ) • 1 := by
    dsimp only [R]
    rw [chart_column_gram ι (loopHat d b) _ (loopCupV_symm d b) (sum_loopCupV_smul_loopHat d F G b),
      hp, ← loopCupMat_eq, chart_cup_hat d F G]
  have he (x y : J) :
      pairHatAct d b ((ι ⊗ₖ ι).submatrix (pairSplit d b) id) (x,y) = L x ⊗ₖ R y := by
    rw [pairHatAct_eq_sum, ← (pairSplit d b).symm.sum_comp, Fintype.sum_prod_type]
    simp only [pairCoordHat, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Equiv.apply_symm_apply,
      id_eq, L, R, sum_kronecker_place]
    simp only [kronecker_sum_place, Matrix.smul_kronecker, Matrix.kronecker_smul, Finset.smul_sum, smul_smul]
  dsimp only
  rw [Fintype.sum_prod_type]
  simp only [he]
  exact chart_kron_gram L R _ hL hR

end GradeZero

private theorem chart_gram_submatrix {I J W : Type} [Fintype I] [DecidableEq I] [Fintype J]
    [Fintype W] [DecidableEq W] (e : W ≃ I) (A : J → Matrix I I ℂ) (a : ℂ)
    (h : ∑ j, A j * (A j)ᴴ = a • 1) :
    ∑ j, (A j).submatrix e e * ((A j).submatrix e e)ᴴ = a • 1 := by
  simp only [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]
  have k := congrArg (fun U => U.submatrix e e) h
  simp only [Matrix.submatrix_smul, Pi.smul_apply, Matrix.submatrix_one_equiv] at k
  rw [← k]
  ext i j
  simp only [Matrix.sum_apply, Matrix.submatrix_apply]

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

set_option quotPrecheck false in
set_option hygiene false in
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc
local notation "B₀" => chartSlices M xfer roots conj keep positive d hpc

/-- The unscaled chart has Gram `|Γ|⁻²` on the whole doubled wire. -/
theorem chartSlices_gram :
    ∑ h, B₀ h * (B₀ h)ᴴ = ((loopScale d true : ℂ) ^ 2) • 1 := by
  let A := gradeZeroAlgBundle M xfer roots conj keep positive d hpc
  have hp : A.X.incl * A.X.inclᴴ = gradeZeroProj d (loopWord true) :=
    (SymPlGH.Decision.Spaces.Pair.isoMat_spec (gradeZeroProj_herm d _) (gradeZeroProj_idem d _)).2
  let H := pairHatAct d true (Z₀).X.incl
  have hg : ∑ x, H x * (H x)ᴴ = ((loopScale d true : ℂ) ^ 2) • 1 :=
    pairHatAct_gradeZero_gram d S.charts.rightForm S.charts.leftForm true A.X.incl hp
  exact chart_gram_submatrix doubledEquiv (placeSlice (liftPairAct (Z₀).base H)) _
    ((liftPairAct_gram hpc (Z₀).base H).trans hg)

/-- The ordinary chart slices are coisometric up to a positive scalar. -/
theorem chartSlices_coisometry :
    ∃ c : ℝ, 0 < c ∧ ∑ h, B₀ h * (B₀ h)ᴴ = (c : ℂ) • 1 := by
  refine ⟨loopScale d true ^ 2, pow_pos (loopProj_spec d true).1 _, ?_⟩
  rw [Complex.ofReal_pow]
  exact chartSlices_gram M xfer roots conj keep positive d hpc

end SymPlGH.Paper.Section15Steps
