module

public import SymPlGH.Paper.Section15PiecesChartDomain1572
public import SymPlGH.Paper.Section15LoopsCupStar

/-!
# The centre acts on the grade-zero algebra by a dagger action (Lemma 15.72, Step 8)

The inclusion `f` of the centre `Z` in the grade-zero algebra `𝔄` keeps the Frobenius forms:
`u_𝔄^* m_𝔄 (f ⊗ 1) = u_Z^* m_Z (1 ⊗ f^*)` (`zeroAlgIncl_frob`). Both sides are `(s c)^{-1/2} ε(ι_Z ⊗ -)` and
`ε(ι_Z ⊗ Z -)` on the grade-zero algebra, `ε = 𝟙^* m` the Frobenius form of the doubled wire, and these agree because
the star `x ↦ V x̄` keeps the centre (`centre_frobForm`). The lift of `f` then keeps the Frobenius forms of the
bundled codes (`zeroAlgInclL_frob`), and the action of the centre on the bundle of the grade-zero algebra by the left
multiplications of the lifted inclusion is a dagger action (`centreZeroAlgAct_placeAction`): its slices carry the
adjoint to the star of the code. So the numbered summand `𝔭_i` is an orthogonal projection
(`zeroAlgSummand_herm`).

Paper: Lemma 15.72 (Step 8); Lemma 15.17(a); (CA5).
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

open Matrix
open scoped Kronecker

section ZeroAlgDagger

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Codes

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

set_option quotPrecheck false in
set_option hygiene false in
local notation "BA" => gradeZeroAlgBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "ZW" => centreWithProduct M xfer roots conj keep positive d hpc

theorem loopOnes_adj_gradeZero :
    (loopOnes d true)ᴴ * gradeZeroProj d (loopWord true) = (loopOnes d true)ᴴ := by
  have h : gradeZeroProj d (loopWord true) * loopOnes d true = loopOnes d true := by
    ext w u
    have := congrFun (gradeZeroProj_ones d (loopWord true)) w
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, loopOnes] using this
  conv_lhs => rw [← gradeZeroProj_herm d (loopWord true)]
  rw [← Matrix.conjTranspose_mul, h]

theorem loopOnes_adj_centre : (loopOnes d true)ᴴ * centreProj d true = (loopOnes d true)ᴴ := by
  have h : centreProj d true * loopOnes d true = loopOnes d true := by
    ext w u
    have := congrFun (centreProj_spec d true).2.2.2.2 w
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, loopOnes] using this
  conv_lhs => rw [← (centreProj_spec d true).1]
  rw [← Matrix.conjTranspose_mul, h]

set_option maxHeartbeats 2000000 in
/-- **The inclusion of the centre keeps the Frobenius forms**: `u_𝔄^* m_𝔄 (f ⊗ 1) = u_Z^* m_Z (1 ⊗ f^*)`. -/
theorem zeroAlgIncl_frob :
    (zeroAlgUnit M xfer roots conj keep positive d hpc)ᴴ * zeroAlgMul M xfer roots conj keep positive d hpc *
        (zeroAlgIncl M xfer roots conj keep positive d hpc ⊗ₖ (1 : Matrix (BA).X.Xo (BA).X.Xo ℂ)) =
      (ZW).uᴴ * (ZW).m *
        ((1 : Matrix (ZW).B.X.Xo (ZW).B.X.Xo ℂ) ⊗ₖ (zeroAlgIncl M xfer roots conj keep positive d hpc)ᴴ) := by
  set ιA := zeroAlgIota M xfer roots conj keep positive d hpc
  set ιZ := centreIota M xfer roots conj keep positive d hpc
  set σ := zeroAlgScale M d
  set r := centreRoot M xfer roots conj keep positive d hpc
  have hσ : σ ≠ 0 := zeroAlgScale_ne M d
  have hr : r ≠ 0 := centreScale_sqrt_ne M xfer roots conj keep positive d hpc
  have hσs : star σ = σ := Complex.conj_ofReal _
  have hrs : star r = r := Complex.conj_ofReal _
  have hAA : ιA * ιAᴴ = gradeZeroProj d (loopWord true) := zeroAlgBundle_range M xfer roots conj keep positive d hpc
  have hZZ : ιZ * ιZᴴ = centreProj d true := centreIota_range M xfer roots conj keep positive d hpc
  have hAZ : ιA * (ιAᴴ * ιZ) = ιZ := zeroAlg_centre_incl M xfer roots conj keep positive d hpc
  have hZι : centreProj d true * ιZ = ιZ :=
    centre_mul_iso (centreIota_iso M xfer roots conj keep positive d hpc) hZZ
  have mL : (ιAᴴ * loopOnes d true)ᴴ * (ιAᴴ * loopMul d true * (ιA ⊗ₖ ιA)) *
      ((ιAᴴ * ιZ) ⊗ₖ (1 : Matrix (BA).X.Xo (BA).X.Xo ℂ)) = (loopOnes d true)ᴴ * loopMul d true * (ιZ ⊗ₖ ιA) := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc (loopOnes d true)ᴴ * ιA * (ιAᴴ * loopMul d true * (ιA ⊗ₖ ιA)) *
          ((ιAᴴ * ιZ) ⊗ₖ (1 : Matrix (BA).X.Xo (BA).X.Xo ℂ))
        = (loopOnes d true)ᴴ * (ιA * ιAᴴ) * loopMul d true *
            ((ιA ⊗ₖ ιA) * ((ιAᴴ * ιZ) ⊗ₖ (1 : Matrix (BA).X.Xo (BA).X.Xo ℂ))) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [← Matrix.mul_kronecker_mul, hAZ, Matrix.mul_one, hAA, loopOnes_adj_gradeZero]
  have mR : (ιZᴴ * loopOnes d true)ᴴ * (ιZᴴ * loopMul d true * (ιZ ⊗ₖ ιZ)) *
      ((1 : Matrix (ZW).B.X.Xo (ZW).B.X.Xo ℂ) ⊗ₖ (ιAᴴ * ιZ)ᴴ) =
        (loopOnes d true)ᴴ * loopMul d true * (ιZ ⊗ₖ (centreProj d true * ιA)) := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
    calc (loopOnes d true)ᴴ * ιZ * (ιZᴴ * loopMul d true * (ιZ ⊗ₖ ιZ)) *
          ((1 : Matrix (ZW).B.X.Xo (ZW).B.X.Xo ℂ) ⊗ₖ (ιZᴴ * ιA))
        = (loopOnes d true)ᴴ * (ιZ * ιZᴴ) * loopMul d true *
            ((ιZ ⊗ₖ ιZ) * ((1 : Matrix (ZW).B.X.Xo (ZW).B.X.Xo ℂ) ⊗ₖ (ιZᴴ * ιA))) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, ← Matrix.mul_assoc ιZ, hZZ, loopOnes_adj_centre]
  have hm : (loopOnes d true)ᴴ * loopMul d true * (ιZ ⊗ₖ (centreProj d true * ιA)) =
      (loopOnes d true)ᴴ * loopMul d true * (ιZ ⊗ₖ ιA) := centre_frobForm d ιZ ιA hZι
  have L : (zeroAlgUnit M xfer roots conj keep positive d hpc)ᴴ * zeroAlgMul M xfer roots conj keep positive d hpc *
        (zeroAlgIncl M xfer roots conj keep positive d hpc ⊗ₖ (1 : Matrix (BA).X.Xo (BA).X.Xo ℂ)) =
      (star σ⁻¹ * σ * (σ * r)⁻¹) • ((loopOnes d true)ᴴ * loopMul d true * (ιZ ⊗ₖ ιA)) := by
    rw [← mL]
    change (σ⁻¹ • (ιAᴴ * loopOnes d true))ᴴ * (σ • (ιAᴴ * loopMul d true * (ιA ⊗ₖ ιA))) *
      (((σ * r)⁻¹ • (ιAᴴ * ιZ)) ⊗ₖ (1 : Matrix (BA).X.Xo (BA).X.Xo ℂ)) = _
    simp only [Matrix.conjTranspose_smul, Matrix.smul_kronecker, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul]
    congr 1
    ring
  have R : (ZW).uᴴ * (ZW).m *
        ((1 : Matrix (ZW).B.X.Xo (ZW).B.X.Xo ℂ) ⊗ₖ (zeroAlgIncl M xfer roots conj keep positive d hpc)ᴴ) =
      (star r * r⁻¹ * star (σ * r)⁻¹) • ((loopOnes d true)ᴴ * loopMul d true * (ιZ ⊗ₖ ιA)) := by
    rw [← hm, ← mR]
    change (r • (ιZᴴ * loopOnes d true))ᴴ * (r⁻¹ • (ιZᴴ * loopMul d true * (ιZ ⊗ₖ ιZ))) *
      ((1 : Matrix (ZW).B.X.Xo (ZW).B.X.Xo ℂ) ⊗ₖ ((σ * r)⁻¹ • (ιAᴴ * ιZ))ᴴ) = _
    simp only [Matrix.conjTranspose_smul, Matrix.kronecker_smul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul]
    congr 1
    ring
  rw [L, R]
  congr 1
  rw [star_inv₀, star_inv₀, star_mul, hσs, hrs]
  field_simp

/-- The lifted unit of the grade-zero algebra through the column of the unit object. -/
theorem zeroAlgCode_eta_eq : (zeroAlgCode M xfer roots conj keep positive d hpc).η =
    zeroAlgFl M xfer roots conj keep positive d hpc * unitLiftCol (M := M) (xfer := xfer) (roots := roots)
      (conj := conj) (keep := keep) (positive := positive) (d := d) (hpc := hpc) := by
  ext x u
  simp only [bundleUnitVec, unitLiftCol, Matrix.of_apply, Matrix.mul_apply, ← Matrix.mulVec_mulVec]
  rfl

set_option maxHeartbeats 2000000 in
/-- **The lifted inclusion keeps the Frobenius forms of the bundled codes.** -/
theorem zeroAlgInclL_frob :
    (zeroAlgCode M xfer roots conj keep positive d hpc).ηᴴ * (zeroAlgCode M xfer roots conj keep positive d hpc).m *
        (zeroAlgInclL M xfer roots conj keep positive d hpc ⊗ₖ
          (1 : Matrix (zeroAlgCode M xfer roots conj keep positive d hpc).H
            (zeroAlgCode M xfer roots conj keep positive d hpc).H ℂ)) =
      (ZW).code.ηᴴ * (ZW).code.m *
        ((1 : Matrix (ZW).code.H (ZW).code.H ℂ) ⊗ₖ (zeroAlgInclL M xfer roots conj keep positive d hpc)ᴴ) := by
  obtain ⟨V, hV⟩ := BundleData.juxt_productLift M xfer roots conj keep positive d (ZW).B (BA)
  have k := liftedHom_frob hpc (ZW).hU (ZW).hml (zeroAlgU_spec M xfer roots conj keep positive d hpc)
    (zeroAlgMl_spec M xfer roots conj keep positive d hpc) hV (ZW).hfl
    (zeroAlgFl_spec M xfer roots conj keep positive d hpc) (zeroAlgInclL_spec M xfer roots conj keep positive d hpc)
    (zeroAlgIncl_frob M xfer roots conj keep positive d hpc)
  rw [zeroAlgCode_eta_eq, code_eta_eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
  simp only [BundleWithProduct.code, zeroAlgCode, bundleProductMap, Matrix.mul_assoc] at k ⊢
  exact congrArg (fun Z => unitLiftColᴴ * Z) k

/-- **The centre acts on the bundle of the grade-zero algebra by a dagger action** (Lemma 15.72, Step 8): the left
multiplications of the lifted inclusion are multiplicative, unital and carry the adjoint to the star of the code of
the centre. -/
theorem centreZeroAlgAct_placeAction :
    (ZW).code.PlaceAction (centreZeroAlgAct M xfer roots conj keep positive d hpc) :=
  placeAction_through_frob (zeroAlgCode_regular M xfer roots conj keep positive d hpc)
    (zeroAlgInclL_mul M xfer roots conj keep positive d hpc) (zeroAlgInclL_unit M xfer roots conj keep positive d hpc)
    (zeroAlgInclL_frob M xfer roots conj keep positive d hpc)

end ZeroAlgDagger

section PrintedDagger

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Codes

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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

/-- **The action of the centre on the grade-zero algebra, read through the family, is a dagger action**. -/
theorem centreZeroAlgActF_placeAction :
    ((Fp).code centreSortJ).PlaceAction (centreZeroAlgActF M xfer roots conj keep positive d lxfer hpc) :=
  centreZeroAlgAct_placeAction M xfer roots conj keep positive d hpc

/-- **The dagger clause**: the adjoint of a slice of the action of the centre is the star of the code of the centre. -/
theorem centreZeroAlgActF_dagger (h : ((Fp).code centreSortJ).H) :
    (placeSlice (centreZeroAlgActF M xfer roots conj keep positive d lxfer hpc) h)ᴴ =
      ∑ c, ((Fp).code centreSortJ).cup h c • placeSlice (centreZeroAlgActF M xfer roots conj keep positive d lxfer hpc) c :=
  (centreZeroAlgActF_placeAction M xfer roots conj keep positive d lxfer hpc).dagger h

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

/-- **The numbered summand `𝔭_i` is self-adjoint**, hence an orthogonal projection. -/
theorem zeroAlgSummand_herm (i : Cs.X centreSortJ) :
    (zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R i)ᴴ =
      zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R i :=
  R.openedProj_conjTranspose (centreZeroAlgActF_placeAction M xfer roots conj keep positive d lxfer hpc) i

end PrintedDagger

end SymPlGH.Paper.Section15Steps
