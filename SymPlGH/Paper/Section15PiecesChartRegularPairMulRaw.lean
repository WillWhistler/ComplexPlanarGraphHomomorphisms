module

public import SymPlGH.Paper.Section15PiecesChartPairClosed
public import SymPlGH.Paper.Section15PiecesChartDomain1572

/-!
# The multiplication in the chart before lifting

The projected crossing passes the next first factor through both old
factors. The raw product therefore restricts to two copies of the
unnormalised multiplication on the grade-zero range.
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.Section15Steps.ChartRegularPair

open Matrix
open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {W K A : Type} [Fintype W] [DecidableEq W] [Fintype K] [Fintype A] [DecidableEq A]

private theorem restrict_pair (I : Matrix W A ℂ)
    (C : Matrix (W × (W × W)) ((W × W) × W) ℂ) (m : Matrix W (W × W) ℂ)
    (D : Matrix (A × (A × A)) ((A × A) × A) ℂ)
    (hc : C * ((I ⊗ₖ I) ⊗ₖ I) = (I ⊗ₖ (I ⊗ₖ I)) * D) :
    (I ⊗ₖ I)ᴴ * loopPairCompose C m * ((I ⊗ₖ I) ⊗ₖ (I ⊗ₖ I)) =
      loopPairCompose D (Iᴴ * m * (I ⊗ₖ I)) := by
  let R := (C ⊗ₖ (1 : Matrix W W ℂ)).submatrix (pairRegroupOut W) (pairRegroupIn W)
  let S := (D ⊗ₖ (1 : Matrix A A ℂ)).submatrix (pairRegroupOut A) (pairRegroupIn A)
  have he : R * ((I ⊗ₖ I) ⊗ₖ (I ⊗ₖ I)) = ((I ⊗ₖ I) ⊗ₖ (I ⊗ₖ I)) * S := by
    unfold R S
    conv_lhs => rw [← kron4_regroupIn I, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, hc]
    conv_rhs => rw [← kron4_regroupOut I, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one]
  rw [loopPairCompose_eq, loopPairCompose_eq, Matrix.mul_assoc _ _ ((I ⊗ₖ I) ⊗ₖ (I ⊗ₖ I)),
    Matrix.mul_assoc (m ⊗ₖ m), he, ← Matrix.mul_assoc _ _ S, ← Matrix.mul_assoc _ _ S,
    Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.mul_assoc Iᴴ]

omit [DecidableEq W] [DecidableEq A] in
private theorem split_cross (e : K ≃ W × W) (I : Matrix W A ℂ)
    (C : Matrix (W × K) (K × W) ℂ) (D : Matrix (A × (A × A)) ((A × A) × A) ℂ)
    (hc : C * ((I ⊗ₖ I).submatrix e id ⊗ₖ I) = (I ⊗ₖ (I ⊗ₖ I).submatrix e id) * D) :
    C.submatrix (Equiv.prodCongr (Equiv.refl W) e.symm) (Equiv.prodCongr e.symm (Equiv.refl W)) *
        ((I ⊗ₖ I) ⊗ₖ I) = (I ⊗ₖ (I ⊗ₖ I)) * D := by
  let u := Equiv.prodCongr e.symm (Equiv.refl W)
  let v := Equiv.prodCongr (Equiv.refl W) e.symm
  have hi : (I ⊗ₖ I) ⊗ₖ I = ((I ⊗ₖ I).submatrix e id ⊗ₖ I).submatrix u id := by
    ext x y
    simp [Matrix.kroneckerMap_apply, u]
  have ho : I ⊗ₖ (I ⊗ₖ I) = (I ⊗ₖ (I ⊗ₖ I).submatrix e id).submatrix v id := by
    ext x y
    simp [Matrix.kroneckerMap_apply, v]
  rw [hi, ho, Matrix.submatrix_mul_equiv, hc,
    Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.submatrix_id_id]

omit [Fintype A] [DecidableEq W] [DecidableEq A] in
private theorem split_pair (e : K ≃ W × W) (I : Matrix W A ℂ)
    (f : Matrix (W × W) ((W × W) × (W × W)) ℂ) :
    let J := (I ⊗ₖ I).submatrix e id
    Jᴴ * f.submatrix e (Equiv.prodCongr e e) * (J ⊗ₖ J) =
      (I ⊗ₖ I)ᴴ * f * ((I ⊗ₖ I) ⊗ₖ (I ⊗ₖ I)) := by
  intro J
  have he : J ⊗ₖ J = ((I ⊗ₖ I) ⊗ₖ (I ⊗ₖ I)).submatrix (Equiv.prodCongr e e) id := rfl
  rw [he]
  unfold J
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_id_id]

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} (d : FineCodeData X CR CL)

/-- Multiplication on the two grade-zero ranges, with no multiplication scale. -/
theorem raw (I : Matrix (stringWire d (loopWord true)) A ℂ) (hi : Iᴴ * I = 1)
    (hr : I * Iᴴ = gradeZeroProj d (loopWord true)) :
    let J := (I ⊗ₖ I).submatrix (pairSplit d true) id
    pairsMul₀ d true J = loopPairCompose
      ((Iᴴ ⊗ₖ Jᴴ) * stringCross d (pairWord true) (loopWord true) * (J ⊗ₖ I))
      (centreMul₀ d true I) := by
  intro J
  have hj : Jᴴ * J = 1 := juxt_incl_iso _ hi hi
  have hc := chart_stringCross_grade d
  rw [← hr, ← juxt_incl_proj] at hc
  have hk : stringCross d (pairWord true) (loopWord true) * (J ⊗ₖ I) =
      (I ⊗ₖ J) * ((Iᴴ ⊗ₖ Jᴴ) * stringCross d (pairWord true) (loopWord true) * (J ⊗ₖ I)) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, ← hc,
      Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_assoc J, Matrix.mul_assoc I,
      hj, hi, Matrix.mul_one, Matrix.mul_one]
  rw [pairsMul₀, pairsMul_eq_compose, split_pair]
  exact restrict_pair I (pairCrossSplit d true) (loopMul d true) _ (split_cross _ I _ _ hk)

end SymPlGH.Paper.Section15Steps.ChartRegularPair
