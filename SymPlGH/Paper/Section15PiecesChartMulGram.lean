module

public import SymPlGH.Paper.Section15PiecesChartPairClosed
public import SymPlGH.Paper.Section15LoopsEndCutForm

/-!
# The Gram of the ordinary chart product

The crossing carries the grade-zero projection on all three of its factors
to the corresponding projection in the output order. After regrouping the
four factors, the Gram therefore reduces to the two loop Grams.
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Fine
open scoped Kronecker Matrix

variable {W K : Type} [Fintype W] [DecidableEq W] [Fintype K] [DecidableEq K]

omit [DecidableEq K] [DecidableEq W] in
private theorem chart_split_cross_gram (P : Matrix W W ℂ) (e : K ≃ W × W)
    (C : Matrix (W × K) (K × W) ℂ)
    (hc : C * ((P ⊗ₖ P).submatrix e e ⊗ₖ P) * Cᴴ = P ⊗ₖ (P ⊗ₖ P).submatrix e e) :
    let R := C.submatrix (Equiv.prodCongr (Equiv.refl _) e.symm) (Equiv.prodCongr e.symm (Equiv.refl _))
    R * ((P ⊗ₖ P) ⊗ₖ P) * Rᴴ = P ⊗ₖ (P ⊗ₖ P) := by
  let I := Equiv.prodCongr e.symm (Equiv.refl W)
  let O := Equiv.prodCongr (Equiv.refl W) e.symm
  have hi : (P ⊗ₖ P) ⊗ₖ P = ((P ⊗ₖ P).submatrix e e ⊗ₖ P).submatrix I I := by
    ext i j
    simp [Matrix.kroneckerMap_apply, I]
  change C.submatrix O I * _ * (C.submatrix O I)ᴴ = _
  rw [hi, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, hc]
  ext i j
  simp [Matrix.kroneckerMap_apply, O]

private theorem chart_pair_compose_gram (P : Matrix W W ℂ) (a : ℂ)
    (C : Matrix (W × (W × W)) ((W × W) × W) ℂ) (m : Matrix W (W × W) ℂ)
    (hc : C * ((P ⊗ₖ P) ⊗ₖ P) * Cᴴ = P ⊗ₖ (P ⊗ₖ P))
    (hm : m * (P ⊗ₖ P) * mᴴ = a • P) :
    loopPairCompose C m * ((P ⊗ₖ P) ⊗ₖ (P ⊗ₖ P)) * (loopPairCompose C m)ᴴ =
      (a ^ 2) • (P ⊗ₖ P) := by
  let Q := (P ⊗ₖ P) ⊗ₖ (P ⊗ₖ P)
  let R := (C ⊗ₖ (1 : Matrix W W ℂ)).submatrix (pairRegroupOut W) (pairRegroupIn W)
  have ht : R * Q * Rᴴ = Q := by
    unfold R Q
    conv_lhs => rw [← kron4_regroupIn P, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
      Matrix.submatrix_mul_equiv, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, hc]
    exact kron4_regroupOut P
  rw [loopPairCompose_eq]
  change (m ⊗ₖ m) * R * Q * ((m ⊗ₖ m) * R)ᴴ = _
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc _ R Q, ← Matrix.mul_assoc _ Rᴴ,
    Matrix.mul_assoc _ (R * Q) Rᴴ, ht]
  unfold Q
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    hm, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, pow_two]

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette Hc S T} {CR : MaskedHadamardClassNumbering Hc S}
  {CL : MaskedHadamardClassNumbering Hcᵀ T} (d : FineCodeData X CR CL)

/-- The product of pairs, cut on both inputs by the juxtaposed projection,
has output Gram `|Γ|⁻²` times that projection. -/
theorem chart_pairsMul_gram :
    let P := gradeZeroProj d (loopWord true)
    let D := (P ⊗ₖ P).submatrix (pairSplit d true) (pairSplit d true)
    pairsMul d true * (D ⊗ₖ D) * (pairsMul d true)ᴴ = ((loopScale d true : ℂ) ^ 2) • D := by
  let P := gradeZeroProj d (loopWord true)
  let e := pairSplit d true
  let C := stringCross d (pairWord true) (loopWord true)
  have hu : C * Cᴴ = 1 := ((stringWireA d (loopWord true)).string_unitary (pairWord true)).2
  have hc : C * ((P ⊗ₖ P).submatrix e e ⊗ₖ P) * Cᴴ = P ⊗ₖ (P ⊗ₖ P).submatrix e e := by
    rw [show C * ((P ⊗ₖ P).submatrix e e ⊗ₖ P) = (P ⊗ₖ (P ⊗ₖ P).submatrix e e) * C
      from chart_stringCross_grade d, Matrix.mul_assoc, hu, Matrix.mul_one]
  have hm : loopMul d true * (P ⊗ₖ P) * (loopMul d true)ᴴ = (loopScale d true : ℂ) • P := by
    rw [loopScale_eq]
    exact loopMul_gram d true
  have hg := chart_pair_compose_gram P _ (pairCrossSplit d true) (loopMul d true)
    (chart_split_cross_gram P e C hc) hm
  have hh : (P ⊗ₖ P).submatrix e e ⊗ₖ (P ⊗ₖ P).submatrix e e =
      ((P ⊗ₖ P) ⊗ₖ (P ⊗ₖ P)).submatrix (Equiv.prodCongr e e) (Equiv.prodCongr e e) := rfl
  dsimp only
  rw [pairsMul_eq_compose, hh, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv, hg]
  rfl

/-- The ordinary chart product on any isometric coordinates of the two
grade-zero factors has Gram `|Γ|⁻²` times the identity. -/
theorem chart_pairsMul₀_gram {ι : Matrix (stringWire d (pairWord true)) K ℂ} (hι : ιᴴ * ι = 1)
    (hp : ι * ιᴴ = (gradeZeroProj d (loopWord true) ⊗ₖ gradeZeroProj d (loopWord true)).submatrix
      (pairSplit d true) (pairSplit d true)) :
    pairsMul₀ d true ι * (pairsMul₀ d true ι)ᴴ = ((loopScale d true : ℂ) ^ 2) • 1 := by
  have hg := chart_pairsMul_gram d
  dsimp only at hg
  rw [← hp] at hg
  rw [pairsMul₀, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_kronecker]
  calc _ = ιᴴ * (pairsMul d true * ((ι * ιᴴ) ⊗ₖ (ι * ιᴴ)) * (pairsMul d true)ᴴ) * ι := by
          rw [Matrix.mul_kronecker_mul]
          simp only [Matrix.mul_assoc]
    _ = _ := by rw [hg, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, hι, Matrix.one_mul, hι]

end SymPlGH.Paper.Section15Steps
