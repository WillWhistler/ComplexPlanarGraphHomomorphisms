module

public import SymPlGH.Paper.Section15PiecesChartLoop
public import SymPlGH.Paper.Section15PiecesChartCrossRange
public import SymPlGH.Paper.Section15LoopsSwapPairs

/-!
# Closure of the product on the two grade-zero factors
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.Section15Steps

open Matrix
open scoped Classical
open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Fine
open scoped Kronecker Matrix

variable {W K : Type} [Fintype W] [DecidableEq W] [Fintype K] [DecidableEq K]

private theorem chart_pair_closed (P : Matrix W W ℂ)
    (C : Matrix (W × (W × W)) ((W × W) × W) ℂ) (m : Matrix W (W × W) ℂ)
    (hc : C * ((P ⊗ₖ P) ⊗ₖ P) = (P ⊗ₖ (P ⊗ₖ P)) * C)
    (hm : P * (m * (P ⊗ₖ P)) = m * (P ⊗ₖ P)) :
    (P ⊗ₖ P) * (loopPairCompose C m * ((P ⊗ₖ P) ⊗ₖ (P ⊗ₖ P))) =
      loopPairCompose C m * ((P ⊗ₖ P) ⊗ₖ (P ⊗ₖ P)) := by
  let Q := (P ⊗ₖ P) ⊗ₖ (P ⊗ₖ P)
  let R := (C ⊗ₖ (1 : Matrix W W ℂ)).submatrix (pairRegroupOut W) (pairRegroupIn W)
  have ht : R * Q = Q * R := by
    unfold R Q
    conv_lhs => rw [← kron4_regroupIn P, Matrix.submatrix_mul_equiv,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, hc]
    conv_rhs => rw [← kron4_regroupOut P, Matrix.submatrix_mul_equiv,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have hs : (P ⊗ₖ P) * ((m ⊗ₖ m) * Q) = (m ⊗ₖ m) * Q := by
    unfold Q
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hm]
  rw [loopPairCompose_eq]
  change (P ⊗ₖ P) * ((m ⊗ₖ m) * R * Q) = (m ⊗ₖ m) * R * Q
  rw [Matrix.mul_assoc _ R Q, ht, ← Matrix.mul_assoc _ Q R, ← Matrix.mul_assoc, hs]

omit [DecidableEq W] [DecidableEq K] in
private theorem chart_cross_split (P : Matrix W W ℂ) (e : K ≃ W × W)
    (C : Matrix (W × K) (K × W) ℂ)
    (hc : C * ((P ⊗ₖ P).submatrix e e ⊗ₖ P) = (P ⊗ₖ (P ⊗ₖ P).submatrix e e) * C) :
    let R := C.submatrix (Equiv.prodCongr (Equiv.refl _) e.symm) (Equiv.prodCongr e.symm (Equiv.refl _))
    R * ((P ⊗ₖ P) ⊗ₖ P) = (P ⊗ₖ (P ⊗ₖ P)) * R := by
  let I := Equiv.prodCongr e.symm (Equiv.refl W)
  let O := Equiv.prodCongr (Equiv.refl W) e.symm
  have hi : (P ⊗ₖ P) ⊗ₖ P = ((P ⊗ₖ P).submatrix e e ⊗ₖ P).submatrix I I := by
    ext i j
    simp [Matrix.kroneckerMap_apply, I]
  have ho : P ⊗ₖ (P ⊗ₖ P) = (P ⊗ₖ (P ⊗ₖ P).submatrix e e).submatrix O O := by
    ext i j
    simp [Matrix.kroneckerMap_apply, O]
  change C.submatrix O I * _ = _ * C.submatrix O I
  rw [hi, ho, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, hc]

omit [DecidableEq K] in
private theorem chart_pair_sub_closed (P : Matrix W W ℂ) (e : K ≃ W × W)
    (C : Matrix (W × K) (K × W) ℂ) (m : Matrix W (W × W) ℂ)
    (hc : C * ((P ⊗ₖ P).submatrix e e ⊗ₖ P) = (P ⊗ₖ (P ⊗ₖ P).submatrix e e) * C)
    (hm : P * (m * (P ⊗ₖ P)) = m * (P ⊗ₖ P)) :
    let R := C.submatrix (Equiv.prodCongr (Equiv.refl _) e.symm) (Equiv.prodCongr e.symm (Equiv.refl _))
    let M := (loopPairCompose R m).submatrix e (Equiv.prodCongr e e)
    let D := (P ⊗ₖ P).submatrix e e
    D * (M * (D ⊗ₖ D)) = M * (D ⊗ₖ D) := by
  dsimp only
  have h := chart_pair_closed P _ m (chart_cross_split P e C hc) hm
  have hh : (P ⊗ₖ P).submatrix e e ⊗ₖ (P ⊗ₖ P).submatrix e e =
      ((P ⊗ₖ P) ⊗ₖ (P ⊗ₖ P)).submatrix (Equiv.prodCongr e e) (Equiv.prodCongr e e) := rfl
  rw [hh, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, h]

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette Hc S T} {CR : MaskedHadamardClassNumbering Hc S}
  {CL : MaskedHadamardClassNumbering Hcᵀ T} (d : FineCodeData X CR CL)

/-- The product of pairs preserves the tensor square of the grade-zero algebra. -/
theorem chart_pairsMul_closed :
    let P := gradeZeroProj d (loopWord true)
    let D := (P ⊗ₖ P).submatrix (pairSplit d true) (pairSplit d true)
    D * (pairsMul d true * (D ⊗ₖ D)) = pairsMul d true * (D ⊗ₖ D) := by
  rw [pairsMul_eq_compose]
  exact chart_pair_sub_closed _ (pairSplit d true) (stringCross d (pairWord true) (loopWord true))
    (loopMul d true) (chart_stringCross_grade d) (chart_loopMul_closed d)

/-- Compression to any isometry with the two grade-zero factors as its range. -/
theorem chart_pairsMul_iota {ι : Matrix (stringWire d (pairWord true)) K ℂ} (hi : ιᴴ * ι = 1)
    (hp : ι * ιᴴ = (gradeZeroProj d (loopWord true) ⊗ₖ gradeZeroProj d (loopWord true)).submatrix
      (pairSplit d true) (pairSplit d true)) :
    pairsMul d true * (ι ⊗ₖ ι) = ι * pairsMul₀ d true ι := by
  have hx := chart_pairsMul_closed d
  dsimp only at hx
  rw [← hp] at hx
  have h : ((ι * ιᴴ) ⊗ₖ (ι * ιᴴ)) * (ι ⊗ₖ ι) = ι ⊗ₖ ι := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_assoc, hi, Matrix.mul_one]
  have hz := congrArg (· * (ι ⊗ₖ ι)) hx
  simp only [Matrix.mul_assoc, h] at hz
  simpa only [pairsMul₀, Matrix.mul_assoc] using hz.symm

end SymPlGH.Paper.Section15Steps

