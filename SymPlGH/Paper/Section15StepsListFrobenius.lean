module

public import SymPlGH.Evaluation.Frames.SlotImages
public import SymPlGH.Evaluation.Frames.FrobeniusCompress
public import SymPlGH.Core.Physical.PhysicalRegularFrobenius
public import SymPlGH.Core.ProjectedFrobeniusTensor

/-!
# The list algebra is special dagger Frobenius

The list algebra of Section 15.11, the frame of a code family on the slots `sort`, with the frame
product `F.frameMul sort` and the constant unit, is a special dagger Frobenius algebra: the frame
product is the fused cable product of the family on the sector of `sort`
(`CodeFamily.frameMul_eq_sectorMat`), the fused product is special dagger Frobenius, the sector
projection is central for it, and compression to the sector keeps the laws. In particular
`m^* m = (m ⊗ 1)(1 ⊗ m^*)` (the Frobenius law).

* `listUnitCol`: the unit of the list algebra as a column.
* `list_specialDaggerFrobenius`: the laws, for lists with at least two numbers.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
open scoped Matrix Kronecker

section Compress

/-! The compression of a supported special dagger Frobenius product to orthonormal coordinates
indexed by any finite type. -/

variable {X : Type} [Fintype X] [DecidableEq X] {Kc : Type} [Fintype Kc] [DecidableEq Kc]

theorem kronecker_mul_insertLeftUnit' (A : Matrix X Kc ℂ) (v : Matrix Kc Unit ℂ) :
    (A ⊗ₖ A) * insertLeftUnit v = insertLeftUnit (A * v) * A := by
  ext ⟨p, q⟩ b
  simp [insertLeftUnit, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem kronecker_mul_insertRightUnit' (A : Matrix X Kc ℂ) (v : Matrix Kc Unit ℂ) :
    (A ⊗ₖ A) * insertRightUnit v = insertRightUnit (A * v) * A := by
  ext ⟨p, q⟩ b
  simp [insertRightUnit, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem multiplyFirstPair_compress' (m : Matrix X (X × X) ℂ) (ι : Matrix X Kc ℂ)
    (iso : ιᴴ * ι = 1) :
    multiplyFirstPair (ιᴴ * m * (ι ⊗ₖ ι)) = (ιᴴ ⊗ₖ ιᴴ) * multiplyFirstPair m * (ι ⊗ₖ (ι ⊗ₖ ι)) := by
  ext ⟨i, j⟩ ⟨a, b, d⟩
  have hiso : ∀ j d, ∑ q, star (ι q j) * ι q d = if j = d then 1 else 0 := by
    intro j d
    have := congrFun (congrFun iso j) d
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  simp [multiplyFirstPair, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type, Finset.sum_mul,
    Finset.mul_sum]
  rw [show ∀ S : ℂ, (if j = d then S else 0) = (∑ q, star (ι q j) * ι q d) * S by
    intro S; rw [hiso]; split_ifs <;> simp]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x1 _ => ?_
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun x3 _ => ?_
  simp only [Complex.star_def]
  ring

/-- **A supported special dagger Frobenius product compresses to orthonormal coordinates.** -/
theorem specialDaggerFrobeniusMatrix_compress' (m : Matrix X (X × X) ℂ) (η : Matrix X Unit ℂ)
    (P : Matrix X X ℂ) (base : SpecialDaggerFrobeniusMatrix m η P) (hPm : P * m = m)
    (hmP : m * (P ⊗ₖ P) = m) (hPη : P * η = η) (ι : Matrix X Kc ℂ) (iso : ιᴴ * ι = 1)
    (range : ι * ιᴴ = P) :
    SpecialDaggerFrobeniusMatrix (ιᴴ * m * (ι ⊗ₖ ι)) (ιᴴ * η) 1 := by
  have hPP : (ι ⊗ₖ ι) * (ιᴴ ⊗ₖ ιᴴ) = P ⊗ₖ P := by rw [← mul_kronecker_mul, range]
  have hmPP : m * ((ι ⊗ₖ ι) * (ιᴴ ⊗ₖ ιᴴ)) = m := by rw [hPP, hmP]
  have hιP : ιᴴ * P = ιᴴ := by rw [← range, ← Matrix.mul_assoc, iso, Matrix.one_mul]
  have hPι : P * ι = ι := by rw [← range, Matrix.mul_assoc, iso, Matrix.mul_one]
  have hmadj : mᴴ * P = mᴴ := by
    have := congrArg conjTranspose hPm
    rwa [conjTranspose_mul, show Pᴴ = P by rw [← range, conjTranspose_mul, conjTranspose_conjTranspose]]
      at this
  constructor
  · rw [Matrix.mul_assoc (ιᴴ * m), kronecker_mul_insertLeftUnit', ← Matrix.mul_assoc ι, range, hPη,
      ← Matrix.mul_assoc, Matrix.mul_assoc ιᴴ, base.leftUnit, hιP, iso]
  · rw [Matrix.mul_assoc (ιᴴ * m), kronecker_mul_insertRightUnit', ← Matrix.mul_assoc ι, range, hPη,
      ← Matrix.mul_assoc, Matrix.mul_assoc ιᴴ, base.rightUnit, hιP, iso]
  · calc ιᴴ * m * (ι ⊗ₖ ι) * multiplyFirstPair (ιᴴ * m * (ι ⊗ₖ ι))
        = ιᴴ * (m * ((ι ⊗ₖ ι) * (ιᴴ ⊗ₖ ιᴴ))) * multiplyFirstPair m * (ι ⊗ₖ (ι ⊗ₖ ι)) := by
          rw [multiplyFirstPair_compress' m ι iso]; simp only [Matrix.mul_assoc]
      _ = ιᴴ * (m * multiplyFirstPair m) * (ι ⊗ₖ (ι ⊗ₖ ι)) := by
          rw [hmPP]; simp only [Matrix.mul_assoc]
      _ = ιᴴ * (m * ((1 : Matrix X X ℂ) ⊗ₖ m)) * (ι ⊗ₖ (ι ⊗ₖ ι)) := by rw [base.assoc]
      _ = ιᴴ * m * (ι ⊗ₖ ι) * ((1 : Matrix Kc Kc ℂ) ⊗ₖ (ιᴴ * m * (ι ⊗ₖ ι))) := by
          rw [Matrix.mul_assoc (ιᴴ * m) (ι ⊗ₖ ι), ← mul_kronecker_mul,
            Matrix.mul_one, show ι * (ιᴴ * m * (ι ⊗ₖ ι)) = m * (ι ⊗ₖ ι) by
              rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, range, hPm],
            show ι ⊗ₖ (m * (ι ⊗ₖ ι)) = ((1 : Matrix X X ℂ) ⊗ₖ m) * (ι ⊗ₖ (ι ⊗ₖ ι)) by
              rw [← mul_kronecker_mul, Matrix.one_mul]]
          simp only [Matrix.mul_assoc]
  · rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_kronecker]
    calc ιᴴ * m * (ι ⊗ₖ ι) * ((ιᴴ ⊗ₖ ιᴴ) * (mᴴ * ιᴴᴴ))
        = ιᴴ * (m * ((ι ⊗ₖ ι) * (ιᴴ ⊗ₖ ιᴴ))) * mᴴ * ι := by
          rw [conjTranspose_conjTranspose]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hmPP, Matrix.mul_assoc ιᴴ, base.special, hιP, iso]
  · have hPadj : Pᴴ = P := by rw [← range, conjTranspose_mul, conjTranspose_conjTranspose]
    have hPPm : (P ⊗ₖ P) * mᴴ = mᴴ := by
      have := congrArg conjTranspose hmP
      rwa [conjTranspose_mul, conjTranspose_kronecker, hPadj] at this
    calc (ιᴴ * m * (ι ⊗ₖ ι))ᴴ * (ιᴴ * m * (ι ⊗ₖ ι))
        = (ιᴴ ⊗ₖ ιᴴ) * ((mᴴ * P) * m) * (ι ⊗ₖ ι) := by
          rw [← range]
          simp only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_conjTranspose,
            Matrix.mul_assoc]
      _ = (ιᴴ ⊗ₖ ιᴴ) * (multiplyFirstPair m * ((1 : Matrix X X ℂ) ⊗ₖ mᴴ)) * (ι ⊗ₖ ι) := by
          rw [hmadj, base.frobenius, conjTranspose_kronecker, conjTranspose_one]
      _ = multiplyFirstPair (ιᴴ * m * (ι ⊗ₖ ι)) * ((1 : Matrix Kc Kc ℂ) ⊗ₖ (ιᴴ * m * (ι ⊗ₖ ι)))ᴴ := by
          have hc : (ι ⊗ₖ ι) * (ιᴴ * m * (ι ⊗ₖ ι))ᴴ = mᴴ * ι := by
            rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
              conjTranspose_kronecker, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hPP, hPPm]
          rw [multiplyFirstPair_compress' m ι iso, conjTranspose_kronecker, conjTranspose_one,
            Matrix.mul_assoc _ (ι ⊗ₖ (ι ⊗ₖ ι)), ← mul_kronecker_mul, Matrix.mul_one, hc,
            show ι ⊗ₖ (mᴴ * ι) = ((1 : Matrix X X ℂ) ⊗ₖ mᴴ) * (ι ⊗ₖ ι) by
              rw [← mul_kronecker_mul, Matrix.one_mul]]
          simp only [Matrix.mul_assoc]


end Compress

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ) {n : ℕ} (sort : Fin (n + 2) → σ)

/-- The unit of the list algebra as a column. -/
def listUnitCol : Matrix (F.Tup sort) Unit ℂ := Matrix.of fun x _ => F.frameUnit sort x

/-- **The list algebra is special dagger Frobenius**: unital, associative, `m m^* = 1`, and the
Frobenius law `m^* m = (m ⊗ 1)(1 ⊗ m^*)`. -/
theorem list_specialDaggerFrobenius :
    SpecialDaggerFrobeniusMatrix (F.frameMul sort) (listUnitCol F sort) 1 := by
  set Λ := F.sortProjection sort
  have base := physicalCableProduct_specialDaggerFrobenius (n := n) F.fR F.fR_square F.fR_braid
    F.fR_adjoint F.fR_fix F.fR_natural F.fR_flip
  have hΛadj : Λᴴ = Λ := F.sortProjection_adjoint sort
  have hΛidem : Λ * Λ = Λ := F.sortProjection_idem sort
  have tens : (F.fD n)ᴴ * (Λ ⊗ₖ Λ) = Λ * (F.fD n)ᴴ := by
    rw [← F.fusedMul_eq_fD n]
    exact F.fusedMul_kronecker_sector sort
  have proj := specialDaggerFrobeniusMatrix_project_tensor _ _ Λ base hΛadj hΛidem tens
  have hPm : Λ * (Λ * (F.fD n)ᴴ * (Λ ⊗ₖ Λ)) = Λ * (F.fD n)ᴴ * (Λ ⊗ₖ Λ) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hΛidem]
  have hmP : Λ * (F.fD n)ᴴ * (Λ ⊗ₖ Λ) * (Λ ⊗ₖ Λ) = Λ * (F.fD n)ᴴ * (Λ ⊗ₖ Λ) := by
    rw [Matrix.mul_assoc, ← mul_kronecker_mul, hΛidem]
  have hPη : Λ * (Λ * physicalCableUnit (C := F.Pt) (n + 2)) = Λ * physicalCableUnit (C := F.Pt) (n + 2) := by
    rw [← Matrix.mul_assoc, hΛidem]
  have hR : F.sectorMat sort * (F.sectorMat sort)ᴴ = Λ := F.sectorMat_range sort
  have comp := specialDaggerFrobeniusMatrix_compress' _ _ Λ proj hPm hmP hPη (F.sectorMat sort)
    (F.sectorMat_iso sort) hR
  have hιΛ : (F.sectorMat sort)ᴴ * Λ = (F.sectorMat sort)ᴴ := by
    rw [← hR, ← Matrix.mul_assoc, F.sectorMat_iso sort, Matrix.one_mul]
  have hΛι : Λ * F.sectorMat sort = F.sectorMat sort := by
    rw [← hR, Matrix.mul_assoc, F.sectorMat_iso sort, Matrix.mul_one]
  have hmul : (F.sectorMat sort)ᴴ * (Λ * (F.fD n)ᴴ * (Λ ⊗ₖ Λ)) * (F.sectorMat sort ⊗ₖ F.sectorMat sort) =
      F.frameMul sort := by
    rw [F.frameMul_eq_sectorMat sort, ← F.fusedMul_eq_fD n]
    simp only [Matrix.mul_assoc]
    rw [← mul_kronecker_mul, hΛι, ← Matrix.mul_assoc _ Λ, hιΛ]
  have hunit : (F.sectorMat sort)ᴴ * (Λ * physicalCableUnit (C := F.Pt) (n + 2)) = listUnitCol F sort := by
    rw [← Matrix.mul_assoc, hιΛ]
    ext x u
    have := congrFun (F.sectorMat_unit sort) x
    simpa [listUnitCol, Matrix.mulVec, dotProduct, Matrix.mul_apply, physicalCableUnit] using this
  rw [hmul, hunit] at comp
  exact comp

/-- **The Frobenius law of the list algebra in coordinates**:
`∑_b m(x′, (x, b)) conj m(y, (b, y′)) = ∑_c conj m(c, (x′, y′)) m(c, (x, y))`. -/
theorem list_frobenius_apply (x' y' x y : F.Tup sort) :
    ∑ b, F.frameMul sort x' (x, b) * star (F.frameMul sort y (b, y')) =
      ∑ c, star (F.frameMul sort c (x', y')) * F.frameMul sort c (x, y) := by
  have h := congrFun (congrFun (list_specialDaggerFrobenius F sort).frobenius (x', y')) (x, y)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, multiplyFirstPair, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, id, Equiv.prodAssoc_symm_apply,
    star_mul', apply_ite star, star_one, star_zero, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero] at h
  rw [← h]

end SymPlGH.Paper.Section15Steps
