module

public import SymPlGH.Problem.Masked.MaskedHadamardChargedBlock
public import SymPlGH.Core.HadamardClassReaderVacuum

/-!
# Normalized indicators of the physical mask classes

The class incidence matrix uses the same colour numbering as
the actual projector. Compressing a balanced partial map by
it gives exactly the charged block, including its scalar.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.MaskedHadamardClassNumbering

open Matrix SymPlGH.CopyPartition
open scoped Classical Matrix BigOperators

variable {I : Type} [Fintype I] [DecidableEq I]
  {H : Matrix I I ℂ} {S : Finset I} (C : MaskedHadamardClassNumbering H S)

abbrev MaskedClassInclusion.D := Fin (Fintype.card I / S.card)
open MaskedClassInclusion

def swappedColumn : I ≃ S × D (I := I) (S := S) :=
  C.column.trans (Equiv.prodComm _ _)

/-- The column of a class is its normalized indicator in the
original right shore. -/
def classInclusion : Matrix I (D (I := I) (S := S)) ℂ :=
  hadamardClassIncidence.submatrix C.swappedColumn (Equiv.refl _)

/-- The normalized class inclusion has entry the Hadamard class scale at `(i, d)` when `d` is the
    class of `i`, and zero otherwise. -/
theorem classInclusion_apply (i : I) (d : D (I := I) (S := S)) :
    C.classInclusion i d = if (C.column i).1 = d then hadamardClassScale S else 0 := rfl

/-- The normalized class inclusion is an isometry. -/
theorem classInclusion_isometry : C.classInclusionᴴ * C.classInclusion = 1 := by
  let _ : Nonempty S := ⟨C.anchor⟩
  unfold classInclusion
  rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,hadamardClassIncidence_isometry,
    Matrix.submatrix_one_equiv]

/-- Insert a class matrix into the original carrier on both
sides, with the normalization of the two class indicators. -/
theorem classInclusion_expand (B : Matrix (D (I := I) (S := S)) (D (I := I) (S := S)) ℂ) :
    C.classInclusion * B * C.classInclusionᴴ =
      (S.card : ℂ)⁻¹ • B.submatrix (fun i => (C.column i).1) (fun i => (C.column i).1) := by
  let J := C.classInclusion
  let s := hadamardClassScale S
  have side (i : I) (e : D (I := I) (S := S)) : (J * B) i e = s * B (C.column i).1 e := by
    rw [Matrix.mul_apply]
    simp only [J,C.classInclusion_apply,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true,s]
  have adjoint (j : I) (e : D (I := I) (S := S)) : Jᴴ e j =
      if (C.column j).1 = e then s else 0 := by
    rw [Matrix.conjTranspose_apply]
    change star (C.classInclusion j e) = _
    rw [C.classInclusion_apply]
    split <;> simp [s,hadamardClassScale_adjoint]
  ext i j
  change (J * B * Jᴴ) i j = (S.card : ℂ)⁻¹ * B (C.column i).1 (C.column j).1
  rw [Matrix.mul_apply]
  simp only [side,adjoint,mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  calc
    _ = (s * s) * B (C.column i).1 (C.column j).1 := by ring
    _ = _ := by
      dsimp only [s]
      rw [hadamardClassScale_mul_self,Fintype.card_coe]

/-- The actual class mean is exactly the projection onto this
basis of uniform class vectors. -/
theorem classInclusion_range : C.classInclusion * C.classInclusionᴴ = balancedClassMean H S := by
  calc
    _ = C.classInclusion * (1 : Matrix (D (I := I) (S := S)) (D (I := I) (S := S)) ℂ) * C.classInclusionᴴ := by rw [Matrix.mul_one]
    _ = _ := by
      rw [C.classInclusion_expand]
      ext i j
      rw [C.projection]
      simp [Matrix.one_apply,mul_ite]

/-- The chosen class point is the original mask, with the
normalization dictated by its class size. -/
theorem classInclusion_point (i : I) :
    C.classInclusion i C.referenceClass = if i ∈ S then hadamardClassScale S else 0 := by
  simp only [classInclusion_apply,C.maskClass]

/-- In the normalized class basis, the partial map is the
same charged block as the physical four-port rectangle. -/
theorem compress_balancedPartialMap
    (F : MaskedDoubleHadamardForm C) (hadamard : H.IsHadamard) (a b : I) :
    C.classInclusionᴴ * balancedPartialMap H S a b * C.classInclusion =
      Matrix.of (fun i j => doubleHadamardChargedBlock F.rowFactor F.columnFactor i j
        (C.column a) (C.column b)) := by
  let J := C.classInclusion
  let B := Matrix.of (fun i j => doubleHadamardChargedBlock F.rowFactor F.columnFactor i j
        (C.column a) (C.column b))
  have pullback : J * B * Jᴴ = balancedPartialMap H S a b := by
    rw [C.classInclusion_expand]
    ext i j
    change (S.card : ℂ)⁻¹ * doubleHadamardChargedBlock F.rowFactor F.columnFactor
        (C.column i).1 (C.column j).1 (C.column a) (C.column b) =
      (S.card : ℂ)⁻¹ * maskedCorrelation H S a b i j
    rw [F.maskedCorrelation_eq_chargedBlock hadamard]
  change Jᴴ * balancedPartialMap H S a b * J = B
  rw [← pullback]
  calc
    _ = (Jᴴ * J) * B * (Jᴴ * J) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [C.classInclusion_isometry,Matrix.one_mul,Matrix.mul_one]

end SymPlGH.TwoSorted.MaskedHadamardClassNumbering
