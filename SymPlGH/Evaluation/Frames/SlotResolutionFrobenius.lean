module

public import SymPlGH.Evaluation.Frames.SlotResolutionPassage
public import SymPlGH.Evaluation.Frames.FrobeniusCompress
public import SymPlGH.Core.Physical.PhysicalRegularFrobenius

/-!
# The regular range of a code-family frame is special dagger Frobenius (Lemma 13.19)

See Lemma 13.19. For a slot resolution `R` of the frame of a
family on `sort`, the compressed product `compMulOf sort R.ι` with the compressed unit
`R.ιᴴ *ᵥ frameUnit` is special dagger Frobenius (`SlotResolution.specialDaggerFrobenius`), and its
laws hold in the entry form of the record datum (`SlotResolution.mul_assoc`, `unit_mul`, `mul_unit`,
`special`, `frobenius`).

The proof reads the coordinates in the fused frame (`J R.ι`, orthonormal coordinates of `E = Λ Q`),
projects the special dagger Frobenius structure of the fused cable product to `E` (the
projection is central) and compresses it (`specialDaggerFrobeniusMatrix_compress`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Frames.CodeFamily

open Matrix SymPlGH.CopyPartition Finset
open scoped Matrix Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k)

namespace SlotResolution

/-- The compressed unit as a column. -/
def unitCol : Matrix (Fin k) Unit ℂ := Matrix.of fun i _ => (R.ιᴴ *ᵥ F.frameUnit sort) i

/-- The composite of the sector matrix with the coordinates of the slot resolution is an isometry. -/
theorem fused_iso : (F.sectorMat sort * R.ι)ᴴ * (F.sectorMat sort * R.ι) = 1 := by
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (F.sectorMat sort),
    F.sectorMat_iso sort, Matrix.one_mul, R.iso]

/-- The range projection of the composite coordinates is the regular sort projection. -/
theorem fused_range :
    (F.sectorMat sort * R.ι) * (F.sectorMat sort * R.ι)ᴴ = F.sortProjection sort * F.fQ n := by
  have hJJ : F.sectorMat sort * (F.sectorMat sort)ᴴ = F.sortProjection sort := F.sectorMat_range sort
  have hΛQ : F.fQ n * F.sortProjection sort = F.sortProjection sort * F.fQ n :=
    F.fusedRegular_sortProjection n sort
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc R.ι, R.range, regularProjectionOn]
  change F.sectorMat sort * ((F.sectorMat sort)ᴴ * F.fQ n * F.sectorMat sort * (F.sectorMat sort)ᴴ) = _
  rw [Matrix.mul_assoc _ (F.sectorMat sort), hJJ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hJJ,
    Matrix.mul_assoc, hΛQ, ← Matrix.mul_assoc, F.sortProjection_idem]

/-- The fused frame multiplication intertwines the regular sort projection on its right input. -/
theorem fusedMul_regular_central_right :
    F.fusedMul (n + 2) * ((1 : Matrix (Fin (n + 2) → F.Pt) (Fin (n + 2) → F.Pt) ℂ) ⊗ₖ
      (F.sortProjection sort * F.fQ n)) = (F.sortProjection sort * F.fQ n) * F.fusedMul (n + 2) := by
  have hΛQ : F.fQ n * F.sortProjection sort = F.sortProjection sort * F.fQ n :=
    F.fusedRegular_sortProjection n sort
  have Eadj : (F.sortProjection sort * F.fQ n)ᴴ = F.sortProjection sort * F.fQ n := by
    rw [conjTranspose_mul, show (F.fQ n)ᴴ = F.fQ n from F.fused.regularProjection_adjoint () n,
      F.sortProjection_adjoint, hΛQ]
  have DE : ((1 : Matrix (Fin (n + 2) → F.Pt) (Fin (n + 2) → F.Pt) ℂ) ⊗ₖ (F.sortProjection sort * F.fQ n)) *
      F.fD n = F.fD n * (F.sortProjection sort * F.fQ n) := by
    rw [show (1 : Matrix (Fin (n + 2) → F.Pt) (Fin (n + 2) → F.Pt) ℂ) ⊗ₖ (F.sortProjection sort * F.fQ n) =
      ((1 : Matrix (Fin (n + 2) → F.Pt) (Fin (n + 2) → F.Pt) ℂ) ⊗ₖ F.sortProjection sort) *
        ((1 : Matrix (Fin (n + 2) → F.Pt) (Fin (n + 2) → F.Pt) ℂ) ⊗ₖ F.fQ n) by
      rw [← mul_kronecker_mul, Matrix.one_mul], Matrix.mul_assoc, F.fD_regular' n,
      ← Matrix.mul_assoc, F.fD_sector' n sort, Matrix.mul_assoc]
  have h := congrArg conjTranspose DE
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, Eadj] at h
  rw [F.fusedMul_eq_fD n, h]

/-- **The regular range is special dagger Frobenius** (Lemma 13.19), in the coordinates of `R`. -/
theorem specialDaggerFrobenius :
    SpecialDaggerFrobeniusMatrix (F.compMulOf sort R.ι) R.unitCol 1 := by
  have left := F.fusedMul_regular_central sort
  have right := fusedMul_regular_central_right (F := F) (sort := sort)
  rw [F.fusedMul_eq_fD n] at left right
  have fr := R.fused_range
  have fi := R.fused_iso
  have hcol : (F.sectorMat sort)ᴴ * physicalCableUnit (C := F.Pt) (n + 2) =
      Matrix.of fun x (_ : Unit) => F.frameUnit sort x := by
    ext x u
    have := congrFun (F.sectorMat_unit sort) x
    simpa [mulVec, dotProduct, Matrix.mul_apply, physicalCableUnit] using this
  set E := F.sortProjection sort * F.fQ n with hE
  set ιV := F.sectorMat sort * R.ι with hιV
  have hΛQ : F.fQ n * F.sortProjection sort = F.sortProjection sort * F.fQ n :=
    F.fusedRegular_sortProjection n sort
  have Eadj : Eᴴ = E := by
    rw [hE, conjTranspose_mul, show (F.fQ n)ᴴ = F.fQ n from F.fused.regularProjection_adjoint () n,
      F.sortProjection_adjoint, hΛQ]
  have Eidem : E * E = E := by
    rw [hE, Matrix.mul_assoc, ← Matrix.mul_assoc (F.fQ n), hΛQ, Matrix.mul_assoc,
      show F.fQ n * F.fQ n = F.fQ n from F.fused.regularProjection_idem () n, ← Matrix.mul_assoc,
      F.sortProjection_idem]
  have base0 := physicalCableProduct_specialDaggerFrobenius (n := n) F.fR F.fR_square F.fR_braid
    F.fR_adjoint F.fR_fix F.fR_natural F.fR_flip
  have baseE := specialDaggerFrobeniusMatrix_project _ _ E base0 Eadj Eidem left right
  have hPm : E * (E * (F.fD n)ᴴ) = E * (F.fD n)ᴴ := by rw [← Matrix.mul_assoc, Eidem]
  have hmP : E * (F.fD n)ᴴ * (E ⊗ₖ E) = E * (F.fD n)ᴴ := by
    have split : E ⊗ₖ E = (E ⊗ₖ (1 : Matrix (Fin (n + 2) → F.Pt) (Fin (n + 2) → F.Pt) ℂ)) *
        ((1 : Matrix (Fin (n + 2) → F.Pt) (Fin (n + 2) → F.Pt) ℂ) ⊗ₖ E) := by
      rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    calc E * (F.fD n)ᴴ * (E ⊗ₖ E)
        = E * ((F.fD n)ᴴ * (E ⊗ₖ (1 : Matrix (Fin (n + 2) → F.Pt) (Fin (n + 2) → F.Pt) ℂ))) *
            ((1 : Matrix (Fin (n + 2) → F.Pt) (Fin (n + 2) → F.Pt) ℂ) ⊗ₖ E) := by
          rw [split]; simp only [Matrix.mul_assoc]
      _ = E * ((F.fD n)ᴴ * ((1 : Matrix (Fin (n + 2) → F.Pt) (Fin (n + 2) → F.Pt) ℂ) ⊗ₖ E)) := by
          rw [left, ← Matrix.mul_assoc E E, Eidem]; simp only [Matrix.mul_assoc]
      _ = E * (F.fD n)ᴴ := by rw [right, ← Matrix.mul_assoc, Eidem]
  have hPη : E * (E * physicalCableUnit (C := F.Pt) (n + 2)) = E * physicalCableUnit (C := F.Pt) (n + 2) := by
    rw [← Matrix.mul_assoc, Eidem]
  have comp := specialDaggerFrobeniusMatrix_compress _ _ E baseE hPm hmP hPη ιV fi fr
  have hιE : ιVᴴ * E = ιVᴴ := by
    rw [← fr, ← Matrix.mul_assoc, fi, Matrix.one_mul]
  have hmul : ιVᴴ * (E * (F.fD n)ᴴ) * (ιV ⊗ₖ ιV) = F.compMulOf sort R.ι := by
    rw [← Matrix.mul_assoc, hιE, ← F.fusedMul_eq_fD n, ← compMul_eq_compMulOf]
    have hJι : F.sectorMat sort * ((F.sectorMat sort)ᴴ * ιV) = ιV := by
      rw [hιV, ← Matrix.mul_assoc (F.sectorMat sort)ᴴ, F.sectorMat_iso sort, Matrix.one_mul]
    have hι : (F.sectorMat sort)ᴴ * ιV = R.ι := by
      rw [hιV, ← Matrix.mul_assoc, F.sectorMat_iso sort, Matrix.one_mul]
    have := F.compMul_sectorMat sort ιV hJι
    rw [hι] at this
    rw [this, cMul]
  have hunit : ιVᴴ * (E * physicalCableUnit (C := F.Pt) (n + 2)) = R.unitCol := by
    rw [← Matrix.mul_assoc, hιE, hιV, conjTranspose_mul, Matrix.mul_assoc, hcol]
    ext i u
    simp [unitCol, Matrix.mul_apply, mulVec, dotProduct]
  rw [hmul, hunit] at comp
  exact comp

/-- The compressed multiplication of a slot resolution is associative, written entrywise. -/
theorem compMulOf_assoc (i a b c : Fin k) :
    ∑ t, F.compMulOf sort R.ι i (t, c) * F.compMulOf sort R.ι t (a, b) =
      ∑ t, F.compMulOf sort R.ι i (a, t) * F.compMulOf sort R.ι t (b, c) := by
  have h := congrFun (congrFun R.specialDaggerFrobenius.assoc i) (a, (b, c))
  simp only [Matrix.mul_apply, multiplyFirstPair, kronecker_apply, Matrix.one_apply, submatrix_apply, id_eq,
    Fintype.sum_prod_type, Equiv.prodAssoc_symm_apply, mul_ite, mul_one, mul_zero, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  rw [Finset.sum_comm] at h
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  exact h

/-- The compressed frame unit is a left unit for the compressed multiplication, written entrywise. -/
theorem compMulOf_unit_mul (i b : Fin k) :
    ∑ a, (R.ιᴴ *ᵥ F.frameUnit sort) a * F.compMulOf sort R.ι i (a, b) = if i = b then 1 else 0 := by
  have h := congrFun (congrFun R.specialDaggerFrobenius.leftUnit i) b
  simp only [Matrix.mul_apply, insertLeftUnit, kronecker_apply, Matrix.one_apply, submatrix_apply, id_eq,
    Fintype.sum_prod_type, Fintype.sum_unique, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, unitCol, of_apply] at h
  simpa only [mul_comm] using h

/-- The compressed frame unit is a right unit for the compressed multiplication, written entrywise. -/
theorem compMulOf_mul_unit (i a : Fin k) :
    ∑ b, (R.ιᴴ *ᵥ F.frameUnit sort) b * F.compMulOf sort R.ι i (a, b) = if i = a then 1 else 0 := by
  have h := congrFun (congrFun R.specialDaggerFrobenius.rightUnit i) a
  simp only [Matrix.mul_apply, insertRightUnit, kronecker_apply, Matrix.one_apply, submatrix_apply, id_eq,
    Fintype.sum_prod_type, Fintype.sum_unique, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, unitCol, of_apply] at h
  rw [Finset.sum_comm] at h
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  simpa only [mul_comm] using h

/-- The compressed multiplication satisfies the Frobenius relation with its adjoint, written
    entrywise. -/
theorem compMulOf_frobenius (i j a b : Fin k) :
    ∑ t, F.compMulOf sort R.ι i (a, t) * (F.compMulOf sort R.ι)ᴴ (t, j) b =
      ∑ t, (F.compMulOf sort R.ι)ᴴ (i, j) t * F.compMulOf sort R.ι t (a, b) := by
  have h := congrFun (congrFun R.specialDaggerFrobenius.frobenius (i, j)) (a, b)
  simp only [Matrix.mul_apply, multiplyFirstPair, kronecker_apply, Matrix.one_apply, submatrix_apply, id_eq,
    conjTranspose_apply, Fintype.sum_prod_type, Equiv.prodAssoc_symm_apply, mul_ite, mul_one,
    mul_zero, ite_mul, one_mul, zero_mul, star_one, star_zero, apply_ite star, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  rw [Finset.sum_comm] at h
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  simp only [conjTranspose_apply]
  exact h.symm

end SlotResolution

end SymPlGH.Evaluation.Frames.CodeFamily
