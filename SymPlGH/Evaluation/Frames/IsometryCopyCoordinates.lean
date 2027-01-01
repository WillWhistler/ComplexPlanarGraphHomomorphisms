module

public import SymPlGH.Evaluation.Frames.CodeOpeningCoordinates
public import SymPlGH.Evaluation.Structural.CodeInput
public import SymPlGH.Evaluation.Structural.ReaderLaws

/-!
# Copy coordinates of a code given by an orthonormal copied basis

See Theorem 17.5 (`e_a := vec P_a / √d` is an orthonormal basis of `K = vec D`), Lemma 17.6 (in
coordinates `μ_K(e_a ⊗ e_b) = [a = b] e_a` and `η_K = ∑ e_a`) and Lemma 13.19 (the copy basis of a code).

When the code of the first opening is given by an isometry `U : ℂ^ι → C` with `P_K = U U^*`,
`μ_K = U Δ^* (U^* ⊗ U^*)` and `η_K = U η`, the columns of `U` are a copyable orthonormal basis of `K`
(`CopyCoordinates.ofIsometry`), numbered by an enumeration of `ι`. For the code of the atoms
Theorem 17.5 the columns are `vec P_a / √d` (`atomCopyCoordinates`), and the normalized reader reads
the basis vector of the atom `a` as the atom `P_a` (`atomCopyCoordinates_reader`, Theorem 13.16).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames

open Matrix SymPlGH.CopyPartition SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix
open SymPlGH.Evaluation.Structural
open scoped Matrix Kronecker

namespace CodeOpeningCoordinates

namespace CopyCoordinates

variable {F : Alphabet Unit} {T : Passage F} (Kin : CodeOpeningInput T)
  {ι : Type} [Fintype ι] [DecidableEq ι] (U : Matrix (Index F.dim pair) ι ℂ)

/-- The column of `U` at the point numbered `j`. -/
def isoCol (j : Fin (Fintype.card ι)) : Matrix (Index F.dim pair) Unit ℂ :=
  Matrix.of fun p _ => U p ((Fintype.equivFin ι).symm j)

/-- The `j`th column of the isometry `U` is `U` applied to the corresponding basis vector. -/
theorem isoCol_eq (j : Fin (Fintype.card ι)) :
    isoCol U j = U * Matrix.single ((Fintype.equivFin ι).symm j) () (1 : ℂ) := by
  ext p u
  simp [isoCol, Matrix.mul_apply, Matrix.single_apply]

variable {U} (iso : Uᴴ * U = 1)
  (hcode : Kin.code = U * Uᴴ) (hmul : Kin.mul = basisMul U) (hunit : Kin.unit = basisUnit U)

include iso in
/-- The columns of the isometry `U` are orthonormal. -/
theorem isoCol_orth (a b : Fin (Fintype.card ι)) :
    ((isoCol U a)ᴴ * isoCol U b) () () = if a = b then 1 else 0 := by
  rw [isoCol_eq, isoCol_eq, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, iso,
    Matrix.one_mul]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply]
  by_cases h : a = b
  · subst h; simp
  · have : (Fintype.equivFin ι).symm a ≠ (Fintype.equivFin ι).symm b :=
      fun e => h ((Fintype.equivFin ι).symm.injective e)
    simp [h, this]

include iso hmul in
/-- The columns of `U` are orthogonal idempotents for the code multiplication. -/
theorem isoCol_prod (a b : Fin (Fintype.card ι)) :
    Kin.mul * columnTensor (isoCol U a) (isoCol U b) = if a = b then isoCol U a else 0 := by
  rw [hmul, basisMul, isoCol_eq, isoCol_eq, Matrix.mul_assoc, kronecker_mul_columnTensor,
    ← Matrix.mul_assoc Uᴴ, ← Matrix.mul_assoc Uᴴ, iso, Matrix.one_mul, Matrix.one_mul]
  have hc : columnTensor (Matrix.single ((Fintype.equivFin ι).symm a) () (1 : ℂ))
      (Matrix.single ((Fintype.equivFin ι).symm b) () (1 : ℂ)) =
      Matrix.single ((Fintype.equivFin ι).symm a, (Fintype.equivFin ι).symm b) () 1 := by
    ext ⟨x, y⟩ u
    by_cases hx : (Fintype.equivFin ι).symm a = x <;> by_cases hy : (Fintype.equivFin ι).symm b = y <;>
      simp [hx, hy]
  rw [hc]
  by_cases h : a = b
  · subst h
    simp only [↓reduceIte]
    rw [Matrix.mul_assoc]
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
    ext x u
    simp [copyMatrix, Matrix.mul_apply, Matrix.single_apply, Matrix.conjTranspose_apply]
  · have hne : (Fintype.equivFin ι).symm a ≠ (Fintype.equivFin ι).symm b :=
      fun e => h ((Fintype.equivFin ι).symm.injective e)
    simp only [h, ↓reduceIte]
    have : (copyMatrix ι)ᴴ * Matrix.single ((Fintype.equivFin ι).symm a, (Fintype.equivFin ι).symm b) ()
        (1 : ℂ) = 0 := by
      ext x u
      simp [copyMatrix, Matrix.mul_apply, Matrix.single_apply, Matrix.conjTranspose_apply]
      intro h1 h2; exact hne (h1.trans h2.symm)
    rw [Matrix.mul_assoc, this, Matrix.mul_zero]

include hunit in
/-- The columns of `U` sum to the code unit. -/
theorem isoCol_sum : ∑ a, isoCol U a = Kin.unit := by
  rw [hunit, basisUnit]
  ext p u
  simp only [Matrix.sum_apply, isoCol, Matrix.of_apply, Matrix.mul_apply, mul_one]
  exact Fintype.sum_equiv (Fintype.equivFin ι).symm _ _ (fun _ => rfl)

include iso hcode in
/-- The columns of `U` span the Frobenius-supported points of the code. -/
theorem isoCol_span :
    Submodule.span ℂ (Set.range (isoCol U)) = frobeniusSupportedPoints Kin.code := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    change Kin.code * isoCol U j = isoCol U j
    rw [hcode, isoCol_eq, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, iso, Matrix.one_mul]
  · intro v hv
    change Kin.code * v = v at hv
    rw [hcode] at hv
    have key : ∀ w : Matrix ι Unit ℂ,
        U * w = ∑ j, w ((Fintype.equivFin ι).symm j) () • isoCol U j := by
      intro w
      ext p u
      cases u
      simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, isoCol, Matrix.of_apply,
        smul_eq_mul]
      exact Fintype.sum_equiv (Fintype.equivFin ι) _ _ (fun x => by simp [mul_comm])
    have hexp : v = ∑ j, (Uᴴ * v) ((Fintype.equivFin ι).symm j) () • isoCol U j := by
      rw [← key, ← Matrix.mul_assoc, hv]
    rw [hexp]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

include iso hmul in
/-- The comultiplication copies each column of `U`. -/
theorem isoCol_copy (a : Fin (Fintype.card ι)) :
    Kin.mulᴴ * isoCol U a = columnTensor (isoCol U a) (isoCol U a) := by
  have hadj : (basisMul U)ᴴ = (U ⊗ₖ U) * copyMatrix ι * Uᴴ := by
    simp only [basisMul, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hcp : copyMatrix ι * Matrix.single ((Fintype.equivFin ι).symm a) () (1 : ℂ) =
      columnTensor (Matrix.single ((Fintype.equivFin ι).symm a) () (1 : ℂ))
        (Matrix.single ((Fintype.equivFin ι).symm a) () (1 : ℂ)) := by
    ext ⟨x, y⟩ u
    simp [copyMatrix, Matrix.mul_apply, Matrix.single_apply]
    by_cases hx : (Fintype.equivFin ι).symm a = x <;> by_cases hy : (Fintype.equivFin ι).symm a = y <;>
      simp [hx, hy] <;> aesop
  rw [hmul, hadj, isoCol_eq, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, iso,
    Matrix.one_mul, hcp, kronecker_mul_columnTensor]

include iso hcode hmul hunit in
/-- **Copy coordinates from an orthonormal copied basis** (Theorem 17.5 and Lemma 17.6). -/
def ofIsometry : CopyCoordinates Kin where
  k := Fintype.card ι
  e := isoCol U
  prod := isoCol_prod Kin iso hmul
  sum := isoCol_sum Kin hunit
  orth := isoCol_orth iso
  span := isoCol_span Kin iso hcode
  copy := isoCol_copy Kin iso hmul

end CopyCoordinates

end CodeOpeningCoordinates

end SymPlGH.Evaluation.Frames
