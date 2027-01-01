module

public import SymPlGH.Problem.Projecting.ProjectingHalfCyclic

/-!
# Slice eigenvalues from the joint Hermitian spectrum

A slice is recovered from its Hermitian real and imaginary parts. Thus
every vector in one of the joint eigenspaces is also an eigenvector
for each original slice, with an explicit eigenvalue.
-/

@[expose] public section

namespace SymPlGH.ProjectingSpider

variable {q : ℕ}

/-- A slice is half the sum of its Hermitian real part and `i` times its Hermitian imaginary part. -/
theorem ProjectingHalf.slice_from_hermitian
    (P : ProjectingHalf q) (c : Fin q) :
    P.slice c = (2 : ℂ)⁻¹ •
      (P.hermitianReal c + Complex.I • P.hermitianImag c) := by
  ext a b
  simp [ProjectingHalf.hermitianReal,
    ProjectingHalf.hermitianImag,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul]
  ring_nf
  simp [Complex.I_sq]
  ring

/-- A regular slice acting on the Euclidean colour space. -/
noncomputable def ProjectingHalf.sliceLin
    (P : ProjectingHalf q) (c : Fin q) :
    EuclideanSpace ℂ (Fin q) →ₗ[ℂ] EuclideanSpace ℂ (Fin q) :=
  Matrix.toEuclideanLin (P.slice c)

/-- The slice operator is half the sum of its Hermitian real part and `i` times its Hermitian
    imaginary part. -/
theorem ProjectingHalf.sliceLin_from_hermitian
    (P : ProjectingHalf q) (c : Fin q) :
    P.sliceLin c = (2 : ℂ)⁻¹ •
      (P.hermitianLin (.inl c) +
        Complex.I • P.hermitianLin (.inr c)) := by
  have h := congrArg Matrix.toEuclideanLin
    (P.slice_from_hermitian c)
  simpa [ProjectingHalf.sliceLin,
    ProjectingHalf.hermitianLin,
    ProjectingHalf.hermitianFamily,
    Matrix.toEuclideanLin_eq_toLin_orthonormal]
    using h

/-- On a joint eigenvector of the Hermitian family, the slice operator `c` acts as half the sum of
    the eigenvalue of index `inl c` and `i` times that of index `inr c`. -/
theorem ProjectingHalf.sliceLin_apply_of_jointEigenvector
    (P : ProjectingHalf q)
    (χ : (Fin q ⊕ Fin q) → ℂ)
    (v : EuclideanSpace ℂ (Fin q))
    (hv : v ∈ ⨅ index,
      Module.End.eigenspace (P.hermitianLin index) (χ index))
    (c : Fin q) :
    P.sliceLin c v =
      ((2 : ℂ)⁻¹ * (χ (.inl c) + Complex.I * χ (.inr c))) • v := by
  have hvReal : (P.hermitianLin (.inl c)) v = χ (.inl c) • v :=
    Module.End.mem_eigenspace_iff.mp
      (((Submodule.mem_iInf _).mp hv) (.inl c))
  have hvImag : (P.hermitianLin (.inr c)) v = χ (.inr c) • v :=
    Module.End.mem_eigenspace_iff.mp
      (((Submodule.mem_iInf _).mp hv) (.inr c))
  rw [P.sliceLin_from_hermitian]
  simp only [LinearMap.smul_apply, LinearMap.add_apply,
    hvReal, hvImag, smul_smul]
  module

end SymPlGH.ProjectingSpider
