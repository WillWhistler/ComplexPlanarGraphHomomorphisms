module

public import SymPlGH.Problem.Projecting.ProjectingHalfSlices
public import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# Commutation facts for the projecting-half joint spectrum

The normalized triangle slices are commuting unitaries. Their
adjoints commute with all slices as well; this is the matrix algebra
needed before applying a joint spectral decomposition to Hermitian
parts.
-/

@[expose] public section

namespace SymPlGH.ProjectingSpider

variable {q : ℕ}

/-- A matrix commuting with a unitary commutes with its adjoint. -/
theorem commute_adjoint_of_commute_unitary
    (A B : Matrix (Fin q) (Fin q) ℂ)
    (hcommute : Commute A B)
    (hleft : B.conjTranspose * B = 1)
    (hright : B * B.conjTranspose = 1) :
    Commute A B.conjTranspose := by
  change A * B.conjTranspose = B.conjTranspose * A
  calc
    A * B.conjTranspose =
        (B.conjTranspose * B) * (A * B.conjTranspose) := by
      rw [hleft, one_mul]
    _ = B.conjTranspose * (B * A) * B.conjTranspose := by
      simp only [Matrix.mul_assoc]
    _ = B.conjTranspose * (A * B) * B.conjTranspose := by
      rw [hcommute.eq]
    _ = (B.conjTranspose * A) * (B * B.conjTranspose) := by
      simp only [Matrix.mul_assoc]
    _ = B.conjTranspose * A := by
      rw [hright, mul_one]

/-- Each slice commutes with the adjoint of every slice. -/
theorem ProjectingHalf.slice_commute_adjoint
    (P : ProjectingHalf q)
    (first second : Fin q) :
    Commute (P.slice first)
      (P.slice second).conjTranspose :=
  commute_adjoint_of_commute_unitary
    (P.slice first) (P.slice second)
    (P.slice_commute first second)
    (P.slice_unitary_left second)
    (P.slice_unitary_right second)

/-- The adjoints of the slices commute. -/
theorem ProjectingHalf.adjoint_slices_commute
    (P : ProjectingHalf q)
    (first second : Fin q) :
    Commute (P.slice first).conjTranspose
      (P.slice second).conjTranspose := by
  change (P.slice first).conjTranspose *
    (P.slice second).conjTranspose =
      (P.slice second).conjTranspose *
        (P.slice first).conjTranspose
  have h := congrArg Matrix.conjTranspose
    (P.slice_commute second first).eq
  simpa only [Matrix.conjTranspose_mul] using h

/-- Twice the Hermitian real part of a slice. -/
noncomputable def ProjectingHalf.hermitianReal
    (P : ProjectingHalf q) (first : Fin q) :
    Matrix (Fin q) (Fin q) ℂ :=
  P.slice first + (P.slice first).conjTranspose

/-- Twice the Hermitian imaginary part of a slice. -/
noncomputable def ProjectingHalf.hermitianImag
    (P : ProjectingHalf q) (first : Fin q) :
    Matrix (Fin q) (Fin q) ℂ :=
  Complex.I • ((P.slice first).conjTranspose - P.slice first)

/-- The real part of a slice is Hermitian. -/
theorem ProjectingHalf.hermitianReal_isHermitian
    (P : ProjectingHalf q) (first : Fin q) :
    (P.hermitianReal first).IsHermitian := by
  change (P.hermitianReal first).conjTranspose =
    P.hermitianReal first
  simp [ProjectingHalf.hermitianReal,
    Matrix.conjTranspose_add, add_comm]

/-- The imaginary part of a slice is Hermitian. -/
theorem ProjectingHalf.hermitianImag_isHermitian
    (P : ProjectingHalf q) (first : Fin q) :
    (P.hermitianImag first).IsHermitian := by
  change (P.hermitianImag first).conjTranspose =
    P.hermitianImag first
  simp only [ProjectingHalf.hermitianImag,
    Matrix.conjTranspose_smul,
    Matrix.conjTranspose_sub,
    Matrix.conjTranspose_conjTranspose]
  rw [Complex.star_def, Complex.conj_I]
  module

/-- The adjoint of each slice commutes with every slice. -/
theorem ProjectingHalf.slice_commute_adjoint_left
    (P : ProjectingHalf q)
    (first second : Fin q) :
    Commute (P.slice first).conjTranspose
      (P.slice second) :=
  (P.slice_commute_adjoint second first).symm

/-- The real parts of slices commute. -/
theorem ProjectingHalf.hermitianReal_commute_real
    (P : ProjectingHalf q)
    (first second : Fin q) :
    Commute (P.hermitianReal first)
      (P.hermitianReal second) := by
  unfold ProjectingHalf.hermitianReal
  exact
    ((P.slice_commute first second).add_right
      (P.slice_commute_adjoint first second)).add_left
        ((P.slice_commute_adjoint_left first second).add_right
          (P.adjoint_slices_commute first second))

/-- Real and imaginary parts of slices commute. -/
theorem ProjectingHalf.hermitianReal_commute_imag
    (P : ProjectingHalf q)
    (first second : Fin q) :
    Commute (P.hermitianReal first)
      (P.hermitianImag second) := by
  unfold ProjectingHalf.hermitianReal
    ProjectingHalf.hermitianImag
  apply Commute.smul_right
  exact
    ((P.slice_commute_adjoint first second).sub_right
      (P.slice_commute first second)).add_left
        ((P.adjoint_slices_commute first second).sub_right
          (P.slice_commute_adjoint_left first second))

/-- The imaginary parts of slices commute. -/
theorem ProjectingHalf.hermitianImag_commute_imag
    (P : ProjectingHalf q)
    (first second : Fin q) :
    Commute (P.hermitianImag first)
      (P.hermitianImag second) := by
  unfold ProjectingHalf.hermitianImag
  apply Commute.smul_left
  apply Commute.smul_right
  exact
    ((P.adjoint_slices_commute first second).sub_right
      (P.slice_commute_adjoint_left first second)).sub_left
        ((P.slice_commute_adjoint first second).sub_right
          (P.slice_commute first second))

/-- The finite family of Hermitian real and imaginary parts. -/
noncomputable def ProjectingHalf.hermitianFamily
    (P : ProjectingHalf q) :
    Fin q ⊕ Fin q → Matrix (Fin q) (Fin q) ℂ :=
  Sum.elim P.hermitianReal P.hermitianImag

/-- Every member of the Hermitian family of a projecting half is Hermitian. -/
theorem ProjectingHalf.hermitianFamily_isHermitian
    (P : ProjectingHalf q)
    (index : Fin q ⊕ Fin q) :
    (P.hermitianFamily index).IsHermitian := by
  cases index with
  | inl first => exact P.hermitianReal_isHermitian first
  | inr first => exact P.hermitianImag_isHermitian first

/-- The members of the Hermitian family of a projecting half commute pairwise. -/
theorem ProjectingHalf.hermitianFamily_commute
    (P : ProjectingHalf q)
    (first second : Fin q ⊕ Fin q) :
    Commute (P.hermitianFamily first)
      (P.hermitianFamily second) := by
  cases first with
  | inl a =>
      cases second with
      | inl b => exact P.hermitianReal_commute_real a b
      | inr b => exact P.hermitianReal_commute_imag a b
  | inr a =>
      cases second with
      | inl b => exact (P.hermitianReal_commute_imag b a).symm
      | inr b => exact P.hermitianImag_commute_imag a b

end SymPlGH.ProjectingSpider
