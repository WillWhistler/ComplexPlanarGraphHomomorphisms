module

public import SymPlGH.Problem.ComplexMatrixCharpolyAlgebraicity
public import SymPlGH.Problem.Projecting.ProjectingHalfScaledRegular
public import Mathlib.LinearAlgebra.Eigenspace.Matrix

/-!
# Algebraicity of the regular block of a projecting half

When the physical half has algebraic entries, each normalized triangle
slice has algebraic entries. Its eigenvalues are algebraic, and the
scaled regular block consists of their conjugates. The joint
eigenvectors themselves need no algebraicity hypothesis.
-/

@[expose] public section

namespace SymPlGH.ProjectingSpider

open scoped Matrix

variable {q : ℕ}

private theorem complexStar_isAlgebraic {z : ℂ}
    (hz : IsAlgebraic ℚ z) : IsAlgebraic ℚ (star z) :=
  hz.algHom (Complex.conjAe.restrictScalars ℚ).toAlgHom

/-- The scale of a projecting half is algebraic. -/
theorem ProjectingHalf.scale_isAlgebraic
    (P : ProjectingHalf q) : IsAlgebraic ℚ P.scale := by
  apply IsAlgebraic.of_pow (n := 2) (by norm_num)
  rw [P.scale_sq]
  exact isAlgebraic_natCast q

/-- Slice entries of a projecting half with algebraic entries are algebraic. -/
theorem ProjectingHalf.slice_entry_isAlgebraic
    (P : ProjectingHalf q)
    (hH : ∀ i j, IsAlgebraic ℚ (P.H i j))
    (c i j : Fin q) : IsAlgebraic ℚ ((P.slice c) i j) := by
  change IsAlgebraic ℚ
    (P.scale⁻¹ * star (P.H c i) * star (P.H i j) * P.H c j)
  exact (((P.scale_isAlgebraic.inv).mul
      (complexStar_isAlgebraic (hH c i))).mul
      (complexStar_isAlgebraic (hH i j))).mul (hH c j)

/-- The eigenvalues of an orthonormal eigenbasis of the normalized triangle slices lie in the spectra
of the slices. -/
theorem ProjectingHalf.sliceEigenvalue_mem_spectrum
    (P : ProjectingHalf q)
    (b : OrthonormalBasis (Fin q) ℂ (EuclideanSpace ℂ (Fin q)))
    (values : Fin q → Fin q → ℂ)
    (hb : ∀ c r, P.sliceLin c (b r) = values c r • b r)
    (c r : Fin q) : values c r ∈ spectrum ℂ (P.slice c) := by
  have heig : Module.End.HasEigenvalue (P.sliceLin c) (values c r) :=
    Module.End.hasEigenvalue_of_hasEigenvector
      ⟨(Module.End.mem_eigenspace_iff).mpr (hb c r),
        b.orthonormal.ne_zero r⟩
  have h := (Module.End.hasEigenvalue_iff_mem_spectrum).mp heig
  simpa only [ProjectingHalf.sliceLin,
    Matrix.toEuclideanLin_eq_toLin_orthonormal,
    Matrix.spectrum_toLin] using h

/-- The eigenvalue of any normalized triangle slice is algebraic if
the entries of the physical half are algebraic. -/
theorem ProjectingHalf.sliceEigenvalue_isAlgebraic
    (P : ProjectingHalf q)
    (hH : ∀ i j, IsAlgebraic ℚ (P.H i j))
    (b : OrthonormalBasis (Fin q) ℂ (EuclideanSpace ℂ (Fin q)))
    (values : Fin q → Fin q → ℂ)
    (hb : ∀ c r, P.sliceLin c (b r) = values c r • b r)
    (c r : Fin q) : IsAlgebraic ℚ (values c r) := by
  have hspec := P.sliceEigenvalue_mem_spectrum b values hb c r
  have hroot : (P.slice c).charpoly.eval (values c r) = 0 :=
    (Matrix.mem_spectrum_iff_isRoot_charpoly.mp hspec).eq_zero
  exact SymPlGH.Problem.complexCharpolyRoot_isAlgebraic
    (P.slice c) (P.slice_entry_isAlgebraic hH c)
    (values c r) hroot

/-- The scaled regular matrix has algebraic entries even though the
chosen orthonormal eigenbasis is initially constructed over `ℂ`. -/
theorem ProjectingHalf.scaledRegularMatrix_entry_isAlgebraic
    (P : ProjectingHalf q)
    (hH : ∀ i j, IsAlgebraic ℚ (P.H i j))
    (b : OrthonormalBasis (Fin q) ℂ (EuclideanSpace ℂ (Fin q)))
    (values : Fin q → Fin q → ℂ)
    (hb : ∀ c r, P.sliceLin c (b r) = values c r • b r)
    (c r : Fin q) :
    IsAlgebraic ℚ (P.scaledRegularMatrix b c r) := by
  rw [P.scaledRegularMatrix_entry_eq_star_eigenvalue b values hb c r]
  exact complexStar_isAlgebraic
    (P.sliceEigenvalue_isAlgebraic hH b values hb c r)

/-- **An algebraic Hadamard block from the eigenvalues of the slices**: the block realizing the
projecting-half triangle law, with the physical row and column normalization, has entries
`F c r = star (values c r)` with `values c r` in the spectrum of the slice at `c`. -/
theorem ProjectingHalf.exists_algebraic_regular_block_eig
    (P : ProjectingHalf q)
    (hH : ∀ i j, IsAlgebraic ℚ (P.H i j)) :
    ∃ (G F : Matrix (Fin q) (Fin q) ℂ) (values : Fin q → Fin q → ℂ),
      F = P.scale • G ∧
      G.conjTranspose * G = 1 ∧
      (∀ r : Fin q, (∑ c : Fin q, G c r) = 1) ∧
      (∀ c : Fin q, (∑ r : Fin q, G c r) = 1) ∧
      TriangleLaw P.H G ∧
      F.conjTranspose * F =
        (q : ℂ) • (1 : Matrix (Fin q) (Fin q) ℂ) ∧
      F * F.conjTranspose =
        (q : ℂ) • (1 : Matrix (Fin q) (Fin q) ℂ) ∧
      (∀ c r : Fin q, F c r * star (F c r) = 1) ∧
      (∀ r : Fin q, (∑ c : Fin q, F c r) = P.scale) ∧
      (∀ c : Fin q, (∑ r : Fin q, F c r) = P.scale) ∧
      (∀ c r : Fin q, IsAlgebraic ℚ (F c r)) ∧
      (∀ c r : Fin q, F c r = star (values c r)) ∧
      (∀ c r : Fin q, values c r ∈ spectrum ℂ (P.slice c)) := by
  obtain ⟨b, values, hb⟩ := P.exists_sliceOrthonormalBasis
  exact ⟨regularBasisMatrix b, P.scaledRegularMatrix b, values, rfl,
    P.regularBasisMatrix_unitary_left b values hb,
    P.regularBasisMatrix_column_sum b values hb,
    P.regularBasisMatrix_row_sum b values hb,
    P.triangleLaw_of_sliceEigenbasis b values hb,
    P.scaledRegularMatrix_hadamard_left b values hb,
    P.scaledRegularMatrix_hadamard_right b values hb,
    P.scaledRegularMatrix_entry_unit b values hb,
    P.scaledRegularMatrix_column_sum b values hb,
    P.scaledRegularMatrix_row_sum b values hb,
    P.scaledRegularMatrix_entry_isAlgebraic hH b values hb,
    P.scaledRegularMatrix_entry_eq_star_eigenvalue b values hb,
    P.sliceEigenvalue_mem_spectrum b values hb⟩

/-- An algebraic Hadamard block realizing the projecting-half triangle
law, with the physical row and column normalization. -/
theorem ProjectingHalf.exists_algebraic_regular_block
    (P : ProjectingHalf q)
    (hH : ∀ i j, IsAlgebraic ℚ (P.H i j)) :
    ∃ G F : Matrix (Fin q) (Fin q) ℂ,
      F = P.scale • G ∧
      G.conjTranspose * G = 1 ∧
      (∀ r : Fin q, (∑ c : Fin q, G c r) = 1) ∧
      (∀ c : Fin q, (∑ r : Fin q, G c r) = 1) ∧
      TriangleLaw P.H G ∧
      F.conjTranspose * F =
        (q : ℂ) • (1 : Matrix (Fin q) (Fin q) ℂ) ∧
      F * F.conjTranspose =
        (q : ℂ) • (1 : Matrix (Fin q) (Fin q) ℂ) ∧
      (∀ c r : Fin q, F c r * star (F c r) = 1) ∧
      (∀ r : Fin q, (∑ c : Fin q, F c r) = P.scale) ∧
      (∀ c : Fin q, (∑ r : Fin q, F c r) = P.scale) ∧
      (∀ c r : Fin q, IsAlgebraic ℚ (F c r)) := by
  obtain ⟨G, F, -, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, -, -⟩ :=
    P.exists_algebraic_regular_block_eig hH
  exact ⟨G, F, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

end SymPlGH.ProjectingSpider
