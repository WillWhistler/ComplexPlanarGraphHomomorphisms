module

public import SymPlGH.Problem.Projecting.ProjectingSpiderUnitary
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Units.Opposite
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Polynomial.Monomial
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence

/-!
# Recovering the projecting triangle law from spectral data

The regular basis diagonalizes the
triangle multiplication operators. The eigenvalue equation and the
right-inverse basis law imply the physical triangle identity used by
the spider compiler. This module isolates that finite-dimensional
matrix calculation. Constructing the spectral data from a projecting
half is a separate step.
-/

@[expose] public section

namespace SymPlGH.ProjectingSpider

open scoped BigOperators Matrix

variable {q : ℕ}

/-- The unnormalized triangle multiplication operator, indexed by its
first outer colour. Its entry is the conjugate of the corresponding
physical triangle. -/
def triangleOperator
    (H : Matrix (Fin q) (Fin q) ℂ)
    (first : Fin q) : Matrix (Fin q) (Fin q) ℂ :=
  fun inner second =>
    star (H inner first) * star (H inner second) *
      H first second

/-- The normalized triangle slice. -/
noncomputable def triangleSlice
    (H : Matrix (Fin q) (Fin q) ℂ)
    (scale : ℂ) (first : Fin q) :
    Matrix (Fin q) (Fin q) ℂ :=
  fun inner second =>
    scale⁻¹ * star (H first inner) *
      star (H inner second) * H first second

/-- For symmetric `H` and nonzero scale, the triangle operator is the scale times the triangle
    slice. -/
theorem triangleOperator_eq_scale_slice
    (H : Matrix (Fin q) (Fin q) ℂ)
    (scale : ℂ) (hscale : scale ≠ 0)
    (hsymmetric : ∀ a b : Fin q, H a b = H b a)
    (first : Fin q) :
    triangleOperator H first =
      scale • triangleSlice H scale first := by
  ext inner second
  simp only [triangleOperator, triangleSlice,
    Matrix.smul_apply, smul_eq_mul]
  rw [← hsymmetric first inner]
  field_simp

/-- The slice-index and basis-vector-index symmetry, expressed as an entry identity. -/
theorem triangleSlice_swap_outer
    (H : Matrix (Fin q) (Fin q) ℂ)
    (scale : ℂ)
    (hsymmetric : ∀ a b : Fin q, H a b = H b a)
    (first inner second : Fin q) :
    (triangleSlice H scale first) inner second =
      (triangleSlice H scale second) inner first := by
  simp only [triangleSlice]
  rw [hsymmetric second inner,
    hsymmetric inner first,
    hsymmetric second first]
  ring

/-- The regular slice sends the all-ones vector to the scaled colour
basis vector. The row orthogonality and diagonal-one hypotheses are
exactly the ones. -/
theorem triangleSlice_sum
    (H : Matrix (Fin q) (Fin q) ℂ)
    (scale : ℂ) (hscaleNonzero : scale ≠ 0)
    (hscaleSq : scale ^ 2 = (q : ℂ))
    (hHadamard : H * H.conjTranspose =
      (q : ℂ) • (1 : Matrix (Fin q) (Fin q) ℂ))
    (hdiag : ∀ a : Fin q, H a a = 1)
    (first inner : Fin q) :
    (∑ second : Fin q,
      (triangleSlice H scale first) inner second) =
        if first = inner then scale else 0 := by
  have hentry := congrArg
    (fun M : Matrix (Fin q) (Fin q) ℂ => M first inner)
    hHadamard
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero] at hentry
  calc
    (∑ second : Fin q,
        (triangleSlice H scale first) inner second) =
      scale⁻¹ * star (H first inner) *
        (∑ second : Fin q,
          H first second * star (H inner second)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro second _
      simp only [triangleSlice]
      ring
    _ = scale⁻¹ * star (H first inner) *
          (if first = inner then (q : ℂ) else 0) := by
      rw [hentry]
    _ = if first = inner then scale else 0 := by
      split_ifs with h
      · subst inner
        rw [hdiag]
        simp only [star_one, mul_one]
        rw [← hscaleSq]
        field_simp
      · simp

/-- The sum of the normalized slices is a scalar identity matrix,
the second regular-slice identity. -/
theorem sum_triangleSlice
    (H : Matrix (Fin q) (Fin q) ℂ)
    (scale : ℂ) (hscaleNonzero : scale ≠ 0)
    (hscaleSq : scale ^ 2 = (q : ℂ))
    (hColumnHadamard : H.conjTranspose * H =
      (q : ℂ) • (1 : Matrix (Fin q) (Fin q) ℂ))
    (hdiag : ∀ a : Fin q, H a a = 1)
    (inner second : Fin q) :
    (∑ first : Fin q,
      (triangleSlice H scale first) inner second) =
        if inner = second then scale else 0 := by
  have hentry := congrArg
    (fun M : Matrix (Fin q) (Fin q) ℂ => M inner second)
    hColumnHadamard
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero] at hentry
  calc
    (∑ first : Fin q,
        (triangleSlice H scale first) inner second) =
      scale⁻¹ * star (H inner second) *
        (∑ first : Fin q,
          star (H first inner) * H first second) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro first _
      simp only [triangleSlice]
      ring
    _ = scale⁻¹ * star (H inner second) *
          (if inner = second then (q : ℂ) else 0) := by
      rw [hentry]
    _ = if inner = second then scale else 0 := by
      by_cases h : inner = second
      · subst second
        simp only [↓reduceIte]
        rw [hdiag]
        simp only [star_one, mul_one]
        rw [← hscaleSq]
        field_simp
      · simp [h]

/-- A nonzero scalar multiple of the identity has the same product
in the opposite matrix order. -/
theorem reverse_scaled_product
    (A B : Matrix (Fin q) (Fin q) ℂ)
    (scale : ℂ) (hscale : scale ≠ 0)
    (hAB : A * B = scale • 1) :
    B * A = scale • 1 := by
  let C := scale⁻¹ • B
  have hAC : A * C = 1 := by
    dsimp [C]
    rw [Matrix.mul_smul, hAB, smul_smul]
    simp [hscale]
  have hdet : IsUnit A.det :=
    Matrix.isUnit_det_of_right_inverse hAC
  have hCA : C * A = 1 := by
    have heq : C = A⁻¹ :=
      Matrix.right_inv_eq_right_inv hAC
        (A.mul_nonsing_inv hdet)
    rw [heq]
    exact A.nonsing_inv_mul hdet
  have hBC : scale • C = B := by
    dsimp [C]
    rw [smul_smul]
    simp [hscale]
  calc
    B * A = (scale • C) * A := by rw [hBC]
    _ = scale • (C * A) := by rw [Matrix.smul_mul]
    _ = scale • 1 := by rw [hCA]

/-- A square complex matrix with `H Hᴴ = q` and `q > 0` also satisfies `Hᴴ H = q`. -/
theorem columnHadamard_of_row
    (H : Matrix (Fin q) (Fin q) ℂ)
    (hq : 0 < q)
    (hRows : H * H.conjTranspose = (q : ℂ) • 1) :
    H.conjTranspose * H = (q : ℂ) • 1 := by
  have hqComplex : (q : ℂ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt hq
  exact reverse_scaled_product H H.conjTranspose
    (q : ℂ) hqComplex hRows

/-- Row orthogonality of a normalized slice. The scalar premise is the
inverse squared-modulus normalization of the Hadamard scale. -/
theorem triangleSlice_mul_conjTranspose
    (H : Matrix (Fin q) (Fin q) ℂ)
    (scale : ℂ)
    (hscaleInv :
      scale⁻¹ * star (scale⁻¹) * (q : ℂ) = 1)
    (hHadamard : H * H.conjTranspose =
      (q : ℂ) • (1 : Matrix (Fin q) (Fin q) ℂ))
    (hnorm : ∀ a b : Fin q,
      H a b * star (H a b) = 1)
    (first : Fin q) :
    triangleSlice H scale first *
        (triangleSlice H scale first).conjTranspose = 1 := by
  ext inner other
  have hentry := congrArg
    (fun M : Matrix (Fin q) (Fin q) ℂ => M other inner)
    hHadamard
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero] at hentry
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply,
    triangleSlice, Matrix.one_apply]
  calc
    (∑ second : Fin q,
      (scale⁻¹ * star (H first inner) *
          star (H inner second) * H first second) *
        star (scale⁻¹ * star (H first other) *
          star (H other second) * H first second)) =
      (scale⁻¹ * star (scale⁻¹) *
        star (H first inner) * H first other) *
          (∑ second : Fin q,
            H other second * star (H inner second)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro second _
      simp only [star_mul, star_star]
      calc
        _ = (scale⁻¹ * star scale⁻¹ *
              star (H first inner) * H first other *
              (H other second * star (H inner second))) *
              (H first second * star (H first second)) := by ring
        _ = _ := by rw [hnorm first second]; ring
    _ = (scale⁻¹ * star (scale⁻¹) *
          star (H first inner) * H first other) *
            (if other = inner then (q : ℂ) else 0) := by
      rw [hentry]
    _ = if inner = other then 1 else 0 := by
      by_cases h : inner = other
      · subst other
        simp only [↓reduceIte]
        have hnorm' :
            star (H first inner) * H first inner = 1 := by
          simpa only [mul_comm] using hnorm first inner
        calc
          (scale⁻¹ * star scale⁻¹ *
              star (H first inner) * H first inner) *
              (q : ℂ) =
            (scale⁻¹ * star scale⁻¹ * (q : ℂ)) *
              (star (H first inner) * H first inner) := by ring
          _ = 1 := by rw [hscaleInv, hnorm']; ring
      · have h' : other ≠ inner := fun hh => h hh.symm
        simp [h, h']

/-- A real scale with square `q` has inverse of norm `q^{-1/2}`. -/
theorem inverse_scale_norm
    (scale : ℂ) (hscaleNonzero : scale ≠ 0)
    (hscaleReal : star scale = scale)
    (hscaleSq : scale ^ 2 = (q : ℂ)) :
    scale⁻¹ * star (scale⁻¹) * (q : ℂ) = 1 := by
  have hstar : star (scale⁻¹) * scale = 1 := by
    have h := congrArg star
      (mul_inv_cancel₀ hscaleNonzero)
    simpa only [star_mul, star_one, hscaleReal] using h
  calc
    scale⁻¹ * star (scale⁻¹) * (q : ℂ) =
        (scale⁻¹ * scale) *
          (star (scale⁻¹) * scale) := by
      rw [← hscaleSq]
      ring
    _ = 1 := by
      rw [inv_mul_cancel₀ hscaleNonzero, hstar]
      ring

/-- For a Hadamard matrix with entries of modulus one and a real scale with square `q`, each
    triangle slice is a coisometry. -/
theorem triangleSlice_unitary_right
    (H : Matrix (Fin q) (Fin q) ℂ)
    (scale : ℂ) (hscaleNonzero : scale ≠ 0)
    (hscaleReal : star scale = scale)
    (hscaleSq : scale ^ 2 = (q : ℂ))
    (hHadamard : H * H.conjTranspose =
      (q : ℂ) • (1 : Matrix (Fin q) (Fin q) ℂ))
    (hnorm : ∀ a b : Fin q,
      H a b * star (H a b) = 1)
    (first : Fin q) :
    triangleSlice H scale first *
        (triangleSlice H scale first).conjTranspose = 1 :=
  triangleSlice_mul_conjTranspose H scale
    (inverse_scale_norm scale hscaleNonzero
      hscaleReal hscaleSq) hHadamard hnorm first

/-- Hilbert–Schmidt orthogonality of the regular slices, in entrywise
form. This is the trace identity. -/
theorem triangleSlice_frobenius_orthogonal
    (H : Matrix (Fin q) (Fin q) ℂ)
    (scale : ℂ)
    (hscaleInv :
      scale⁻¹ * star (scale⁻¹) * (q : ℂ) = 1)
    (hHadamard : H * H.conjTranspose =
      (q : ℂ) • (1 : Matrix (Fin q) (Fin q) ℂ))
    (hnorm : ∀ a b : Fin q,
      H a b * star (H a b) = 1)
    (first second : Fin q) :
    (∑ inner : Fin q,
      ∑ other : Fin q,
        star ((triangleSlice H scale first) inner other) *
          (triangleSlice H scale second) inner other) =
      if first = second then (q : ℂ) else 0 := by
  have hrow (a b : Fin q) :
      (∑ j : Fin q, H a j * star (H b j)) =
        if a = b then (q : ℂ) else 0 := by
    have hentry := congrArg
      (fun M : Matrix (Fin q) (Fin q) ℂ => M a b)
      hHadamard
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero] using hentry
  calc
    (∑ inner : Fin q,
        ∑ other : Fin q,
          star ((triangleSlice H scale first) inner other) *
            (triangleSlice H scale second) inner other) =
      ∑ inner : Fin q,
        ∑ other : Fin q,
          (scale⁻¹ * star (scale⁻¹)) *
            (H first inner * star (H second inner)) *
              (star (H first other) * H second other) := by
      apply Finset.sum_congr rfl
      intro inner _
      apply Finset.sum_congr rfl
      intro other _
      simp only [triangleSlice, star_mul, star_star]
      calc
        _ = ((scale⁻¹ * star (scale⁻¹)) *
              (H first inner * star (H second inner)) *
                (star (H first other) * H second other)) *
              (H inner other * star (H inner other)) := by ring
        _ = _ := by rw [hnorm inner other]; ring
    _ = (scale⁻¹ * star (scale⁻¹)) *
          (∑ inner : Fin q,
            H first inner * star (H second inner)) *
          (∑ other : Fin q,
            star (H first other) * H second other) := by
      calc
        _ = ∑ inner : Fin q,
          ((scale⁻¹ * star (scale⁻¹)) *
            (H first inner * star (H second inner))) *
              (∑ other : Fin q,
                star (H first other) * H second other) := by
          apply Finset.sum_congr rfl
          intro inner _
          rw [Finset.mul_sum]
        _ = (∑ inner : Fin q,
              (scale⁻¹ * star (scale⁻¹)) *
                (H first inner * star (H second inner))) *
              (∑ other : Fin q,
                star (H first other) * H second other) := by
          rw [Finset.sum_mul]
        _ = _ := by
          conv_rhs => lhs; rw [Finset.mul_sum]
    _ = (scale⁻¹ * star (scale⁻¹)) *
          (if first = second then (q : ℂ) else 0) *
          (if second = first then (q : ℂ) else 0) := by
      rw [hrow first second]
      congr 1
      calc
        (∑ other : Fin q,
          star (H first other) * H second other) =
          ∑ other : Fin q,
            H second other * star (H first other) := by
          apply Finset.sum_congr rfl
          intro other _
          ring
        _ = _ := hrow second first
    _ = if first = second then (q : ℂ) else 0 := by
      by_cases h : first = second
      · subst second
        simp only [↓reduceIte]
        calc
          (scale⁻¹ * star (scale⁻¹)) * (q : ℂ) *
              (q : ℂ) =
            (scale⁻¹ * star (scale⁻¹) * (q : ℂ)) *
              (q : ℂ) := by ring
          _ = (q : ℂ) := by rw [hscaleInv]; ring
      · have h' : second ≠ first := fun hh => h hh.symm
        simp [h, h']

/-- The conjugate of a triangle operator entry is the physical triangle value. -/
theorem star_triangleOperator_apply
    (H : Matrix (Fin q) (Fin q) ℂ)
    (inner first second : Fin q) :
    star ((triangleOperator H first) inner second) =
      physicalTriangle H inner first second := by
  simp [triangleOperator, physicalTriangle, star_mul]
  ring

/-- The spectral equation, in the normalization
for the unnormalized triangle operator. -/
def TriangleSpectralLaw
    (H G : Matrix (Fin q) (Fin q) ℂ) : Prop :=
  ∀ first inner r : Fin q,
    (triangleOperator H first * G) inner r =
      (q : ℂ) * star (G first r) * G inner r

/-- The spectral equation plus a right inverse reconstructs every
entry of the triangle multiplication operator. -/
theorem triangleOperator_entry_of_spectral
    (H G : Matrix (Fin q) (Fin q) ℂ)
    (hright : G * G.conjTranspose = 1)
    (hspectral : TriangleSpectralLaw H G)
    (first inner second : Fin q) :
    (triangleOperator H first) inner second =
      (q : ℂ) *
        (∑ r : Fin q,
          G inner r * star (G first r) *
            star (G second r)) := by
  have hreconstruct :
      (triangleOperator H first * G) * G.conjTranspose =
        triangleOperator H first := by
    rw [Matrix.mul_assoc, hright, Matrix.mul_one]
  have hentry := congrArg
    (fun M : Matrix (Fin q) (Fin q) ℂ => M inner second)
    hreconstruct
  rw [Matrix.mul_apply] at hentry
  simp only [Matrix.conjTranspose_apply] at hentry
  rw [← hentry]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [hspectral first inner r]
  ring

/-- The exact triangle identity required by the physical spider
compiler follows from the regular-basis spectral equation. -/
theorem triangleLaw_of_spectral
    (H G : Matrix (Fin q) (Fin q) ℂ)
    (hright : G * G.conjTranspose = 1)
    (hspectral : TriangleSpectralLaw H G) :
    TriangleLaw H G := by
  intro inner first second
  have hentry := triangleOperator_entry_of_spectral
    H G hright hspectral first inner second
  have hstar := congrArg star hentry
  rw [star_triangleOperator_apply] at hstar
  simpa only [star_mul, star_sum, star_star,
    star_natCast, Finset.mul_sum,
    mul_comm, mul_left_comm, mul_assoc] using hstar

/-- A left unitary equation on a finite square complex matrix supplies
the right unitary equation needed to reconstruct operator entries. -/
theorem right_unitary_of_left
    (G : Matrix (Fin q) (Fin q) ℂ)
    (hleft : G.conjTranspose * G = 1) :
    G * G.conjTranspose = 1 := by
  have hdet : IsUnit G.det :=
    Matrix.isUnit_det_of_left_inverse hleft
  have hinv : G⁻¹ = G.conjTranspose :=
    Matrix.right_inv_eq_left_inv
      (G.mul_nonsing_inv hdet) hleft
  rw [← hinv]
  exact G.mul_nonsing_inv hdet

/-- For a Hadamard matrix with entries of modulus one and a real scale with square `q`, each
    triangle slice is an isometry. -/
theorem triangleSlice_unitary_left
    (H : Matrix (Fin q) (Fin q) ℂ)
    (scale : ℂ) (hscaleNonzero : scale ≠ 0)
    (hscaleReal : star scale = scale)
    (hscaleSq : scale ^ 2 = (q : ℂ))
    (hHadamard : H * H.conjTranspose =
      (q : ℂ) • (1 : Matrix (Fin q) (Fin q) ℂ))
    (hnorm : ∀ a b : Fin q,
      H a b * star (H a b) = 1)
    (first : Fin q) :
    (triangleSlice H scale first).conjTranspose *
        triangleSlice H scale first = 1 := by
  let U := triangleSlice H scale first
  have hright : U * U.conjTranspose = 1 :=
    triangleSlice_unitary_right H scale hscaleNonzero
      hscaleReal hscaleSq hHadamard hnorm first
  have hleft' :
      U.conjTranspose.conjTranspose * U.conjTranspose = 1 := by
    simpa only [Matrix.conjTranspose_conjTranspose] using hright
  simpa only [Matrix.conjTranspose_conjTranspose] using
    (right_unitary_of_left U.conjTranspose hleft')

/-- For a unitary transform, the spectral law gives the triangle law. -/
theorem triangleLaw_of_left_unitary_spectral
    (H G : Matrix (Fin q) (Fin q) ℂ)
    (hleft : G.conjTranspose * G = 1)
    (hspectral : TriangleSpectralLaw H G) :
    TriangleLaw H G :=
  triangleLaw_of_spectral H G
    (right_unitary_of_left G hleft) hspectral

/-- The normalization: if the triangle operator
is `scale • U_a`, and `U_a` has the listed eigenvalues in the regular
basis, then the unnormalized triangle operator has the spectral law
used above. -/
theorem triangleSpectralLaw_of_regular_eigen
    (H G : Matrix (Fin q) (Fin q) ℂ)
    (U : Fin q → Matrix (Fin q) (Fin q) ℂ)
    (scale : ℂ)
    (hscale : scale ^ 2 = (q : ℂ))
    (hoperator : ∀ first : Fin q,
      triangleOperator H first = scale • U first)
    (heigen : ∀ first inner r : Fin q,
      (U first * G) inner r =
        scale * star (G first r) * G inner r) :
    TriangleSpectralLaw H G := by
  intro first inner r
  rw [hoperator first, Matrix.smul_mul]
  simp only [Matrix.smul_apply, smul_eq_mul]
  rw [heigen first inner r]
  calc
    scale * (scale * star (G first r) * G inner r) =
        scale ^ 2 * star (G first r) * G inner r := by ring
    _ = (q : ℂ) * star (G first r) * G inner r := by
      rw [hscale]

/-- For a unitary transform with scale of square `q`, the regular eigen data gives the triangle
    law. -/
theorem triangleLaw_of_regular_eigen
    (H G : Matrix (Fin q) (Fin q) ℂ)
    (hleft : G.conjTranspose * G = 1)
    (U : Fin q → Matrix (Fin q) (Fin q) ℂ)
    (scale : ℂ)
    (hscale : scale ^ 2 = (q : ℂ))
    (hoperator : ∀ first : Fin q,
      triangleOperator H first = scale • U first)
    (heigen : ∀ first inner r : Fin q,
      (U first * G) inner r =
        scale * star (G first r) * G inner r) :
    TriangleLaw H G :=
  triangleLaw_of_left_unitary_spectral H G hleft
    (triangleSpectralLaw_of_regular_eigen
      H G U scale hscale hoperator heigen)

/-- If the columns of an isometry `G` diagonalize every triangle slice with eigenvalues scale times
    conjugate entries of `G`, the triangle law holds. -/
theorem triangleLaw_of_slice_eigen
    (H G : Matrix (Fin q) (Fin q) ℂ)
    (hsymmetric : ∀ a b : Fin q, H a b = H b a)
    (hleft : G.conjTranspose * G = 1)
    (scale : ℂ) (hscaleNonzero : scale ≠ 0)
    (hscaleSq : scale ^ 2 = (q : ℂ))
    (heigen : ∀ first inner r : Fin q,
      (triangleSlice H scale first * G) inner r =
        scale * star (G first r) * G inner r) :
    TriangleLaw H G := by
  exact triangleLaw_of_regular_eigen H G hleft
    (triangleSlice H scale) scale hscaleSq
    (triangleOperator_eq_scale_slice H scale hscaleNonzero
      hsymmetric) heigen

end SymPlGH.ProjectingSpider
