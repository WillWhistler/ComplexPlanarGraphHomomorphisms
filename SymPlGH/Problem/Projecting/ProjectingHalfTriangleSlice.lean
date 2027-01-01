module

public import SymPlGH.Problem.Projecting.ProjectingHalfScaledRegular
public import SymPlGH.Problem.Projecting.ProjectingSpiderSpectral
public import SymPlGH.Problem.Projecting.ProjectingSpiderUnitary
public import SymPlGH.Problem.Projecting.ProjectingHalfSlices

/-!
# The triangle law as a diagonalization of a slice

The triangle law is an entrywise conjugation of each physical slice: in the
block coordinates of the law, every slice is diagonal
(`ProjectingHalf.slice_eq_of_triangleLaw`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.ProjectingSpider

open scoped Classical Matrix

variable {q : ℕ} (P : ProjectingHalf q)

/-- Read the triangle equation as a diagonalization of the
original physical slice, in exactly the supplied block coordinates. -/
theorem ProjectingHalf.slice_eq_of_triangleLaw
    (G : Matrix (Fin q) (Fin q) ℂ) (triangle : TriangleLaw P.H G) (c : Fin q) :
    P.slice c = G * Matrix.diagonal (fun r => star (P.scale * G c r)) * Gᴴ := by
  ext a b
  have read := congrArg star (triangle a c b)
  change star (physicalTriangle P.H a c b) =
    star ((q : ℂ) * ∑ r, star (G a r) * G c r * G b r) at read
  rw [← star_triangleOperator_apply, star_star] at read
  rw [triangleOperator_eq_scale_slice P.H P.scale P.scale_ne_zero P.symmetric] at read
  simp only [Matrix.smul_apply, smul_eq_mul, star_mul, star_natCast, star_sum, star_star] at read
  apply mul_left_cancel₀ P.scale_ne_zero
  change P.scale * triangleSlice P.H P.scale c a b = _
  rw [read, Matrix.mul_apply, ← P.scale_sq, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply,star_mul,P.scale_real]
  ring

end SymPlGH.ProjectingSpider
