module

public import SymPlGH.Core.Boolean.BooleanQuadraticRefinement
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Tactic

/-!
# Boolean quadratic polynomials from coordinate samples

Singleton samples give the linear terms. An unordered pair sample
fixes the single cross term of that pair. A quadratic table is
determined by these samples in any basis.
-/

@[expose] public section

namespace SymPlGH.Core

open LinearMap (BilinForm)

noncomputable section

variable {I : Type*} [Fintype I] [LinearOrder I]

/-- The Boolean assignment supported at one coordinate. -/
def booleanBasisVector (i : I) : I → ZMod 2 := Pi.single i 1

/-- Each distinct coordinate pair occurs exactly once. -/
def booleanStrictPairs (I : Type*) [Fintype I] [LinearOrder I] : Finset (I × I) :=
  Finset.univ.filter fun p => p.1 < p.2

/-- Polar form of the coordinate polynomial with the listed cross terms. -/
def booleanCoordinateQuadraticPolar (coef : I → I → ZMod 2) :
    BilinForm (ZMod 2) (I → ZMod 2) :=
  ∑ p ∈ booleanStrictPairs I, coef p.1 p.2 •
    (BilinForm.linMulLin (LinearMap.proj p.1) (LinearMap.proj p.2) +
      BilinForm.linMulLin (LinearMap.proj p.2) (LinearMap.proj p.1))

theorem booleanCoordinateQuadraticPolar_apply (coef : I → I → ZMod 2)
    (x y : I → ZMod 2) : booleanCoordinateQuadraticPolar coef x y =
      ∑ p ∈ booleanStrictPairs I, coef p.1 p.2 * (x p.1 * y p.2 + x p.2 * y p.1) := by
  simp [booleanCoordinateQuadraticPolar, LinearMap.sum_apply, BilinForm.linMulLin, smul_eq_mul, mul_add]

/-- The linear terms and the strictly ordered cross terms define a
Boolean quadratic refinement. -/
def booleanCoordinateQuadratic (linear : I → ZMod 2) (coef : I → I → ZMod 2) :
    BooleanQuadraticRefinement (booleanCoordinateQuadraticPolar coef) where
  toFun x := (∑ i, linear i * x i) + ∑ p ∈ booleanStrictPairs I, coef p.1 p.2 * x p.1 * x p.2
  polar x y := by
    have linearAdd : (∑ i, linear i * (x + y) i) =
        (∑ i, linear i * x i) + ∑ i, linear i * y i := by
      simp [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    have crossAdd : (∑ p ∈ booleanStrictPairs I, coef p.1 p.2 * (x + y) p.1 * (x + y) p.2) =
        (∑ p ∈ booleanStrictPairs I, coef p.1 p.2 * x p.1 * x p.2) +
          (∑ p ∈ booleanStrictPairs I, coef p.1 p.2 * y p.1 * y p.2) +
          ∑ p ∈ booleanStrictPairs I, coef p.1 p.2 * (x p.1 * y p.2 + x p.2 * y p.1) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro p _
      simp only [Pi.add_apply]
      ring
    rw [linearAdd, crossAdd, booleanCoordinateQuadraticPolar_apply]
    ac_rfl

private theorem booleanLinear_at_basis (linear : I → ZMod 2) (i : I) :
    (∑ j, linear j * booleanBasisVector i j) = linear i := by
  rw [Finset.sum_eq_single i]
  · simp [booleanBasisVector]
  · intro j _ different
    simp [booleanBasisVector, Pi.single_eq_of_ne different]
  · simp

/-- A singleton sample reads the corresponding linear coefficient. -/
theorem booleanCoordinateQuadratic_single (linear : I → ZMod 2) (coef : I → I → ZMod 2) (i : I) :
    booleanCoordinateQuadratic linear coef (booleanBasisVector i) = linear i := by
  change (∑ j, linear j * booleanBasisVector i j) + _ = _
  rw [booleanLinear_at_basis]
  have crossZero : (∑ p ∈ booleanStrictPairs I,
      coef p.1 p.2 * booleanBasisVector i p.1 * booleanBasisVector i p.2) = 0 := by
    apply Finset.sum_eq_zero
    intro p member
    have ordered := (Finset.mem_filter.mp member).2
    by_cases first : p.1 = i
    · have second : p.2 ≠ i := fun equal => (ne_of_lt ordered) (first.trans equal.symm)
      simp [booleanBasisVector, Pi.single_eq_of_ne second]
    · simp [booleanBasisVector, Pi.single_eq_of_ne first]
  rw [crossZero, add_zero]

/-- At a pair of ordered distinct coordinates, exactly their cross
term survives in the quadratic part. -/
theorem booleanCoordinateQuadratic_pair (linear : I → ZMod 2) (coef : I → I → ZMod 2)
    (i j : I) (ordered : i < j) :
    booleanCoordinateQuadratic linear coef (booleanBasisVector i + booleanBasisVector j) =
      linear i + linear j + coef i j := by
  let point := booleanBasisVector i + booleanBasisVector j
  change (∑ k, linear k * point k) +
    (∑ p ∈ booleanStrictPairs I, coef p.1 p.2 * point p.1 * point p.2) = _
  have linearPair : (∑ k, linear k * point k) = linear i + linear j := by
    simp only [point, Pi.add_apply, mul_add, Finset.sum_add_distrib, booleanLinear_at_basis]
  rw [linearPair]
  congr 1
  rw [Finset.sum_eq_single (i, j)]
  · have hi : point i = 1 := by
      simp [point, booleanBasisVector, Pi.single_eq_of_ne (ne_of_lt ordered)]
    have hj : point j = 1 := by
      simp [point, booleanBasisVector, Pi.single_eq_of_ne (ne_of_lt ordered).symm]
    simp [hi, hj]
  · intro p member different
    by_contra nonzero
    have left : p.1 = i ∨ p.1 = j := by
      by_contra! elsewhere
      have zero : point p.1 = 0 := by
        simp [point, booleanBasisVector, Pi.single_eq_of_ne elsewhere.1, Pi.single_eq_of_ne elsewhere.2]
      simp [zero] at nonzero
    have right : p.2 = i ∨ p.2 = j := by
      by_contra! elsewhere
      have zero : point p.2 = 0 := by
        simp [point, booleanBasisVector, Pi.single_eq_of_ne elsewhere.1, Pi.single_eq_of_ne elsewhere.2]
      simp [zero] at nonzero
    have upper := (Finset.mem_filter.mp member).2
    rcases left with li | lj <;> rcases right with ri | rj
    · exact (ne_of_lt upper) (li.trans ri.symm)
    · exact different (Prod.ext li rj)
    · exact (not_lt_of_ge ordered.le) (by simpa only [lj, ri] using upper)
    · exact (ne_of_lt upper) (lj.trans rj.symm)
  · intro missing
    exact (missing (by simp [booleanStrictPairs, ordered])).elim

/-- Any two quadratic refinements that agree at the singleton and
pair samples of a basis agree on the complete vector space. -/
theorem BooleanQuadraticRefinement.eq_of_basis_samples
    {V J : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {B C : BilinForm (ZMod 2) V}
    (basis : Module.Basis J (ZMod 2) V)
    (q : BooleanQuadraticRefinement B) (other : BooleanQuadraticRefinement C)
    (singleton : ∀ j, q (basis j) = other (basis j))
    (pair : ∀ i j, q (basis i + basis j) = other (basis i + basis j)) :
    ∀ x, q x = other x := by
  have polarEqual : B = C := by
    apply basis.ext
    intro i
    apply basis.ext
    intro j
    have first := q.polar (basis i) (basis j)
    have last := other.polar (basis i) (basis j)
    rw [pair i j, singleton i, singleton j] at first
    exact add_left_cancel (first.symm.trans last)
  subst C
  let difference : V →ₗ[ZMod 2] ZMod 2 := {
    toFun := fun x => q x - other x
    map_add' := by
      intro x y
      rw [q.polar, other.polar]
      abel
    map_smul' := by
      intro a x
      rw [q.map_smul, other.map_smul]
      exact (mul_sub a (q x) (other x)).symm }
  have zero : difference = 0 := by
    apply basis.ext
    intro i
    change q (basis i) - other (basis i) = 0
    rw [singleton, sub_self]
  intro x
  apply sub_eq_zero.mp
  exact congrArg (fun linear : V →ₗ[ZMod 2] ZMod 2 => linear x) zero

end

end SymPlGH.Core
