module

public import SymPlGH.Core.PositiveComponentRowEigenvectors
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.Nilpotent.Lemmas
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.Peel

/-!
# Top eigenspaces under diagonal similarity

Undo the nonzero gauge at each physical site. The resulting kernel
is nonnegative. Its top eigenvectors are exactly constants
on each component, with one free coefficient per component.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Core

open Module.End
open scoped Classical Matrix

variable {X I : Type} [Fintype X]

private def dephase (phase : X → ℂ) (v : X → ℂ) (x : X) : ℂ :=
  (phase x)⁻¹ * v x

omit [Fintype X] in
private theorem dephase_injective (phase : X → ℂ) (livePhase : ∀ x, phase x ≠ 0) :
    Function.Injective (dephase phase) := by
  intro u v equal
  funext x
  exact mul_left_cancel₀ (inv_ne_zero (livePhase x)) (congrFun equal x)

private theorem gauge_eigen_iff (H : Matrix X X ℂ) (A : Matrix X X ℝ)
    (phase : X → ℂ) (livePhase : ∀ x, phase x ≠ 0)
    (read : ∀ x y, H x y = phase x * (A x y : ℂ) * (phase y)⁻¹)
    (value : ℂ) (u : X → ℂ) :
    H.mulVec u = value • u ↔ (A.map Complex.ofRealHom).mulVec (dephase phase u) = value • dephase phase u := by
  have transform : dephase phase (H.mulVec u) = (A.map Complex.ofRealHom).mulVec (dephase phase u) := by
    funext x
    change (phase x)⁻¹ * (∑ y, H x y * u y) = ∑ y, (A x y : ℂ) * ((phase y)⁻¹ * u y)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    rw [read]
    calc
      _ = (phase x * (phase x)⁻¹) * ((A x y : ℂ) * ((phase y)⁻¹ * u y)) := by ring
      _ = _ := by rw [mul_inv_cancel₀ (livePhase x),one_mul]
  have linear : dephase phase (value • u) = value • dephase phase u := by
    funext x
    change (phase x)⁻¹ * (value * u x) = value * ((phase x)⁻¹ * u x)
    ring
  rw [← transform, ← linear, (dephase_injective phase livePhase).eq_iff]

/-- Eigenvalues are bounded by the row sum of the similar positive matrix. -/
theorem norm_eigenvalue_le_similarity_rowSum (H : Matrix X X ℂ) (A : Matrix X X ℝ)
    (phase : X → ℂ) (livePhase : ∀ x, phase x ≠ 0)
    (read : ∀ x y, H x y = phase x * (A x y : ℂ) * (phase y)⁻¹)
    (radius : ℝ) (nonnegative : ∀ x y, 0 ≤ A x y) (rowSum : ∀ x, ∑ y, A x y = radius)
    (value : ℂ) (u : X → ℂ) (live : u ≠ 0)
    (eigen : H.mulVec u = value • u) : ‖value‖ ≤ radius := by
  have transformed := (gauge_eigen_iff H A phase livePhase read value u).mp eigen
  have zero : dephase phase 0 = 0 := funext (fun x => mul_zero _)
  have live' : dephase phase u ≠ 0 := by
    rw [← zero]
    exact (dephase_injective phase livePhase).ne_iff.mpr live
  exact norm_eigenvalue_le_nonnegative_rowSum A radius nonnegative rowSum value (dephase phase u) live' transformed

/-- A vector is an eigenvector of the similar matrix at the row sum exactly when `(phase x)⁻¹ * u
    x` is constant on each component. -/
theorem similarityRowSumEigenvector_iff
    (H : Matrix X X ℂ) (A : Matrix X X ℝ)
    (phase : X → ℂ) (livePhase : ∀ x, phase x ≠ 0)
    (read : ∀ x y, H x y = phase x * (A x y : ℂ) * (phase y)⁻¹)
    (component : X → I) (radius : ℝ)
    (nonnegative : ∀ x y, 0 ≤ A x y) (rowSum : ∀ x, ∑ y, A x y = radius)
    (support : ∀ x y, 0 < A x y ↔ component x = component y)
    (u : X → ℂ) :
    H.mulVec u = (radius : ℂ) • u ↔
      ∀ x y, component x = component y → (phase x)⁻¹ * u x = (phase y)⁻¹ * u y :=
  (gauge_eigen_iff H A phase livePhase read (radius : ℂ) u).trans
    (complexRowSumEigenvector_iff_componentConstant A component radius nonnegative support rowSum (dephase phase u))

/-- The top eigenspace has one coefficient per inhabited
component. The inverse inserts the original phase at each site. -/
def similarityComponentEigenspaceEquiv
    (H : Matrix X X ℂ) (A : Matrix X X ℝ)
    (phase : X → ℂ) (livePhase : ∀ x, phase x ≠ 0)
    (read : ∀ x y, H x y = phase x * (A x y : ℂ) * (phase y)⁻¹)
    (component : X → I) (onto : Function.Surjective component) (radius : ℝ)
    (nonnegative : ∀ x y, 0 ≤ A x y) (rowSum : ∀ x, ∑ y, A x y = radius)
    (support : ∀ x y, 0 < A x y ↔ component x = component y) :
    eigenspace (Matrix.toLin' H) (radius : ℂ) ≃ₗ[ℂ] (I → ℂ) := by
  choose representative keep using onto
  let space := eigenspace (Matrix.toLin' H) (radius : ℂ)
  have test (u : X → ℂ) : u ∈ space ↔
      ∀ x y, component x = component y → (phase x)⁻¹ * u x = (phase y)⁻¹ * u y := by
    rw [mem_eigenspace_iff, Matrix.toLin'_apply]
    exact similarityRowSumEigenvector_iff H A phase livePhase read component radius nonnegative rowSum support u
  let coefficients : space →ₗ[ℂ] (I → ℂ) := {
    toFun u i := (phase (representative i))⁻¹ * u.val (representative i)
    map_add' u v := by funext i; exact mul_add _ _ _
    map_smul' a u := by
      funext i
      change (phase (representative i))⁻¹ * (a * u.val (representative i)) =
        a * ((phase (representative i))⁻¹ * u.val (representative i))
      ring }
  let restore : (I → ℂ) →ₗ[ℂ] space := {
    toFun a := ⟨fun x => phase x * a (component x), (test _).mpr (by
      intro x y same
      rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (livePhase x),
        inv_mul_cancel₀ (livePhase y), one_mul, one_mul, same])⟩
    map_add' u v := by
      apply Subtype.ext
      funext x
      exact mul_add _ _ _
    map_smul' a u := by
      apply Subtype.ext
      funext x
      change phase x * (a * u (component x)) = a * (phase x * u (component x))
      ring }
  refine LinearEquiv.ofLinearMap coefficients restore ?_ ?_
  · apply LinearMap.ext
    intro u
    funext i
    change (phase (representative i))⁻¹ * (phase (representative i) * u (component (representative i))) = u i
    rw [← mul_assoc, inv_mul_cancel₀ (livePhase _),one_mul,keep]
  · apply LinearMap.ext
    intro u
    apply Subtype.ext
    funext x
    have invariant := (test u.val).mp u.property x (representative (component x)) (keep (component x)).symm
    change phase x * ((phase (representative (component x)))⁻¹ * u.val (representative (component x))) = u.val x
    rw [← invariant, ← mul_assoc,mul_inv_cancel₀ (livePhase x),one_mul]

/-- A unit-modulus gauge is nonzero. -/
theorem gauge_ne_zero_of_unit (z : ℂ) (unit : z * star z = 1) : z ≠ 0 :=
  (mul_ne_zero_iff.mp (unit.trans_ne one_ne_zero)).1

/-- The conjugate of a unit-modulus gauge is its inverse. -/
theorem star_eq_inv_of_unitGauge (z : ℂ) (unit : z * star z = 1) : star z = z⁻¹ :=
  eq_inv_of_mul_eq_one_right unit

/-- Eigenvalues are bounded by the gauged row sum. -/
theorem norm_eigenvalue_le_gauged_rowSum (H : Matrix X X ℂ) (A : Matrix X X ℝ)
    (phase : X → ℂ) (unit : ∀ x, phase x * star (phase x) = 1)
    (read : ∀ x y, H x y = phase x * (A x y : ℂ) * star (phase y))
    (radius : ℝ) (nonnegative : ∀ x y, 0 ≤ A x y) (rowSum : ∀ x, ∑ y, A x y = radius)
    (value : ℂ) (u : X → ℂ) (live : u ≠ 0)
    (eigen : H.mulVec u = value • u) : ‖value‖ ≤ radius :=
  norm_eigenvalue_le_similarity_rowSum H A phase (fun x => gauge_ne_zero_of_unit _ (unit x))
    (fun x y => by rw [← star_eq_inv_of_unitGauge _ (unit y),read]) radius
    nonnegative rowSum value u live eigen

/-- A vector is an eigenvector of the gauged matrix at the row sum exactly when `star (phase x) * u
    x` is constant on each component. -/
theorem gaugedRowSumEigenvector_iff
    (H : Matrix X X ℂ) (A : Matrix X X ℝ)
    (phase : X → ℂ) (unit : ∀ x, phase x * star (phase x) = 1)
    (read : ∀ x y, H x y = phase x * (A x y : ℂ) * star (phase y))
    (component : X → I) (radius : ℝ)
    (nonnegative : ∀ x y, 0 ≤ A x y) (rowSum : ∀ x, ∑ y, A x y = radius)
    (support : ∀ x y, 0 < A x y ↔ component x = component y)
    (u : X → ℂ) :
    H.mulVec u = (radius : ℂ) • u ↔
      ∀ x y, component x = component y → star (phase x) * u x = star (phase y) * u y := by
  simp only [fun x => star_eq_inv_of_unitGauge _ (unit x)]
  exact similarityRowSumEigenvector_iff H A phase (fun x => gauge_ne_zero_of_unit _ (unit x))
    (fun x y => by rw [← star_eq_inv_of_unitGauge _ (unit y),read])
    component radius nonnegative rowSum support u

/-- The unit-phase case of the diagonal-similarity eigenspace. -/
def gaugedComponentEigenspaceEquiv
    (H : Matrix X X ℂ) (A : Matrix X X ℝ)
    (phase : X → ℂ) (unit : ∀ x, phase x * star (phase x) = 1)
    (read : ∀ x y, H x y = phase x * (A x y : ℂ) * star (phase y))
    (component : X → I) (onto : Function.Surjective component) (radius : ℝ)
    (nonnegative : ∀ x y, 0 ≤ A x y) (rowSum : ∀ x, ∑ y, A x y = radius)
    (support : ∀ x y, 0 < A x y ↔ component x = component y) :
    eigenspace (Matrix.toLin' H) (radius : ℂ) ≃ₗ[ℂ] (I → ℂ) :=
  similarityComponentEigenspaceEquiv H A phase (fun x => gauge_ne_zero_of_unit _ (unit x))
    (fun x y => by rw [← star_eq_inv_of_unitGauge _ (unit y),read]) component onto radius
    nonnegative rowSum support

end SymPlGH.Core
