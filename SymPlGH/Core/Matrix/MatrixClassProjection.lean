module

public import SymPlGH.Core.Matrix.MatrixClassAverageRange
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Algebra.Algebra.Spectrum.Pi
public import Mathlib.Algebra.Algebra.Subalgebra.IsSimpleOrder
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Order.Module.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Pi
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.FieldTheory.Minpoly.Finite
public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import Mathlib.LinearAlgebra.Eigenspace.ContinuousLinearMap
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.RingTheory.Adjoin.Dimension
public import Mathlib.RingTheory.Adjoin.Singleton
public import Mathlib.RingTheory.Artinian.Algebra
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.MvPolynomial.Tower
public import Mathlib.Topology.ContinuousMap.Units
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Topology.Semicontinuity.Hemicontinuity

/-!
# The orthogonal projection onto class-constant vectors
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Core

open scoped Matrix BigOperators ComplexOrder

variable {I : Type*} [Fintype I]

/-- The mean of a class is unchanged by averaging that class again. -/
theorem matrixClassAverage_idempotent (classes : Setoid I) :
    matrixClassAverage classes * matrixClassAverage classes = matrixClassAverage classes := by
  classical
  let P := matrixClassAverage classes
  ext i j
  change (P * P) i j = P i j
  change (P *ᵥ fun k => P k j) i = P i j
  have constant (a b : I) (same : classes.r a b) : P a j = P b j := by
    have support : classes.r a j ↔ classes.r b j :=
      ⟨classes.trans (classes.symm same), classes.trans same⟩
    simp only [P, matrixClassAverage, matrixAverageClass_congr classes same, support]
  have fixed := (matrixClassAverage_map_mulVec_eq_self_iff (K := ℝ) classes _).mpr constant
  simpa only [P, Algebra.algebraMap_self, RingHom.coe_id, Matrix.map_id] using congrFun fixed i

/-- Averaging over an equivalence relation is self-adjoint. -/
theorem matrixClassAverage_isHermitian (classes : Setoid I) :
    (matrixClassAverage classes).IsHermitian := by
  classical
  apply Matrix.IsHermitian.ext
  intro i j
  by_cases same : classes.r i j
  · simp [matrixClassAverage, same, classes.symm same, matrixAverageClass_congr classes same]
  · have other : ¬ classes.r j i := fun rev => same (classes.symm rev)
    simp [matrixClassAverage, same, other]

/-- The class averaging matrix is positive semidefinite. -/
theorem matrixClassAverage_posSemidef (classes : Setoid I) :
    (matrixClassAverage classes).PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self (matrixClassAverage classes)
  rwa [(matrixClassAverage_isHermitian classes).eq, matrixClassAverage_idempotent] at h

/-- Averaging annihilates a vector precisely when all class sums vanish. -/
theorem matrixClassAverage_map_mulVec_eq_zero_iff {K : Type*} [Field K] [Algebra ℝ K]
    (classes : Setoid I) (v : I → K) :
    (matrixClassAverage classes).map (algebraMap ℝ K) *ᵥ v = 0 ↔
      ∀ i, ∑ j ∈ matrixAverageClass classes i, v j = 0 := by
  constructor
  · intro vanish i
    have positive : 0 < (matrixAverageClass classes i).card :=
      Finset.card_pos.mpr ⟨i, (mem_matrixAverageClass classes).mpr (classes.refl i)⟩
    have live : ((matrixAverageClass classes i).card : K) ≠ 0 := by
      rw [← map_natCast (algebraMap ℝ K)]
      exact (map_ne_zero (algebraMap ℝ K)).mpr (Nat.cast_ne_zero.mpr positive.ne')
    have mean := congrFun vanish i
    rw [matrixClassAverage_map_mulVec] at mean
    exact (mul_eq_zero.mp mean).resolve_left (inv_ne_zero live)
  · intro vanish
    funext i
    rw [matrixClassAverage_map_mulVec, vanish i, mul_zero]
    rfl

/-- The class average is Hermitian. -/
theorem matrixClassAverage_map_isHermitian (classes : Setoid I) :
    ((matrixClassAverage classes).map Complex.ofRealHom).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  have same := (matrixClassAverage_isHermitian classes).apply i j
  simpa [Matrix.map_apply] using congrArg Complex.ofReal same

/-- The class average is idempotent. -/
theorem matrixClassAverage_map_idempotent (classes : Setoid I) :
    let P := (matrixClassAverage classes).map Complex.ofRealHom
    P * P = P := by
  dsimp only
  rw [← Matrix.map_mul, matrixClassAverage_idempotent]

/-- Equality of the projection's quadratic value with the entire
squared norm forces the vector to be fixed. -/
theorem classProjection_mulVec_eq_self_of_quadratic [DecidableEq I]
    (classes : Setoid I) (v : I → ℂ)
    (value : star v ⬝ᵥ ((matrixClassAverage classes).map Complex.ofRealHom *ᵥ v) =
      star v ⬝ᵥ v) :
    (matrixClassAverage classes).map Complex.ofRealHom *ᵥ v = v := by
  let P := (matrixClassAverage classes).map Complex.ofRealHom
  let Q : Matrix I I ℂ := 1 - P
  have adj : Pᴴ = P := (matrixClassAverage_map_isHermitian classes).eq
  have square : P * P = P := matrixClassAverage_map_idempotent classes
  have positive : Q.PosSemidef := by
    have h := Matrix.posSemidef_conjTranspose_mul_self Q
    have squareQ : Qᴴ * Q = Q := by
      simp only [Q, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, adj,
        sub_mul, one_mul, mul_sub, mul_one, square, sub_self, sub_zero]
    rwa [squareQ] at h
  have zero : star v ⬝ᵥ (Q *ᵥ v) = 0 := by
    dsimp only [Q]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, value, sub_self]
  have kernel := positive.dotProduct_mulVec_zero_iff.mp zero
  rw [show Q = 1 - P from rfl, Matrix.sub_mulVec, Matrix.one_mulVec] at kernel
  exact (sub_eq_zero.mp kernel).symm

end SymPlGH.Core
