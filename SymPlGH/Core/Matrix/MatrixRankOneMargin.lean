module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Tactic
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.List.Count
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.List.Indexes
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.LinearAlgebra.SesquilinearForm.Orthogonal
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.Localization.Integer
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.TypeStar

/-!
# A quadratic margin for central rank-one updates

Positive definiteness controls the rank-one term by the original
quadratic form. The resulting bound provides a lower margin before
entrywise rounding.
-/

@[expose] public section

namespace SymPlGH.Core

open Matrix
open scoped Classical BigOperators

/-- Cauchy-Schwarz for the real bilinear form of a positive-definite
finite matrix. -/
theorem matrix_posDef_weighted_cauchy_schwarz
    {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.PosDef) (vector normal : Fin n → ℝ) :
    (vector ⬝ᵥ (A *ᵥ normal)) ^ 2 ≤
      (vector ⬝ᵥ (A *ᵥ vector)) *
        (normal ⬝ᵥ (A *ᵥ normal)) := by
  by_cases hnormal : normal = 0
  · simp [hnormal]
  let cross := vector ⬝ᵥ (A *ᵥ normal)
  let quadratic := normal ⬝ᵥ (A *ᵥ normal)
  have hq : 0 < quadratic := by
    exact hA.dotProduct_mulVec_pos hnormal
  have htranspose : Aᵀ = A := by
    ext row column
    simpa [Matrix.transpose_apply] using
      (hA.1.apply row column)
  have hsym : normal ⬝ᵥ (A *ᵥ vector) = cross := by
    simpa [htranspose, cross] using
      (Matrix.dotProduct_transpose_mulVec A normal vector)
  have hnonneg := hA.posSemidef.dotProduct_mulVec_nonneg
    (vector - (cross / quadratic) • normal)
  simp only [star_trivial] at hnonneg
  simp only [mulVec_sub, mulVec_smul, sub_dotProduct,
    dotProduct_sub, smul_dotProduct, dotProduct_smul,
    smul_eq_mul] at hnonneg
  rw [hsym] at hnonneg
  dsimp [cross, quadratic] at *
  have hqne : (normal ⬝ᵥ (A *ᵥ normal)) ≠ 0 := ne_of_gt hq
  field_simp at hnonneg ⊢
  nlinarith

/-- The exact, unrounded central-cut shape at scale `factor`. -/
noncomputable def matrixRankOneShape
    {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (normal : Fin n → ℝ) (coefficient factor : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  let image := A *ᵥ normal
  let quadratic := normal ⬝ᵥ image
  fun row column =>
    factor * (A row column -
      coefficient / quadratic * image row * image column)

/-- The central rank-one update has the expected quadratic form. -/
theorem matrixRankOneShape_quadratic
    {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (normal vector : Fin n → ℝ)
    (coefficient factor : ℝ) :
    vector ⬝ᵥ
        (matrixRankOneShape A normal coefficient factor *ᵥ vector) =
      factor *
        (vector ⬝ᵥ (A *ᵥ vector) -
          coefficient /
            (normal ⬝ᵥ (A *ᵥ normal)) *
            (vector ⬝ᵥ (A *ᵥ normal)) ^ 2) := by
  let image := A *ᵥ normal
  let quadratic := normal ⬝ᵥ image
  let ratio := coefficient / quadratic
  have hrow (row : Fin n) :
      (matrixRankOneShape A normal coefficient factor *ᵥ vector) row =
        factor * ((A *ᵥ vector) row -
          ratio * image row * (vector ⬝ᵥ image)) := by
    change
      ∑ column : Fin n,
          factor * (A row column -
            ratio * image row * image column) *
            vector column = _
    simp only [mulVec, dotProduct]
    simp_rw [mul_sub, sub_mul]
    rw [Finset.sum_sub_distrib]
    simp only [Finset.mul_sum]
    ring_nf
    congr 1
    apply Finset.sum_congr rfl
    intro column _
    ring
  simp only [dotProduct]
  simp_rw [hrow]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib]
  have hsumA :
      (∑ row : Fin n,
        vector row * (factor * (A *ᵥ vector) row)) =
        factor * (vector ⬝ᵥ (A *ᵥ vector)) := by
    rw [dotProduct, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro row _
    ring
  have hsumB :
      (∑ row : Fin n,
        vector row *
          (factor *
            (ratio * image row *
              (vector ⬝ᵥ image)))) =
        factor * ratio *
          (vector ⬝ᵥ image) ^ 2 := by
    let scalar := factor * ratio *
      (vector ⬝ᵥ image)
    calc
      _ = ∑ row : Fin n,
          scalar *
            (vector row * image row) := by
        apply Finset.sum_congr rfl
        intro row _
        dsimp [scalar]
        ring
      _ = scalar *
          (vector ⬝ᵥ image) := by
        exact (Finset.mul_sum ..).symm
      _ = _ := by dsimp [scalar]; ring
  rw [hsumA, hsumB]
  dsimp only [ratio, quadratic, image, dotProduct, div_eq_mul_inv]
  ring

/-- A positive-definite shape with Euclidean margin `margin` retains
margin `factor * (1 - coefficient) * margin` after an exact rank-one
cut with `0 ≤ coefficient ≤ 1`. -/
theorem matrixRankOneShape_margin
    {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (normal : Fin n → ℝ) (coefficient factor margin : ℝ)
    (hA : A.PosDef)
    (hnormal : normal ≠ 0)
    (hcoefficient₀ : 0 ≤ coefficient)
    (hcoefficient₁ : coefficient ≤ 1)
    (hfactor : 0 ≤ factor)
    (hmargin : ∀ vector : Fin n → ℝ,
      margin * (∑ index : Fin n,
        vector index ^ 2) ≤
          vector ⬝ᵥ (A *ᵥ vector))
    (vector : Fin n → ℝ) :
    (factor * (1 - coefficient) * margin) *
        (∑ index : Fin n, vector index ^ 2) ≤
      vector ⬝ᵥ
        (matrixRankOneShape A normal coefficient factor *ᵥ vector) := by
  let q := normal ⬝ᵥ (A *ᵥ normal)
  let r := vector ⬝ᵥ (A *ᵥ vector)
  let s := vector ⬝ᵥ (A *ᵥ normal)
  have hq : 0 < q := hA.dotProduct_mulVec_pos hnormal
  have hcs : s ^ 2 ≤ r * q :=
    matrix_posDef_weighted_cauchy_schwarz A hA vector normal
  have hraw := matrixRankOneShape_quadratic A normal vector coefficient factor
  have hmargin' := hmargin vector
  have hscaled : coefficient / q * s ^ 2 ≤ coefficient * r := by
    calc
      coefficient / q * s ^ 2 =
          (coefficient * s ^ 2) / q := by ring
      _ ≤ coefficient * r :=
        (div_le_iff₀ hq).2 (by
          nlinarith [mul_nonneg hcoefficient₀
            (sub_nonneg.mpr hcs)])
  rw [hraw]
  change
    (factor * (1 - coefficient) * margin) *
        (∑ index : Fin n, vector index ^ 2) ≤
      factor * (r - coefficient / q * s ^ 2)
  calc
    _ = factor * (1 - coefficient) *
        (margin * ∑ index : Fin n,
          vector index ^ 2) := by ring
    _ ≤ factor * (1 - coefficient) * r :=
      mul_le_mul_of_nonneg_left hmargin'
        (mul_nonneg hfactor (sub_nonneg.mpr hcoefficient₁))
    _ = factor * (r - coefficient * r) := by ring
    _ ≤ factor * (r - coefficient / q * s ^ 2) :=
      mul_le_mul_of_nonneg_left
        (sub_le_sub_left hscaled r) hfactor

/-- In every dimension at least two, the exact central-cut rank-one
update retains at least one third of the input quadratic margin. -/
theorem matrix_central_cut_factor_ge_one_third
    (n : ℕ) (hn : 2 ≤ n) :
    (1 / 3 : ℝ) ≤
      ((2 * (n : ℝ) ^ 2 + 3) /
          (2 * (n : ℝ) ^ 2)) *
        (1 - 2 / ((n : ℝ) + 1)) := by
  have hnreal : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hden : (0 : ℝ) < n + 1 := by linarith
  have hden2 : (0 : ℝ) < 2 * (n : ℝ) ^ 2 := by positivity
  have hbeta : (1 / 3 : ℝ) ≤ 1 - 2 / ((n : ℝ) + 1) := by
    have htwo : (2 : ℝ) / (n + 1) ≤ 2 / 3 := by
      apply (div_le_iff₀ hden).2
      nlinarith
    linarith
  have hgamma :
      (1 : ℝ) ≤
        (2 * (n : ℝ) ^ 2 + 3) /
          (2 * (n : ℝ) ^ 2) := by
    apply (le_div_iff₀ hden2).2
    linarith
  have hbeta0 :
      (0 : ℝ) ≤ 1 - 2 / ((n : ℝ) + 1) := by
    linarith
  calc
    (1 / 3 : ℝ) ≤
        1 - 2 / ((n : ℝ) + 1) := hbeta
    _ ≤
        ((2 * (n : ℝ) ^ 2 + 3) /
            (2 * (n : ℝ) ^ 2)) *
          (1 - 2 / ((n : ℝ) + 1)) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hgamma) hbeta0]

end SymPlGH.Core
