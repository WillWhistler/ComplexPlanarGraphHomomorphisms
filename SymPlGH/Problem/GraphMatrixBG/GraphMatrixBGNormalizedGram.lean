module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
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
public import Mathlib.Algebra.Group.Units.Opposite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.LocalizedModule.Submodule
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.LinearAlgebra.Dimension.Localization
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.Finiteness.Lattice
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
# Positive normalized Gram tables for unrestricted graph hardness

Squaring the Gram entries and dividing by the product of their two
diagonal entries keeps a positive rational table. An entry is one
exactly on proportional input rows. This supplies a maximum strict
entry to select two colour classes by graph interpolation.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped BigOperators Matrix

/-- The entrywise square divided by the two diagonal factors. -/
def diagonalNormalizedSquare
    {d : ℕ} {K : Type*} [Field K] (A : Matrix (Fin d) (Fin d) K) :
    Matrix (Fin d) (Fin d) K :=
  fun i j => A i j ^ 2 / (A i i * A j j)

/-- The diagonally normalized square is symmetric. -/
theorem diagonalNormalizedSquare_symm
    {d : ℕ} {K : Type*} [Field K] (A : Matrix (Fin d) (Fin d) K)
    (symm : ∀ i j, A i j = A j i) (i j : Fin d) :
    diagonalNormalizedSquare A i j = diagonalNormalizedSquare A j i := by
  change A i j ^ 2 / (A i i * A j j) = A j i ^ 2 / (A j j * A i i)
  rw [symm i j, mul_comm (A i i)]

/-- Every diagonal entry of the diagonally normalized square is one. -/
theorem diagonalNormalizedSquare_self
    {d : ℕ} {K : Type*} [Field K] (A : Matrix (Fin d) (Fin d) K)
    (i : Fin d) (hne : A i i ≠ 0) :
    diagonalNormalizedSquare A i i = 1 := by
  simp [diagonalNormalizedSquare, pow_two, hne]

/-- Diagonal normalization commutes with the exact field embedding. -/
theorem diagonalNormalizedSquare_map
    {d : ℕ} {K L : Type*} [Field K] [Field L]
    (f : K →+* L) (A : Matrix (Fin d) (Fin d) K) :
    diagonalNormalizedSquare (A.map f) = (diagonalNormalizedSquare A).map f := by
  ext i j
  change f (A i j) ^ 2 / (f (A i i) * f (A j j)) = f (A i j ^ 2 / (A i i * A j j))
  rw [map_div₀, map_pow, map_mul]

private theorem rowGram_apply
    {d : ℕ} (M : Matrix (Fin d) (Fin d) ℚ) (i j : Fin d) :
    (M * M.transpose) i j = ∑ k, M i k * M j k := by
  simp [Matrix.mul_apply]

private theorem rowGram_symm
    {d : ℕ} (M : Matrix (Fin d) (Fin d) ℚ) (i j : Fin d) :
    (M * M.transpose) i j = (M * M.transpose) j i := by
  simp only [rowGram_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_comm]

/-- The row Gram matrix of a positive matrix is positive. -/
theorem bgRowGram_positive
    {d : ℕ} (M : Matrix (Fin d) (Fin d) ℚ)
    (hpositive : ∀ i j, 0 < M i j) (i j : Fin d) :
    0 < (M * M.transpose) i j := by
  rw [rowGram_apply]
  apply Finset.sum_pos
  · intro k _
    exact mul_pos (hpositive i k) (hpositive j k)
  · exact ⟨i, Finset.mem_univ i⟩

/-- Every normalized entry is positive and at most one. -/
theorem bgNormalizedGram_entry_bounds
    {d : ℕ} (M : Matrix (Fin d) (Fin d) ℚ)
    (hpositive : ∀ i j, 0 < M i j) (i j : Fin d) :
    0 < diagonalNormalizedSquare (M * M.transpose) i j ∧
      diagonalNormalizedSquare (M * M.transpose) i j ≤ 1 := by
  let A := M * M.transpose
  have hentry : 0 < A i j := bgRowGram_positive M hpositive i j
  have hden : 0 < A i i * A j j :=
    mul_pos (bgRowGram_positive M hpositive i i) (bgRowGram_positive M hpositive j j)
  refine ⟨div_pos (pow_pos hentry _) hden, (div_le_iff₀ hden).mpr ?_⟩
  simpa only [A, rowGram_apply, pow_two, one_mul] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (M i) (M j)

/-- An entry equal to one identifies two proportional rows of the
original positive matrix, with their positive rational scale. -/
theorem bgNormalizedGram_proportional_of_eq_one
    {d : ℕ} (M : Matrix (Fin d) (Fin d) ℚ)
    (hpositive : ∀ i j, 0 < M i j) (i j : Fin d)
    (heq : diagonalNormalizedSquare (M * M.transpose) i j = 1) :
    ∃ t : ℚ, 0 < t ∧ ∀ k, M j k = t * M i k := by
  let A := M * M.transpose
  have hii : 0 < A i i := bgRowGram_positive M hpositive i i
  have hjj : 0 < A j j := bgRowGram_positive M hpositive j j
  have hij : 0 < A i j := bgRowGram_positive M hpositive i j
  have hnorm : A i j ^ 2 = A i i * A j j := by
    change A i j ^ 2 / (A i i * A j j) = 1 at heq
    simpa only [one_mul] using (div_eq_iff (mul_ne_zero hii.ne' hjj.ne')).mp heq
  let t := A i j / A i i
  refine ⟨t, div_pos hij hii, ?_⟩
  have hsum : (∑ k, (M j k - t * M i k) ^ 2) = A j j - (2 * t) * A i j + t ^ 2 * A i i := by
    calc
      _ = ∑ k, ((M j k * M j k - (2 * t) * (M i k * M j k)) +
          t ^ 2 * (M i k * M i k)) := by
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          A, rowGram_apply]
  have hscalar : A j j - (2 * t) * A i j + t ^ 2 * A i i = 0 := by
    dsimp only [t]
    field_simp [hii.ne']
    linear_combination -hnorm
  rw [hscalar] at hsum
  intro k
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (M j k - t * M i k))).mp
    hsum k (Finset.mem_univ k)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hzero)

/-- The normalized Gram has identical rows whenever it has an entry one
between them. This is the equality condition used by the hub reduction. -/
theorem bgNormalizedGram_row_eq_of_eq_one
    {d : ℕ} (M : Matrix (Fin d) (Fin d) ℚ)
    (hpositive : ∀ i j, 0 < M i j) (i j : Fin d)
    (heq : diagonalNormalizedSquare (M * M.transpose) i j = 1) :
    diagonalNormalizedSquare (M * M.transpose) i =
      diagonalNormalizedSquare (M * M.transpose) j := by
  obtain ⟨t, ht, hrows⟩ := bgNormalizedGram_proportional_of_eq_one M hpositive i j heq
  let A := M * M.transpose
  have hrow (k : Fin d) : A j k = t * A i k := by
    simp only [A, rowGram_apply]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [hrows l, mul_assoc]
  have hdiag : A j j = t ^ 2 * A i i := by
    rw [hrow j, show A i j = A j i from rowGram_symm M i j, hrow i]
    ring
  funext k
  change A i k ^ 2 / (A i i * A k k) = A j k ^ 2 / (A j j * A k k)
  rw [hrow k, hdiag]
  field_simp [(bgRowGram_positive M hpositive i i).ne',
    (bgRowGram_positive M hpositive k k).ne', ht.ne']

/-- Rank at least two gives at least one strictly subunit entry. -/
theorem bgNormalizedGram_exists_strict_entry
    {d : ℕ} (M : Matrix (Fin d) (Fin d) ℚ)
    (hpositive : ∀ i j, 0 < M i j) (hrank : 2 ≤ M.rank) :
    ∃ i j, diagonalNormalizedSquare (M * M.transpose) i j < 1 := by
  by_contra! hnone
  have hd := hrank.trans (Matrix.rank_le_width M)
  let first : Fin d := ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) hd⟩
  have hrows (i : Fin d) :
      ∃ t : ℚ, 0 < t ∧ ∀ k, M i k = t * M first k :=
    bgNormalizedGram_proportional_of_eq_one M hpositive first i
      (le_antisymm (bgNormalizedGram_entry_bounds M hpositive first i).2 (hnone first i))
  choose factor _ hfactor using hrows
  have hfactorization : M = Matrix.vecMulVec factor (M first) := by
    ext i j
    exact hfactor i j
  have hle : M.rank ≤ 1 := hfactorization ▸ Matrix.rank_vecMulVec_le factor (M first)
  exact (not_le_of_gt (Nat.lt_of_lt_of_le Nat.one_lt_two hrank)) hle

/-- Select the largest weight strictly below one, together with its
physical ordered colour pair. The alphabet and this threshold are fixed. -/
theorem bgNormalizedGram_exists_max_strict_entry
    {d : ℕ} (M : Matrix (Fin d) (Fin d) ℚ)
    (hpositive : ∀ i j, 0 < M i j) (hrank : 2 ≤ M.rank) :
    let B := diagonalNormalizedSquare (M * M.transpose)
    ∃ s : ℚ, 0 < s ∧ s < 1 ∧ (∃ i j, B i j = s) ∧
      ∀ i j, B i j < 1 → B i j ≤ s := by
  let B := diagonalNormalizedSquare (M * M.transpose)
  let strict := Finset.univ.filter (fun p : Fin d × Fin d => B p.1 p.2 < 1)
  let candidates := strict.image (fun p => B p.1 p.2)
  obtain ⟨i, j, hij⟩ := bgNormalizedGram_exists_strict_entry M hpositive hrank
  change B i j < 1 at hij
  have hnonempty : candidates.Nonempty :=
    ⟨B i j, Finset.mem_image.mpr ⟨(i, j), by simp [strict, hij], rfl⟩⟩
  let s := candidates.max' hnonempty
  obtain ⟨⟨p, q⟩, hstrict, hvalue⟩ :=
    Finset.mem_image.mp (candidates.max'_mem hnonempty)
  have hlt : B p q < 1 := (Finset.mem_filter.mp hstrict).2
  change B p q = s at hvalue
  refine ⟨s, ?_, ?_, ⟨p, q, hvalue⟩, ?_⟩
  · rw [← hvalue]
    exact (bgNormalizedGram_entry_bounds M hpositive p q).1
  · rw [← hvalue]
    exact hlt
  intro x y hxy
  change B x y < 1 at hxy
  exact candidates.le_max' (B x y)
    (Finset.mem_image.mpr ⟨(x, y), by simp [strict, hxy], rfl⟩)

end SymPlGH.Problem.GraphMatrix
