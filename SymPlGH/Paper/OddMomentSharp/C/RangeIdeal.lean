module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Analysis.Complex.Basic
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
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.Units.Opposite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Regular
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.List.Indexes
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.TypeStar
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.WithTopology

@[expose] public section

noncomputable section

/-!
# Spaces of matrices closed under products and the conjugate transpose

A space `S` of complex square matrices that is closed under products and under the conjugate transpose has a
left unit inside it: some `e ∈ S` with `e B = B` for every `B ∈ S` (`exists_leftUnit`). The unit is obtained from
the positive matrix `A = ∑ Bₖ Bₖᴴ` over a basis `Bₖ` of `S`: the kernels of the powers of a Hermitian matrix
agree, so its characteristic polynomial gives `A = A (A q(A))` for a polynomial `q`, and `e = (A q(A))ᴴ`.

Consequently a matrix whose range lies in the span of the ranges of the members of `S` is fixed by `e`
(`leftUnit_mul_of_range`). This is why the dimensions of the spans of the ranges of the maps into the
remainders, and not the dimensions of the spaces of maps, count the growth in the stable interval of
Lemma 43.8.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.OddMomentSharp

open Matrix Polynomial
open scoped ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### Hermitian matrices -/

/-- For a Hermitian matrix `A`, `A² N = 0` implies `A N = 0`. -/
theorem herm_mul_mul_eq_zero {A N : Matrix n n ℂ} (hA : Aᴴ = A) (h : A * (A * N) = 0) : A * N = 0 := by
  have h1 : (A * N)ᴴ * (A * N) = 0 := by
    rw [conjTranspose_mul, hA, Matrix.mul_assoc, h, Matrix.mul_zero]
  exact (Matrix.conjTranspose_mul_self_eq_zero).1 h1

/-- For a Hermitian matrix `A`, `A^(k+1) N = 0` implies `A N = 0`. -/
theorem herm_pow_mul_eq_zero {A : Matrix n n ℂ} (hA : Aᴴ = A) :
    ∀ (k : ℕ) {N : Matrix n n ℂ}, A ^ (k + 1) * N = 0 → A * N = 0
  | 0, N, h => by simpa using h
  | k + 1, N, h => by
    have h' : A ^ (k + 1) * (A * N) = 0 := by
      rw [← Matrix.mul_assoc, ← pow_succ]; exact h
    exact herm_mul_mul_eq_zero hA (herm_pow_mul_eq_zero hA k h')

/-- **A Hermitian matrix is absorbed by a polynomial in itself**: `A (A q(A)) = A` for some polynomial `q`. -/
theorem exists_absorb {A : Matrix n n ℂ} (hA : Aᴴ = A) : ∃ q : ℂ[X], A * (A * aeval A q) = A := by
  have hχ : A.charpoly ≠ 0 := (Matrix.charpoly_monic A).ne_zero
  obtain ⟨s, hs, hndvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd A.charpoly hχ 0
  set k := Polynomial.rootMultiplicity 0 A.charpoly
  rw [map_zero, sub_zero] at hs hndvd
  have hs0 : s.coeff 0 ≠ 0 := fun h => hndvd (Polynomial.X_dvd_iff.2 h)
  have hCH : A ^ k * aeval A s = 0 := by
    have := Matrix.aeval_self_charpoly A
    rw [hs, map_mul, map_pow, aeval_X] at this
    exact this
  have hAs : A * aeval A s = 0 := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · rw [hk, pow_zero, Matrix.one_mul] at hCH; rw [hCH, Matrix.mul_zero]
    · obtain ⟨j, hj⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [hj] at hCH
      exact herm_pow_mul_eq_zero hA j hCH
  have hsplit : aeval A s = A * aeval A s.divX + s.coeff 0 • (1 : Matrix n n ℂ) := by
    conv_lhs => rw [← Polynomial.X_mul_divX_add s]
    rw [map_add, map_mul, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]
  have h2 : A * (A * aeval A s.divX) = -(s.coeff 0 • A) := by
    rw [hsplit, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one] at hAs
    exact eq_neg_of_add_eq_zero_left hAs
  refine ⟨C (-(s.coeff 0)⁻¹) * s.divX, ?_⟩
  rw [map_mul, aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
    Matrix.mul_smul, h2, smul_neg, smul_smul, neg_mul, inv_mul_cancel₀ hs0, neg_one_smul, neg_neg]

/-! ### Sums of squares -/

/-- **A sum of the squares `Mₖ Mₖᴴ` vanishes only if every `Mₖ` does.** -/
theorem eq_zero_of_sum_mul_conjTranspose {ι : Type*} (s : Finset ι) (M : ι → Matrix n n ℂ)
    (h : ∑ k ∈ s, M k * (M k)ᴴ = 0) : ∀ k ∈ s, M k = 0 := by
  intro k hk
  ext i j
  have hdiag : ∑ k ∈ s, ∑ l, Complex.normSq (M k i l) = 0 := by
    have h1 := congrArg (fun P : Matrix n n ℂ => (P i i).re) h
    simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.zero_apply,
      Complex.zero_re, Complex.re_sum] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  have hk0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
    Finset.sum_nonneg fun l _ => Complex.normSq_nonneg (M k i l)).1 hdiag k hk
  have hl0 := (Finset.sum_eq_zero_iff_of_nonneg fun l _ =>
    Complex.normSq_nonneg (M k i l)).1 hk0 j (Finset.mem_univ j)
  rw [Matrix.zero_apply]
  exact Complex.normSq_eq_zero.1 hl0

/-! ### The left unit -/

variable (S : Submodule ℂ (Matrix n n ℂ))

theorem pow_succ_mem_of_mul_closed (hmul : ∀ B ∈ S, ∀ B' ∈ S, B * B' ∈ S) {A : Matrix n n ℂ} (hA : A ∈ S) :
    ∀ k : ℕ, A ^ (k + 1) ∈ S
  | 0 => by simpa using hA
  | k + 1 => by rw [pow_succ]; exact hmul _ (pow_succ_mem_of_mul_closed hmul hA k) _ hA

theorem mul_aeval_mem (hmul : ∀ B ∈ S, ∀ B' ∈ S, B * B' ∈ S) {A : Matrix n n ℂ} (hA : A ∈ S) (q : ℂ[X]) :
    A * aeval A q ∈ S := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, Matrix.mul_add]; exact S.add_mem hp hq
  | monomial k c =>
    rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
      ← pow_succ']
    exact S.smul_mem c (pow_succ_mem_of_mul_closed S hmul hA k)

/-- **A left unit inside a space of matrices closed under products and the conjugate transpose.** -/
theorem exists_leftUnit (hstar : ∀ B ∈ S, Bᴴ ∈ S) (hmul : ∀ B ∈ S, ∀ B' ∈ S, B * B' ∈ S) :
    ∃ e ∈ S, ∀ B ∈ S, e * B = B := by
  classical
  let b := Module.finBasis ℂ S
  let Bk : Fin (Module.finrank ℂ S) → Matrix n n ℂ := fun k => (b k : Matrix n n ℂ)
  have hBk : ∀ k, Bk k ∈ S := fun k => (b k).2
  set A : Matrix n n ℂ := ∑ k, Bk k * (Bk k)ᴴ with hAdef
  have hAS : A ∈ S := S.sum_mem fun k _ => hmul _ (hBk k) _ (hstar _ (hBk k))
  have hAh : Aᴴ = A := by
    rw [hAdef, conjTranspose_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [conjTranspose_mul, conjTranspose_conjTranspose]
  obtain ⟨q, hq⟩ := exists_absorb hAh
  refine ⟨(A * aeval A q)ᴴ, hstar _ (mul_aeval_mem S hmul hAS q), ?_⟩
  have heA : (A * aeval A q)ᴴ * A = A := by
    have := congrArg conjTranspose hq
    rwa [conjTranspose_mul, hAh] at this
  set e := (A * aeval A q)ᴴ
  have h0 : ∑ k ∈ Finset.univ, ((1 - e) * Bk k) * ((1 - e) * Bk k)ᴴ = 0 := by
    have h1 : (1 - e) * A = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, heA, sub_self]
    have h2 : (1 - e) * A * (1 - e)ᴴ = 0 := by rw [h1, Matrix.zero_mul]
    rw [← h2, hAdef, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
  have hk := eq_zero_of_sum_mul_conjTranspose Finset.univ _ h0
  have hek : ∀ k, e * Bk k = Bk k := fun k => by
    have := hk k (Finset.mem_univ k)
    rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at this
    exact this.symm
  intro B hB
  have hrep : B = ∑ k, b.repr ⟨B, hB⟩ k • Bk k := by
    have h := congrArg (Subtype.val : S → Matrix n n ℂ) (b.sum_repr ⟨B, hB⟩)
    rw [Submodule.coe_sum] at h
    simp only [Submodule.coe_smul] at h
    exact h.symm
  rw [hrep, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_smul, hek]

/-! ### Ranges -/

/-- The span of the ranges of the matrices of `S`. -/
def rangeSpan : Submodule ℂ (n → ℂ) := Submodule.span ℂ {v | ∃ B ∈ S, ∃ u, B *ᵥ u = v}

theorem rangeSpan_mono {S S' : Submodule ℂ (Matrix n n ℂ)} (h : S ≤ S') : rangeSpan S ≤ rangeSpan S' :=
  Submodule.span_mono fun _ ⟨B, hB, u, hu⟩ => ⟨B, h hB, u, hu⟩

theorem mulVec_mem_rangeSpan {B : Matrix n n ℂ} (hB : B ∈ S) (u : n → ℂ) : B *ᵥ u ∈ rangeSpan S :=
  Submodule.subset_span ⟨B, hB, u, rfl⟩

theorem finrank_rangeSpan_le : Module.finrank ℂ (rangeSpan S) ≤ Fintype.card n := by
  have := Submodule.finrank_le (rangeSpan S)
  rwa [Module.finrank_fintype_fun_eq_card] at this

/-- **A left unit of `S` fixes every matrix whose range lies in the span of the ranges of `S`.** -/
theorem leftUnit_mul_of_range {e : Matrix n n ℂ} (he : ∀ B ∈ S, e * B = B) {B' : Matrix n n ℂ}
    (h : ∀ u, B' *ᵥ u ∈ rangeSpan S) : e * B' = B' := by
  have key : ∀ v ∈ rangeSpan S, e *ᵥ v = v := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨B, hB, u, rfl⟩ := hv
      rw [Matrix.mulVec_mulVec, he B hB]
    | zero => exact Matrix.mulVec_zero e
    | add x y _ _ hx hy => rw [Matrix.mulVec_add, hx, hy]
    | smul c x _ hx => rw [Matrix.mulVec_smul, hx]
  apply Matrix.toLin'.injective
  refine LinearMap.ext fun u => ?_
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, key _ (h u)]

end SymPlGH.Paper.OddMomentSharp
