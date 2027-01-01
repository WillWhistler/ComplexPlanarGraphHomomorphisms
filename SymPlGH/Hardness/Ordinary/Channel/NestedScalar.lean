module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Abel
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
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
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Hom.TypeTags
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
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.LinearAlgebra.SesquilinearForm.Orthogonal
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.Localization.Integer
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

/-!
# Gram matrices with the rank-one equation

The matrix algebra of Lemma 32.7.

* `gram_smul_eq_of_rankOne`: for the Gram matrix `G(k,l) = ⟨x_k, x_l⟩` of a
  family of complex vectors, `|G(k,l)|² = G(k,k) G(l,l)` forces
  `G(l,l) x_k = G(l,k) x_l` (equality in Cauchy–Schwarz).
* `gram_sq_eq_smul`: if every nonzero entry of `G` satisfies the rank-one
  equation, the nonzero diagonal entries of `G` are one number `δ`, and the
  diagonal entries of `G²` at those indices are one number `δ₂`, then
  `G² = (δ₂ / δ) G`: the Gram vectors fall into classes of parallel vectors
  of one size.
* `eq_smul_of_sq_dot_eq`: equality in Cauchy–Schwarz for real vectors.
* `mul_self_eq_smul_of_fourth`: a real symmetric positive semidefinite `T`
  with `T⁴ = λ T²` satisfies `T² = √λ T`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Channel

open Matrix
open scoped BigOperators Matrix ComplexConjugate ComplexOrder

section Gram

variable {β κ : Type*} [Fintype β]

/-- The Gram entry `⟨x_k, x_l⟩`. -/
def gramOf (x : κ → β → ℂ) (k l : κ) : ℂ := star (x k) ⬝ᵥ x l

/-- A Gram matrix is conjugate symmetric. -/
theorem gramOf_swap (x : κ → β → ℂ) (k l : κ) : gramOf x l k = star (gramOf x k l) := by
  rw [gramOf, gramOf, star_dotProduct]

/-- A diagonal Gram entry is real. -/
theorem gramOf_self_star (x : κ → β → ℂ) (k : κ) : star (gramOf x k k) = gramOf x k k := by
  rw [← gramOf_swap]

/-- A vector with zero Gram norm is zero. -/
theorem eq_zero_of_gramOf_self (x : κ → β → ℂ) {k : κ} (h : gramOf x k k = 0) : x k = 0 :=
  dotProduct_star_self_eq_zero.mp h

/-- If a diagonal Gram entry vanishes, its whole row vanishes. -/
theorem gramOf_eq_zero_left (x : κ → β → ℂ) {k : κ} (h : gramOf x k k = 0) (l : κ) :
    gramOf x k l = 0 := by
  rw [gramOf, eq_zero_of_gramOf_self x h, star_zero, zero_dotProduct]

/-- If a diagonal Gram entry vanishes, its whole column vanishes. -/
theorem gramOf_eq_zero_right (x : κ → β → ℂ) {k : κ} (h : gramOf x k k = 0) (l : κ) :
    gramOf x l k = 0 := by
  rw [gramOf, eq_zero_of_gramOf_self x h, dotProduct_zero]

/-- **Equality in Cauchy–Schwarz**: the vector `G(l,l) x_k − G(l,k) x_l` has
squared norm `G(l,l) (G(k,k) G(l,l) − |G(k,l)|²)`. -/
theorem gram_smul_eq_of_rankOne (x : κ → β → ℂ) {k l : κ}
    (h : (Complex.normSq (gramOf x k l) : ℂ) = gramOf x k k * gramOf x l l) :
    gramOf x l l • x k = gramOf x l k • x l := by
  set Gkk := gramOf x k k
  set Gll := gramOf x l l
  set Gkl := gramOf x k l
  have hGll : star Gll = Gll := gramOf_self_star x l
  have hGlk : gramOf x l k = star Gkl := gramOf_swap x k l
  have norm : (Complex.normSq Gkl : ℂ) = star Gkl * Gkl := by
    rw [Complex.normSq_eq_conj_mul_self]; rfl
  rw [hGlk]
  set w := Gll • x k - star Gkl • x l
  have quad : star w ⬝ᵥ w = 0 := by
    simp only [w, star_sub, star_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, star_star]
    have e1 : star (x k) ⬝ᵥ x k = Gkk := rfl
    have e2 : star (x k) ⬝ᵥ x l = Gkl := rfl
    have e3 : star (x l) ⬝ᵥ x k = star Gkl := by rw [← hGlk]; rfl
    have e4 : star (x l) ⬝ᵥ x l = Gll := rfl
    rw [e1, e2, e3, e4, hGll]
    linear_combination (-Gll) * h + Gll * norm
  exact sub_eq_zero.mp (dotProduct_star_self_eq_zero.mp quad :)

/-- Under the rank-one equation, `G(k,l) G(l,m) = δ G(k,m)` when `G(l,l) = δ ≠ 0`. -/
theorem gram_mul_eq_of_rankOne (x : κ → β → ℂ) {k l : κ} (m : κ)
    (h : (Complex.normSq (gramOf x k l) : ℂ) = gramOf x k k * gramOf x l l) :
    gramOf x k l * gramOf x l m = gramOf x l l * gramOf x k m := by
  have e := gram_smul_eq_of_rankOne x h
  have e' := congrArg (fun v => star v ⬝ᵥ x m) e
  simp only [star_smul, smul_dotProduct, smul_eq_mul] at e'
  rw [gramOf_self_star, gramOf_swap x k l, star_star] at e'
  simpa only [gramOf] using e'.symm

/-- **The Gram square** (Section 32: equal positive diagonals of `A`
and of `A²` give `A² = c A`). -/
theorem gram_sq_eq_smul [Fintype κ] (x : κ → β → ℂ) {δ δ₂ : ℂ} (hδ : δ ≠ 0)
    (hr : ∀ k l, gramOf x k l ≠ 0 →
      (Complex.normSq (gramOf x k l) : ℂ) = gramOf x k k * gramOf x l l)
    (hd : ∀ k, gramOf x k k = 0 ∨ gramOf x k k = δ)
    (hd₂ : ∀ k, gramOf x k k ≠ 0 → ∑ l, gramOf x k l * gramOf x l k = δ₂) (k m : κ) :
    ∑ l, gramOf x k l * gramOf x l m = δ₂ / δ * gramOf x k m := by
  by_cases hk : gramOf x k k = 0
  · simp [gramOf_eq_zero_left x hk]
  have hkk : gramOf x k k = δ := (hd k).resolve_left hk
  -- every nonzero term of row `k` sits at an index with diagonal `δ`
  have term : ∀ m l, gramOf x k l * gramOf x l m =
      if gramOf x k l = 0 then 0 else δ * gramOf x k m := by
    intro m l
    split_ifs with h0
    · rw [h0, zero_mul]
    · have hl : gramOf x l l ≠ 0 := fun h => h0 (gramOf_eq_zero_right x h k)
      rw [gram_mul_eq_of_rankOne x m (hr k l h0), (hd l).resolve_left hl]
  set S : ℂ := ∑ l, (if gramOf x k l = 0 then (0 : ℂ) else 1)
  have sum : ∀ m, ∑ l, gramOf x k l * gramOf x l m = δ * gramOf x k m * S := by
    intro m
    rw [Finset.sum_congr rfl fun l _ => term m l, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs <;> simp
  have h₂ := hd₂ k hk
  rw [sum k, hkk] at h₂
  rw [sum m, ← h₂]
  field_simp

end Gram

/-- **Equality in Cauchy–Schwarz** for real vectors: if
`(u·v)² = (u·u)(v·v)`, then `(v·v) u = (u·v) v`. -/
theorem eq_smul_of_sq_dot_eq {ι : Type*} [Fintype ι] {u v : ι → ℝ}
    (h : (∑ i, u i * v i) ^ 2 = (∑ i, u i * u i) * ∑ i, v i * v i) :
    ∀ i, (∑ j, v j * v j) * u i = (∑ j, u j * v j) * v i := by
  set V := ∑ j, v j * v j
  set W := ∑ j, u j * v j
  have expand : ∑ i, (V * u i - W * v i) ^ 2 = V * (V * (∑ i, u i * u i) - W ^ 2) := by
    have : ∀ i, (V * u i - W * v i) ^ 2 = V ^ 2 * (u i * u i) - 2 * V * W * (u i * v i) +
        W ^ 2 * (v i * v i) := fun i => by ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  have zero : ∑ i, (V * u i - W * v i) ^ 2 = 0 := by
    rw [expand, h]; ring
  intro i
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (V * u j - W * v j))).mp zero i
    (Finset.mem_univ i)
  have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h0
  linarith

section Real

variable {β : Type*} [Fintype β] [DecidableEq β]

omit [DecidableEq β] in
/-- For a real symmetric `T`, `T² w = 0` forces `T w = 0`. -/
theorem mulVec_eq_zero_of_sq {T : Matrix β β ℝ} (hT : T.IsSymm) {w : β → ℝ}
    (h : (T * T) *ᵥ w = 0) : T *ᵥ w = 0 := by
  have e : w ⬝ᵥ ((T * T) *ᵥ w) = (T *ᵥ w) ⬝ᵥ (T *ᵥ w) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hT.eq]
  rw [h, dotProduct_zero] at e
  replace e := e.symm
  exact dotProduct_self_eq_zero.mp e

/-- A positive semidefinite matrix plus a positive scalar is injective. -/
theorem eq_zero_of_add_smul {T : Matrix β β ℝ} (hT : T.PosSemidef) {s : ℝ} (hs : 0 < s)
    {v : β → ℝ} (h : (T + s • (1 : Matrix β β ℝ)) *ᵥ v = 0) : v = 0 := by
  have q := hT.dotProduct_mulVec_nonneg v
  have e : v ⬝ᵥ ((T + s • (1 : Matrix β β ℝ)) *ᵥ v) = v ⬝ᵥ (T *ᵥ v) + s * (v ⬝ᵥ v) := by
    rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul]
  rw [h, dotProduct_zero] at e
  have hq : 0 ≤ v ⬝ᵥ (T *ᵥ v) := by simpa using q
  have hv : 0 ≤ v ⬝ᵥ v := by
    simp only [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have : v ⬝ᵥ v = 0 := by nlinarith
  exact dotProduct_self_eq_zero.mp this

/-- **`T⁴ = λ T²` gives `T² = √λ T`** for real symmetric positive semidefinite `T`. -/
theorem mul_self_eq_smul_of_fourth {T : Matrix β β ℝ} (hsym : T.IsSymm) (hT : T.PosSemidef)
    {lam : ℝ} (hlam : 0 ≤ lam) (h : T * T * (T * T) = lam • (T * T)) :
    T * T = Real.sqrt lam • T := by
  suffices key : ∀ s : ℝ, 0 ≤ s → s * s = lam → T * T = s • T from
    key _ (Real.sqrt_nonneg lam) (Real.mul_self_sqrt hlam)
  intro s hs0 hs2
  ext i j
  have col : ∀ v : β → ℝ, (T * T) *ᵥ v = s • (T *ᵥ v) := by
    intro v
    rcases hs0.eq_or_lt with h0 | hpos
    · -- `s = 0`: `T⁴ = 0`
      have hl : lam = 0 := by rw [← hs2, ← h0, mul_zero]
      have z4 : (T * T) *ᵥ ((T * T) *ᵥ v) = 0 := by
        rw [Matrix.mulVec_mulVec, h, hl, zero_smul, Matrix.zero_mulVec]
      have z3 : T *ᵥ ((T * T) *ᵥ v) = 0 := mulVec_eq_zero_of_sq hsym z4
      have z2 : (T * T) *ᵥ (T *ᵥ v) = 0 := by
        have : (T * T) *ᵥ (T *ᵥ v) = T *ᵥ ((T * T) *ᵥ v) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        rw [this, z3]
      have z1 : T *ᵥ (T *ᵥ v) = 0 := mulVec_eq_zero_of_sq hsym z2
      rw [← h0, zero_smul, ← Matrix.mulVec_mulVec, z1]
    · -- `s > 0`: `(T + s) T² (T − s) = 0`
      let w := (T * T) *ᵥ ((T - s • 1) *ᵥ v)
      have hw : (T + s • (1 : Matrix β β ℝ)) *ᵥ w = 0 := by
        have prod : (T + s • (1 : Matrix β β ℝ)) * (T * T) * (T - s • 1) =
            T * T * (T * T) - (s * s) • (T * T) := by
          simp only [add_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
            Matrix.mul_one, smul_smul, Matrix.mul_assoc]
          abel
        simp only [w, Matrix.mulVec_mulVec]
        rw [show (T + s • (1 : Matrix β β ℝ)) * (T * T * (T - s • 1)) =
            (T + s • (1 : Matrix β β ℝ)) * (T * T) * (T - s • 1) by simp only [Matrix.mul_assoc],
          prod, hs2, h, sub_self, Matrix.zero_mulVec]
      have w0 : w = 0 := eq_zero_of_add_smul hT hpos hw
      have t0 : T *ᵥ ((T - s • 1) *ᵥ v) = 0 := mulVec_eq_zero_of_sq hsym w0
      rw [Matrix.mulVec_mulVec, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one,
        Matrix.sub_mulVec, sub_eq_zero] at t0
      rw [t0, Matrix.smul_mulVec]
  have := congrFun (col (Pi.single j 1)) i
  simpa [Matrix.mulVec_single, Matrix.smul_apply] using this

end Real

end SymPlGH.Hardness.Ordinary.Channel
