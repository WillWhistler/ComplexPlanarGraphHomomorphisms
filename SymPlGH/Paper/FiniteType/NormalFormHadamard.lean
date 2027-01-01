module

public import Mathlib.LinearAlgebra.Matrix.Rank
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
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.Units.Opposite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.LocalizedModule.Submodule
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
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

attribute [local simp] Function.swap

/-!
# The quotient of a block is a square Hadamard matrix

Step 3 of the proof of the Normal form lemma, in matrix form. Let `K` be the
matrix of a block on representatives of the row classes and of the column
classes, with unimodular entries, `s` the column class sizes and `t` the row
class sizes. Orthogonality of the row classes reads `K diag(s) K* = D I` and
orthogonality of the column classes `Kᵀ diag(t) K̄ = E I`. Then `K` is
square, every column class has size `D / r` and every row class size `E / r`,
where `r` is the number of classes, and `K K* = r I`.
-/

namespace SymPlGH.Paper.FiniteType

open Matrix Complex

theorem conj_mul_self_of_norm_eq_one {z : ℂ} (h : ‖z‖ = 1) : (starRingEnd ℂ) z * z = 1 := by
  rw [Complex.conj_mul', h]; simp

theorem mul_conj_self_of_norm_eq_one {z : ℂ} (h : ‖z‖ = 1) : z * (starRingEnd ℂ) z = 1 := by
  rw [Complex.mul_conj', h]; simp

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

omit [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
theorem conjTranspose_mul_self_diag {K : Matrix ι κ ℂ} (hK : ∀ a b, ‖K a b‖ = 1) (b : κ) :
    (Kᴴ * K) b b = Fintype.card ι := by
  rw [Matrix.mul_apply, Finset.card_univ.symm, Finset.cast_card]
  exact Finset.sum_congr rfl fun a _ => conj_mul_self_of_norm_eq_one (hK a b)

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
theorem map_conj_mul_transpose_diag {K : Matrix ι κ ℂ} (hK : ∀ a b, ‖K a b‖ = 1) (a : ι) :
    (K.map (starRingEnd ℂ) * Kᵀ) a a = Fintype.card κ := by
  rw [Matrix.mul_apply, Finset.card_univ.symm, Finset.cast_card]
  exact Finset.sum_congr rfl fun b _ => conj_mul_self_of_norm_eq_one (hK a b)

/-- The quotient of a block is a square complex Hadamard matrix and its classes have one size on
each shore. -/
theorem hadamard_of_weighted_gram [Nonempty ι] (K : Matrix ι κ ℂ) (hK : ∀ a b, ‖K a b‖ = 1)
    (s : κ → ℕ) (t : ι → ℕ) (D E : ℕ) (hD : D ≠ 0) (hE : E ≠ 0)
    (hrow : K * diagonal (fun b => (s b : ℂ)) * Kᴴ = (D : ℂ) • 1)
    (hcol : Kᵀ * diagonal (fun a => (t a : ℂ)) * K.map (starRingEnd ℂ) = (E : ℂ) • 1) :
    Fintype.card ι = Fintype.card κ ∧ (∀ b, s b * Fintype.card ι = D) ∧
      (∀ a, t a * Fintype.card κ = E) ∧ K * Kᴴ = (Fintype.card ι : ℂ) • 1 := by
  have hD' : (D : ℂ) ≠ 0 := by exact_mod_cast hD
  have hE' : (E : ℂ) ≠ 0 := by exact_mod_cast hE
  set P : Matrix κ ι ℂ := (D : ℂ)⁻¹ • (diagonal (fun b => (s b : ℂ)) * Kᴴ) with hP
  set Q : Matrix ι κ ℂ := (E : ℂ)⁻¹ • (diagonal (fun a => (t a : ℂ)) * K.map (starRingEnd ℂ))
    with hQ
  have hKP : K * P = 1 := by
    rw [hP, Matrix.mul_smul, ← Matrix.mul_assoc, hrow, smul_smul, inv_mul_cancel₀ hD', one_smul]
  have hKQ : Kᵀ * Q = 1 := by
    rw [hQ, Matrix.mul_smul, ← Matrix.mul_assoc, hcol, smul_smul, inv_mul_cancel₀ hE', one_smul]
  have h1 : Fintype.card ι ≤ Fintype.card κ := by
    have := Matrix.rank_mul_le_left K P
    rw [hKP, Matrix.rank_one] at this
    exact this.trans (Matrix.rank_le_card_width K)
  have h2 : Fintype.card κ ≤ Fintype.card ι := by
    have := Matrix.rank_mul_le_left Kᵀ Q
    rw [hKQ, Matrix.rank_one] at this
    exact this.trans (Matrix.rank_le_card_width Kᵀ)
  have hcard : Fintype.card ι = Fintype.card κ := le_antisymm h1 h2
  have hPK : P * K = 1 := (mul_eq_one_comm_of_card_eq ι κ ℂ hcard).1 hKP
  have hQK : Q * Kᵀ = 1 := (mul_eq_one_comm_of_card_eq κ ι ℂ hcard.symm).1 hKQ
  have hs : ∀ b, (s b : ℂ) * Fintype.card ι = D := by
    intro b
    have := congrFun (congrFun hPK b) b
    rw [hP, Matrix.smul_mul, Matrix.mul_assoc, Matrix.smul_apply, diagonal_mul,
      conjTranspose_mul_self_diag hK, one_apply_eq, smul_eq_mul] at this
    field_simp at this
    exact this
  have ht : ∀ a, (t a : ℂ) * Fintype.card κ = E := by
    intro a
    have := congrFun (congrFun hQK a) a
    rw [hQ, Matrix.smul_mul, Matrix.mul_assoc, Matrix.smul_apply, diagonal_mul,
      map_conj_mul_transpose_diag hK, one_apply_eq, smul_eq_mul] at this
    field_simp at this
    exact this
  have hcι : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hdiag : diagonal (fun b => (s b : ℂ)) = ((D : ℂ) / Fintype.card ι) • 1 := by
    ext b b'
    simp only [diagonal_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs with hb
    · subst hb
      rw [mul_one, eq_div_iff hcι, hs]
    · rw [mul_zero]
  have hKK : K * Kᴴ = (Fintype.card ι : ℂ) • 1 := by
    rw [hdiag, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul] at hrow
    have := congrArg (fun A => ((Fintype.card ι : ℂ) / D) • A) hrow
    simp only [smul_smul] at this
    rw [div_mul_div_cancel₀ hD', div_self hcι, one_smul, div_mul_cancel₀ _ hD'] at this
    exact this
  refine ⟨hcard, fun b => ?_, fun a => ?_, hKK⟩
  · exact_mod_cast hs b
  · exact_mod_cast ht a

end SymPlGH.Paper.FiniteType
