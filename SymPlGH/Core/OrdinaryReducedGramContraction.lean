module

public import SymPlGH.Core.ProjectiveFrame
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.RingTheory.SimpleRing.DivisionRing
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FieldSimp
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.BigOperators.Group.Finset.Indicator
public import Mathlib.Algebra.Category.ModuleCat.Subobject
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Ext
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.CategoryTheory.Category.GaloisConnection
public import Mathlib.CategoryTheory.Limits.Constructions.Pullbacks
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Fintype.Shrink
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Option
public import Mathlib.GroupTheory.Perm.Support.Finset.Card
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.TypeStar

/-!
# Reduced Gram factors of ordinary contraction

The conjugation in a finite coefficient field is an explicit ring
map. The dual-wire contraction uses the transpose of the second
tensor in the chosen ordinary bases.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open Matrix
open scoped BigOperators

variable {K A B X : Type*} [Field K]

/-- The Gram on the retained coordinate of an array. -/
def ordinaryReducedGram [Fintype A] (conjugate : K →+* K)
    (S : Matrix A X K) : Matrix X X K :=
  (S.map conjugate)ᵀ * S

/-- The contraction of an array with its conjugate in all indices. -/
def ordinarySquaredNorm [Fintype A] [Fintype X] (conjugate : K →+* K)
    (S : Matrix A X K) : K :=
  (ordinaryReducedGram conjugate S).trace

/-- The squared norm as a sum of products with conjugates. -/
theorem ordinarySquaredNorm_eq_sum [Fintype A] [Fintype X]
    (conjugate : K →+* K) (S : Matrix A X K) :
    ordinarySquaredNorm conjugate S = ∑ a, ∑ x, conjugate (S a x) * S a x := by
  unfold ordinarySquaredNorm ordinaryReducedGram
  simp only [trace, diag, Matrix.mul_apply, transpose_apply, map_apply]
  exact Finset.sum_comm

/-- With the actual conjugate embedding, the formal squared norm is
the sum of the complex squared moduli. -/
theorem ordinarySquaredNorm_map_eq_normSq [Fintype A] [Fintype X]
    (embed : K →+* ℂ) (conjugate : K →+* K)
    (hconj : ∀ z, embed (conjugate z) = star (embed z))
    (S : Matrix A X K) :
    embed (ordinarySquaredNorm conjugate S) =
      ((∑ a, ∑ x, Complex.normSq (embed (S a x)) : ℝ) : ℂ) := by
  rw [ordinarySquaredNorm_eq_sum, map_sum, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [map_sum, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [map_mul, hconj, mul_comm, Complex.star_def, Complex.mul_conj]

/-- The squared norm vanishes exactly for the zero matrix. -/
theorem ordinarySquaredNorm_eq_zero_iff [Fintype A] [Fintype X]
    (embed : K →+* ℂ) (conjugate : K →+* K)
    (hconj : ∀ z, embed (conjugate z) = star (embed z))
    (S : Matrix A X K) :
    ordinarySquaredNorm conjugate S = 0 ↔ S = 0 := by
  constructor
  · intro hzero
    have hc := ordinarySquaredNorm_map_eq_normSq embed conjugate hconj S
    rw [hzero, map_zero] at hc
    have hz : (∑ a, ∑ x, Complex.normSq (embed (S a x))) = 0 := by
      simpa only [Complex.zero_re, Complex.ofReal_re] using (congrArg Complex.re hc).symm
    ext a x
    have ha := (Finset.sum_eq_zero_iff_of_nonneg
      (fun a _ => Finset.sum_nonneg fun x _ => Complex.normSq_nonneg _)).mp hz a
        (Finset.mem_univ a)
    have hx := (Finset.sum_eq_zero_iff_of_nonneg
      (fun x _ => Complex.normSq_nonneg _)).mp ha x (Finset.mem_univ x)
    exact embed.injective ((Complex.normSq_eq_zero.mp hx).trans embed.map_zero.symm)
  · rintro rfl
    simp [ordinarySquaredNorm_eq_sum]

/-- Joining one wire gives the trace pairing of the unnormalized
reduced Grams, with the transpose at the dual side. -/
theorem ordinarySquaredNorm_join [Fintype A] [Fintype B] [Fintype X]
    (conjugate : K →+* K) (S : Matrix A X K) (T : Matrix B X K) :
    ordinarySquaredNorm conjugate (S * Tᵀ) =
      ((ordinaryReducedGram conjugate S) * (ordinaryReducedGram conjugate T)ᵀ).trace := by
  unfold ordinarySquaredNorm ordinaryReducedGram
  rw [Matrix.map_mul, transpose_mul, transpose_mul]
  change (((T.map conjugate) * (S.map conjugate)ᵀ) * (S * Tᵀ)).trace =
    (((S.map conjugate)ᵀ * S) * (Tᵀ * (T.map conjugate))).trace
  simp only [← Matrix.mul_assoc]
  rw [show ((T.map conjugate * (S.map conjugate)ᵀ) * S) * Tᵀ =
      (T.map conjugate) * (((S.map conjugate)ᵀ * S) * Tᵀ) by
    simp only [← Matrix.mul_assoc]]
  rw [trace_mul_comm]

/-- Normalize the trace of a Gram. This definition is total when the
trace vanishes. -/
def ordinaryTraceNormalize [Fintype X] (M : Matrix X X K) : Matrix X X K :=
  M.trace⁻¹ • M

/-- Trace-one normalization of a nonzero squared-norm array. -/
def normalizedOrdinaryReducedGram [Fintype A] [Fintype X]
    (conjugate : K →+* K) (S : Matrix A X K) : Matrix X X K :=
  (ordinarySquaredNorm conjugate S)⁻¹ • ordinaryReducedGram conjugate S

/-- The local joining factor depends only on the trace-normalized
one-port Grams. -/
theorem ordinarySquaredNorm_join_normalized [Fintype A] [Fintype B] [Fintype X]
    (conjugate : K →+* K) (S : Matrix A X K) (T : Matrix B X K)
    (hS : ordinarySquaredNorm conjugate S ≠ 0)
    (hT : ordinarySquaredNorm conjugate T ≠ 0) :
    ordinarySquaredNorm conjugate (S * Tᵀ) =
      ordinarySquaredNorm conjugate S * ordinarySquaredNorm conjugate T *
        ((normalizedOrdinaryReducedGram conjugate S) *
          (normalizedOrdinaryReducedGram conjugate T)ᵀ).trace := by
  rw [ordinarySquaredNorm_join]
  unfold normalizedOrdinaryReducedGram
  rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, trace_smul, trace_smul]
  simp only [smul_eq_mul]
  field_simp

/-- A fixed covector reads a normalized Gram in its own indexing. -/
theorem ordinarySquaredNorm_covector_normalized [Fintype A] [Fintype X]
    (conjugate : K →+* K) (S : Matrix A X K) (cup : Matrix Unit X K)
    (hcup : cup.map conjugate = cup)
    (hS : ordinarySquaredNorm conjugate S ≠ 0) :
    ordinarySquaredNorm conjugate (S * cupᵀ) =
      ordinarySquaredNorm conjugate S *
        (cup * normalizedOrdinaryReducedGram conjugate S * cupᵀ) () () := by
  rw [ordinarySquaredNorm_join]
  rw [show (ordinaryReducedGram conjugate cup)ᵀ = cupᵀ * cup by
    simp [ordinaryReducedGram, hcup, transpose_mul]]
  rw [← Matrix.mul_assoc, trace_mul_comm]
  unfold normalizedOrdinaryReducedGram
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply]
  simp only [smul_eq_mul, trace, diag, ← Matrix.mul_assoc]
  rw [show (Finset.univ : Finset Unit) = {()} by decide, Finset.sum_singleton]
  field_simp

end SymPlGH
