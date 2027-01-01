module

public import SymPlGH.Core.Finite.FiniteLaurentSymbolicMinors
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.Algebra.Algebra.Subalgebra.IsSimpleOrder
public import Mathlib.Algebra.Algebra.Subalgebra.Pointwise
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.Algebra.Order.Group.Subgroup
public import Mathlib.Algebra.Order.Hom.Units
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Filtered.Connected
public import Mathlib.CategoryTheory.Limits.Connected
public import Mathlib.CategoryTheory.Limits.Types.Images
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.GroupTheory.Perm.ViaEmbedding
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.RingTheory.Adjoin.Dimension
public import Mathlib.RingTheory.Adjoin.Singleton
public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
public import Mathlib.RingTheory.Artinian.Algebra
public import Mathlib.RingTheory.ChainOfDivisors
public import Mathlib.RingTheory.Finiteness.Nakayama
public import Mathlib.RingTheory.FreeCommRing
public import Mathlib.RingTheory.MvPolynomial.Tower
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.RingTheory.PrincipalIdealDomainOfPrime
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.RingTheory.Valuation.IsTrivialOn

/-!
# Finite families of character lines on a torsion torus

A family of Laurent rows with distinct monomial exponents has all its
coefficient rows on one common line if each torsion specialization is
on some line from a fixed finite family. Roots of unity give infinite
sets of values for the coordinate polynomial identity theorem.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open scoped BigOperators

/-- A separably closed field of characteristic zero has infinitely many roots of unity. -/
theorem infinite_setOf_isOfFinOrder
    (K : Type*) [Field K] [CharZero K] [IsSepClosed K] :
    ({x : K | IsOfFinOrder x} : Set K).Infinite := by
  intro hfinite
  classical
  let _ := hfinite.fintype
  let n := Fintype.card {x : K | IsOfFinOrder x} + 1
  have hn : 0 < n := Nat.succ_pos _
  let _ : NeZero (n : K) := ⟨Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K n
  have horder : IsOfFinOrder ζ :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hζ.pow_eq_one⟩
  let roots : Fin n → {x : K | IsOfFinOrder x} :=
    fun i => ⟨ζ ^ i.val, horder.pow⟩
  have hinjective : Function.Injective roots := by
    intro i j hij
    apply Fin.ext
    exact hζ.pow_inj i.isLt j.isLt (congrArg Subtype.val hij)
  have hbound := Fintype.card_le_of_injective roots hinjective
  rw [Fintype.card_fin] at hbound
  exact Nat.not_succ_le_self _ hbound

end SymPlGH
