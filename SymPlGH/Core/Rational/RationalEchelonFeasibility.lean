module

public import SymPlGH.Core.Finite.FiniteRationalRowOperations
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Batteries.Data.List.Count
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.Units.Opposite
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.LocalizedModule.Submodule
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Set.Finite.Lemmas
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
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam

/-!
# Feasibility of a rational row-echelon certificate

A rectangular rational system with independent leading rows and
zero remaining coefficient rows is consistent exactly when the
remaining right-hand sides vanish. A nonzero square minor of the
leading rows supplies the independence certificate.
-/

@[expose] public section

namespace SymPlGH.Core

open scoped Classical

/-- A rectangular rational matrix of full row rank realizes every
right-hand side. -/
theorem rationalSystem_exists_of_fullRowRank
    {r n : ℕ} (A : Matrix (Fin r) (Fin n) ℚ)
    (b : Fin r → ℚ) (hrank : A.rank = r) :
    ∃ x : Fin n → ℚ, RationalSystem A b x := by
  have htop : LinearMap.range A.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    simpa [← Matrix.finrank_range_mulVecLin, Module.finrank_pi] using hrank
  obtain ⟨x, hx⟩ := LinearMap.range_eq_top.mp htop b
  refine ⟨x, ?_⟩
  intro row
  exact congrFun hx row

/-- Removing zero coefficient rows preserves rational matrix rank. -/
theorem rationalLeadingRows_rank_eq_of_zero_tail
    {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (hr : r ≤ m)
    (hzero : ∀ row : Fin m, r ≤ row.val →
      ∀ column : Fin n, A row column = 0) :
    (A.submatrix (Fin.castLE hr) id).rank = A.rank := by
  let leading : Matrix (Fin r) (Fin n) ℚ :=
    A.submatrix (Fin.castLE hr) id
  have hspan :
      Submodule.span ℚ (Set.range leading.row) =
        Submodule.span ℚ (Set.range A.row) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro value ⟨row, rfl⟩
      apply Submodule.subset_span
      exact ⟨Fin.castLE hr row, rfl⟩
    · apply Submodule.span_le.mpr
      rintro value ⟨row, rfl⟩
      by_cases hrow : row.val < r
      · let first : Fin r := ⟨row.val, hrow⟩
        have hcast : Fin.castLE hr first = row := Fin.ext rfl
        apply Submodule.subset_span
        refine ⟨first, ?_⟩
        change A.row (Fin.castLE hr first) = A.row row
        rw [hcast]
      · have hrow' : r ≤ row.val := by omega
        have hz : A.row row = 0 := by
          funext column
          exact hzero row hrow' column
        rw [hz]
        exact Submodule.zero_mem _
  rw [Matrix.rank_eq_finrank_span_row leading,
    Matrix.rank_eq_finrank_span_row A, hspan]

/-- A zero-tail echelon system of rank equal to its leading-row count
is consistent precisely when its inactive right-hand sides vanish. -/
theorem rationalSystem_exists_iff_zero_tail_of_rank
    {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (hr : r ≤ m)
    (hzero : ∀ row : Fin m, r ≤ row.val →
      ∀ column : Fin n, A row column = 0)
    (hrank : A.rank = r) :
    (∃ x : Fin n → ℚ, RationalSystem A b x) ↔
      ∀ row : Fin m, r ≤ row.val → b row = 0 := by
  constructor
  · rintro ⟨x, hx⟩ row hrow
    have hdot : rationalRowDot A x row = 0 := by
      simp [rationalRowDot, hzero row hrow]
    exact (hx row).symm.trans hdot
  · intro htail
    let leading : Matrix (Fin r) (Fin n) ℚ :=
      A.submatrix (Fin.castLE hr) id
    have hleadingRank : leading.rank = r := by
      rw [rationalLeadingRows_rank_eq_of_zero_tail A hr hzero]
      exact hrank
    obtain ⟨x, hx⟩ := rationalSystem_exists_of_fullRowRank
      leading (fun row => b (Fin.castLE hr row)) hleadingRank
    refine ⟨x, ?_⟩
    intro row
    by_cases hrow : row.val < r
    · let first : Fin r := ⟨row.val, hrow⟩
      have hcast : Fin.castLE hr first = row := Fin.ext rfl
      have hfirst := hx first
      simpa [leading, rationalRowDot, hcast] using hfirst
    · have hrow' : r ≤ row.val := by omega
      simp [rationalRowDot, hzero row hrow', htail row hrow']

end SymPlGH.Core
