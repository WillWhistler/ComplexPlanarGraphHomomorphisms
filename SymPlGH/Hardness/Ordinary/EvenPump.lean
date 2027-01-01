module

public import SymPlGH.Hardness.Ordinary.OddLines
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Algebra.Algebra.Subalgebra.IsSimpleOrder
public import Mathlib.Algebra.CharZero.Quotient
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Order.CauSeq.BigOperators
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Matrix.Reflection
public import Mathlib.FieldTheory.Minpoly.Finite
public import Mathlib.Geometry.Convex.ConvexSpace.ModuleTopology
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import Mathlib.LinearAlgebra.Eigenspace.ContinuousLinearMap
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.Logic.Equiv.Embedding
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.Filter.AtTopBot.ModEq
public import Mathlib.RingTheory.Adjoin.Dimension
public import Mathlib.RingTheory.Adjoin.Singleton
public import Mathlib.RingTheory.MvPolynomial.Tower
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.Algebra.Module.Simple
public import Mathlib.Topology.Algebra.Module.UniformConvergence
public import Mathlib.Topology.Algebra.SeparationQuotient.FiniteDimensional
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.Semicontinuity.Hemicontinuity

/-!
# Pumps in the even closure are singular

Corollary 31.5 (last sentences): an invertible
nonnegative positive semidefinite pump cannot have all its positive powers
in a matrix monoid whose invertible elements lie on finitely many lines.
Two powers are then proportional, so a positive power of the pump is
scalar and its positive eigenvalues coincide.

This replaces the exponential-sum irreducibility argument of the text by
the finiteness of lines for the even monoid
(`even_units_finite_lines`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open scoped Matrix ComplexOrder

variable {K : Type} [Field K] {X : Type} [Fintype X] [DecidableEq X]

/-- If the invertible elements of a set lie on finitely many lines and all
positive powers of an invertible `N` are in it, a positive power of `N` is
scalar. -/
theorem exists_pow_eq_smul_one {N : Matrix X X K} (hN : IsUnit N) (F : Finset (Matrix X X K))
    (hF : ∀ k : ℕ, ∃ G ∈ F, N ^ (k + 1) ∈ scalarLine G) :
    ∃ m : ℕ, 0 < m ∧ ∃ d : K, N ^ m = d • 1 := by
  classical
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨1, one_pos, 0, Subsingleton.elim _ _⟩
  choose G hG hline using hF
  let g : ℕ → F := fun k => ⟨G k, hG k⟩
  obtain ⟨a, b, hab, he⟩ := Finite.exists_ne_map_eq_of_infinite g
  have heq : G a = G b := congrArg Subtype.val he
  wlog hlt : a < b generalizing a b
  · exact this b a hab.symm he.symm heq.symm (lt_of_le_of_ne (not_lt.mp hlt) hab.symm)
  obtain ⟨c, hc⟩ := hline a
  obtain ⟨c', hc'⟩ := hline b
  have hNa : IsUnit (N ^ (a + 1)) := hN.pow _
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hc
    rw [hc] at hNa
    exact not_isUnit_zero hNa
  refine ⟨b - a, by omega, c' / c, ?_⟩
  obtain ⟨u, rfl⟩ := hN
  have hsplit : (u : Matrix X X K) ^ (b + 1) = (u : Matrix X X K) ^ (b - a) * (u : Matrix X X K) ^ (a + 1) := by
    rw [← pow_add]; congr 1; omega
  have key : (u : Matrix X X K) ^ (b - a) * (u : Matrix X X K) ^ (a + 1) =
      (c' / c) • (u : Matrix X X K) ^ (a + 1) := by
    rw [← hsplit, hc', hc, heq, smul_smul, div_mul_cancel₀ _ hc0]
  have hinv : (u : Matrix X X K) ^ (a + 1) * ((u ^ (a + 1))⁻¹ : (Matrix X X K)ˣ) = 1 := by
    rw [← Units.val_pow_eq_pow_val, Units.mul_inv]
  have := congrArg (· * (((u ^ (a + 1))⁻¹ : (Matrix X X K)ˣ) : Matrix X X K)) key
  simp only [Matrix.mul_assoc, hinv, Matrix.mul_one, Matrix.smul_mul] at this
  exact this

end SymPlGH.Hardness.Ordinary
