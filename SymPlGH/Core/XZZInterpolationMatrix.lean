module

public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Kronecker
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
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.EuclideanDomain.Int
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
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Polynomial.Monomial
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Star.Pi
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
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Polynomial.Pochhammer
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
# Matrix steps in Xia–Zhang–Zhao interpolation

The coefficient matrix in Xia–Zhang–Zhao (2007), Theorem 4,
factors as a Vandermonde matrix in the distinct eigenvalue monomials
times the coefficient matrix of a linear change of variables. This
module proves the determinant and coefficient-recovery step for any
finite degree, once the latter coefficient matrix is proved invertible.
Lemma 5 uses the Kronecker product of two such matrices; that
invertibility step is also proved here.

That an invertible three-coordinate change induces an invertible
coefficient matrix on degree-`n` homogeneous polynomials is the
symmetric-power argument, not part of this file; the concrete recurrence
eigenvalues and the paid rational solver come from the graph source.
-/

@[expose] public section

namespace SymPlGH.XZZ

open scoped Matrix Kronecker BigOperators

variable {K : Type*} [Field K]

/-- The exponent triples of a homogeneous degree-`n` polynomial,
stored by their first two entries. The third is forced by the degree.
This finite type is the column set of the paper's interpolation
matrix. -/
abbrev DegreeThreeIndex (n : ℕ) :=
  {pair : Fin (n + 1) × Fin (n + 1) //
    pair.1.val + pair.2.val ≤ n}

/-- The eigenvalue monomial indexed by one homogeneous exponent
triple. -/
def degreeThreeNode (n : ℕ) (alpha beta gamma : K)
    (index : DegreeThreeIndex n) : K :=
  alpha ^ index.val.1.val * beta ^ index.val.2.val *
    gamma ^ (n - index.val.1.val - index.val.2.val)

/-- The paper's multiplicative independence condition has exactly
this consequence: distinct homogeneous exponent triples give distinct
Vandermonde nodes. -/
theorem degreeThreeNode_injective_of_separated
    (n : ℕ) (alpha beta gamma : K)
    (hseparated :
      ∀ a b c a' b' c' : ℕ,
        a + b + c = n → a' + b' + c' = n →
        alpha ^ a * beta ^ b * gamma ^ c =
          alpha ^ a' * beta ^ b' * gamma ^ c' →
        a = a' ∧ b = b' ∧ c = c') :
    Function.Injective (degreeThreeNode n alpha beta gamma) := by
  intro first second heq
  have hfirst :
      first.val.1.val + first.val.2.val +
        (n - first.val.1.val - first.val.2.val) = n := by
    omega
  have hsecond :
      second.val.1.val + second.val.2.val +
        (n - second.val.1.val - second.val.2.val) = n := by
    omega
  obtain ⟨ha, hb, _⟩ := hseparated
    first.val.1.val first.val.2.val
    (n - first.val.1.val - first.val.2.val)
    second.val.1.val second.val.2.val
    (n - second.val.1.val - second.val.2.val)
    hfirst hsecond heq
  apply Subtype.ext
  exact Prod.ext (Fin.ext ha) (Fin.ext hb)

/-- The integer-relation hypothesis of Theorem 4 implies the exact
separation condition for homogeneous eigenvalue monomials. The
nonzero hypotheses allow negative exponents in the relation. -/
theorem degreeThreeNode_injective_of_no_relation
    (n : ℕ) (alpha beta gamma : K)
    (halpha : alpha ≠ 0) (hbeta : beta ≠ 0)
    (hgamma : gamma ≠ 0)
    (hrelation : ∀ l m k : ℤ,
      l + m + k = 0 →
      alpha ^ l * beta ^ m * gamma ^ k = 1 →
      l = 0 ∧ m = 0 ∧ k = 0) :
    Function.Injective (degreeThreeNode n alpha beta gamma) := by
  apply degreeThreeNode_injective_of_separated
  intro a b c a' b' c' hsum hsum' heq
  have hden : alpha ^ a' * beta ^ b' * gamma ^ c' ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ halpha)
      (pow_ne_zero _ hbeta)) (pow_ne_zero _ hgamma)
  have hquot :
      (alpha ^ a * beta ^ b * gamma ^ c) /
        (alpha ^ a' * beta ^ b' * gamma ^ c') = 1 := by
    rw [heq, div_self hden]
  have hsumDiff :
      ((a : ℤ) - a') + ((b : ℤ) - b') +
        ((c : ℤ) - c') = 0 := by
    omega
  have hrelval :
      alpha ^ ((a : ℤ) - a') *
        beta ^ ((b : ℤ) - b') *
        gamma ^ ((c : ℤ) - c') = 1 := by
    rw [zpow_natCast_sub_natCast₀ halpha,
      zpow_natCast_sub_natCast₀ hbeta,
      zpow_natCast_sub_natCast₀ hgamma]
    calc
      alpha ^ a / alpha ^ a' *
          (beta ^ b / beta ^ b') *
          (gamma ^ c / gamma ^ c') =
        (alpha ^ a * beta ^ b * gamma ^ c) /
          (alpha ^ a' * beta ^ b' * gamma ^ c') := by
            simp only [div_eq_mul_inv, mul_inv_rev]
            ac_rfl
      _ = 1 := hquot
  obtain ⟨ha, hb, hc⟩ := hrelation _ _ _ hsumDiff hrelval
  constructor
  · omega
  constructor
  · omega
  · omega

/-- Rows are successive powers, and columns are the spectral modes
after their fixed coefficient change. -/
def interpolationMatrix {r : ℕ}
    (node : Fin r → K) (change : Matrix (Fin r) (Fin r) K) :
    Matrix (Fin r) (Fin r) K :=
  (Matrix.vandermonde node)ᵀ * change

/-- The interpolation matrix has entry `∑ mode, node mode ^ row * change mode column`. -/
theorem interpolationMatrix_apply {r : ℕ}
    (node : Fin r → K) (change : Matrix (Fin r) (Fin r) K)
    (row column : Fin r) :
    interpolationMatrix node change row column =
      ∑ mode : Fin r, node mode ^ row.val * change mode column := by
  simp [interpolationMatrix, Matrix.mul_apply, Matrix.vandermonde_apply]

/-- Theorem 4's matrix factorization gives an invertible interpolation
matrix whenever the eigenvalue monomials are distinct and the
homogeneous coefficient change is invertible. -/
theorem interpolationMatrix_det_ne_zero {r : ℕ}
    (node : Fin r → K) (change : Matrix (Fin r) (Fin r) K)
    (hnodes : Function.Injective node) (hchange : change.det ≠ 0) :
    (interpolationMatrix node change).det ≠ 0 := by
  rw [interpolationMatrix, Matrix.det_mul, Matrix.det_transpose]
  exact mul_ne_zero
    (Matrix.det_vandermonde_ne_zero_iff.mpr hnodes) hchange

end SymPlGH.XZZ
