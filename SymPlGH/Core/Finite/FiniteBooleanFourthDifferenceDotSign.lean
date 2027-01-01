module

public import SymPlGH.Core.Finite.FiniteBooleanTwistedFourierPhase
public import SymPlGH.Core.Finite.FiniteGroupCopyQuadraticCoset
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Tactic.FinCases
public import SymPlGH.Util.SharedFacts
public import Batteries.Data.List.Count
public import Mathlib.Algebra.Algebra.Subalgebra.IsSimpleOrder
public import Mathlib.Algebra.Algebra.Subalgebra.Pointwise
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.CharZero.Quotient
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.CauSeq.BigOperators
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Group.Subgroup
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Order.Hom.Units
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Analysis.Asymptotics.Prod
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Filtered.Connected
public import Mathlib.CategoryTheory.Limits.Connected
public import Mathlib.CategoryTheory.Limits.Types.Images
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.List.Indexes
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Data.PNat.Prime
public import Mathlib.Data.ZMod.Units
public import Mathlib.Geometry.Convex.ConvexSpace.ModuleTopology
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.GroupTheory.Perm.ViaEmbedding
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.Filter.AtTopBot.ModEq
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.Adjoin.Dimension
public import Mathlib.RingTheory.Adjoin.Singleton
public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
public import Mathlib.RingTheory.Artinian.Algebra
public import Mathlib.RingTheory.ChainOfDivisors
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.Finiteness.Nakayama
public import Mathlib.RingTheory.FreeCommRing
public import Mathlib.RingTheory.MvPolynomial.Tower
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.RingTheory.PrincipalIdealDomainOfPrime
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.RingTheory.Valuation.IsTrivialOn
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.WithTopology

/-!
# Canonical Boolean dot sign for the fourth-difference source

This file specializes the abstract separating sign to
the literal coordinate space `Fin d → ZMod 2`.
-/

@[expose] public section

namespace SymPlGH.Core

open scoped BigOperators

/-- Canonical coordinate dot product over the two-element field. -/
def booleanDot (d : ℕ)
    (x y : Fin d → ZMod 2) : ZMod 2 :=
  ∑ i : Fin d, x i * y i

/-- The dot product is additive in its first argument. -/
theorem booleanDot_add_left (d : ℕ)
    (x y z : Fin d → ZMod 2) :
    booleanDot d (x + y) z =
      booleanDot d x z + booleanDot d y z := by
  simp [booleanDot, Pi.add_apply, add_mul,
    Finset.sum_add_distrib]

/-- The dot product is additive in its second argument. -/
theorem booleanDot_add_right (d : ℕ)
    (x y z : Fin d → ZMod 2) :
    booleanDot d x (y + z) =
      booleanDot d x y + booleanDot d x z := by
  simp [booleanDot, Pi.add_apply, mul_add,
    Finset.sum_add_distrib]

/-- The dot product with a unit vector reads a coordinate. -/
theorem booleanDot_single_right (d : ℕ)
    (x : Fin d → ZMod 2) (i : Fin d) :
    booleanDot d x (Pi.single i 1) = x i := by
  simp [booleanDot, Pi.single_apply,
    Finset.sum_ite_eq, Finset.sum_ite_eq']

theorem booleanNegOne_square :
    (-1 : ℂˣ) ^ 2 = 1 := by
  norm_num

/-- The exact `(-1)^(x·y)` pairing, valued in complex units. -/
def booleanDotSign (d : ℕ)
    (x y : Fin d → ZMod 2) : ℂˣ :=
  AddChar.zmodChar 2 booleanNegOne_square (booleanDot d x y)

/-- The Boolean dot sign is multiplicative in its first argument. -/
theorem booleanDotSign_add_left (d : ℕ)
    (x y z : Fin d → ZMod 2) :
    booleanDotSign d (x + y) z =
      booleanDotSign d x z * booleanDotSign d y z := by
  simp only [booleanDotSign, booleanDot_add_left,
    AddChar.map_add_eq_mul]

/-- The Boolean dot sign is multiplicative in its second argument. -/
theorem booleanDotSign_add_right (d : ℕ)
    (x y z : Fin d → ZMod 2) :
    booleanDotSign d x (y + z) =
      booleanDotSign d x y * booleanDotSign d x z := by
  simp only [booleanDotSign, booleanDot_add_right,
    AddChar.map_add_eq_mul]

/-- The dot sign with a unit vector is `(-1)` to the coordinate. -/
theorem booleanDotSign_single_right (d : ℕ)
    (x : Fin d → ZMod 2) (i : Fin d) :
    booleanDotSign d x (Pi.single i 1) =
      (-1 : ℂˣ) ^ (x i).val := by
  rw [booleanDotSign, booleanDot_single_right,
    AddChar.zmodChar_apply]

/-- The Boolean dot sign separates points. -/
theorem booleanDotSign_separates (d : ℕ)
    (x : Fin d → ZMod 2)
    (h : ∀ y, booleanDotSign d x y = 1) :
    x = 0 := by
  funext i
  change x i = 0
  have hi := h (Pi.single i (1 : ZMod 2))
  rw [booleanDotSign_single_right] at hi
  let b : ZMod 2 := x i
  have hcases : x i = 0 ∨ x i = 1 := by
    have hval : b.val = 0 ∨ b.val = 1 := by
      have hlt := ZMod.val_lt b
      omega
    rcases hval with hval | hval
    · left
      change b = 0
      rw [← ZMod.natCast_zmod_val b, hval]
      rfl
    · right
      change b = 1
      rw [← ZMod.natCast_zmod_val b, hval]
      rfl
  rcases hcases with hx | hx
  · exact hx
  · rw [hx] at hi
    have hneg : (-1 : ℂˣ) ≠ 1 := by
      intro heq
      have hv := congrArg Units.val heq
      norm_num at hv
    have hone : (1 : ZMod 2).val = 1 := rfl
    rw [hone, pow_one] at hi
    exact False.elim (hneg hi)

/-- Every element of `ZMod 2` is `0` or `1`. -/
alias booleanBit_zero_or_one := SymPlGH.Shared.booleanBit_zero_or_one

/-- Every Boolean vector is its own negative. -/
theorem booleanVector_two_eq_zero (d : ℕ)
    (x : Fin d → ZMod 2) : x + x = 0 := by
  funext i
  change x i + x i = 0
  calc
    x i + x i = (2 : ZMod 2) * x i := (two_mul (x i)).symm
    _ = 0 := by
      have hchar : (2 : ZMod 2) = 0 := by decide
      rw [hchar, zero_mul]

/-- The third derivative at zero is `1` or `-1`. -/
theorem booleanThirdDerivative_sign_cases
    (d : ℕ) (q : (Fin d → ZMod 2) → ℂˣ)
    (hfour : ∀ a b c e x,
      groupFourthDerivative q a b c e x = 1)
    (s t r : Fin d → ZMod 2) :
    groupThirdDerivative q s t r 0 = 1 ∨
      groupThirdDerivative q s t r 0 = -1 := by
  have hsq := groupThirdDerivative_sq_eq_one_boolean
    q (booleanVector_two_eq_zero d) hfour s t r
  have hsqC :
      ((groupThirdDerivative q s t r 0 : ℂˣ) : ℂ) ^ 2 = 1 := by
    simpa using congrArg Units.val hsq
  rcases (sq_eq_one_iff).mp hsqC with hone | hneg
  · left
    exact Units.val_injective hone
  · right
    exact Units.val_injective (by simpa using hneg)

/-- The coordinate of the hidden correction reads the third sign at
the corresponding standard basis vector. -/
noncomputable def booleanThirdKappa (d : ℕ)
    (q : (Fin d → ZMod 2) → ℂˣ)
    (s t : Fin d → ZMod 2) : Fin d → ZMod 2 :=
  fun i =>
    if groupThirdDerivative q s t (Pi.single i 1) 0 = 1
    then 0 else 1

/-- The dot sign of the third kappa with a unit vector is the third derivative there. -/
theorem booleanThirdKappa_single_sign
    (d : ℕ) (q : (Fin d → ZMod 2) → ℂˣ)
    (hfour : ∀ a b c e x,
      groupFourthDerivative q a b c e x = 1)
    (s t : Fin d → ZMod 2) (i : Fin d) :
    booleanDotSign d (booleanThirdKappa d q s t)
      (Pi.single i 1) =
        groupThirdDerivative q s t (Pi.single i 1) 0 := by
  rw [booleanDotSign_single_right]
  by_cases h : groupThirdDerivative q s t (Pi.single i 1) 0 = 1
  · simp [booleanThirdKappa, h]
  · have hneg : groupThirdDerivative q s t (Pi.single i 1) 0 =
        -1 := (booleanThirdDerivative_sign_cases d q hfour
          s t (Pi.single i 1)).resolve_left h
    simp [booleanThirdKappa, hneg,
      show (1 : ZMod 2).val = 1 by rfl]

/-- Characters of a finite Boolean coordinate group are determined
by their values on the standard basis. -/
theorem booleanCharacters_eq_of_single
    (d : ℕ)
    (f g : (Fin d → ZMod 2) → ℂˣ)
    (hfzero : f 0 = 1) (hgzero : g 0 = 1)
    (hfadd : ∀ x y, f (x + y) = f x * f y)
    (hgadd : ∀ x y, g (x + y) = g x * g y)
    (hbase : ∀ i : Fin d,
      f (Pi.single i 1) = g (Pi.single i 1))
    (x : Fin d → ZMod 2) : f x = g x := by
  classical
  have hterm (i : Fin d) :
      f (Pi.single i (x i)) = g (Pi.single i (x i)) := by
    rcases booleanBit_zero_or_one (x i) with hi | hi
    · simp [hi, hfzero, hgzero]
    · simpa only [hi] using hbase i
  have hsum :
      (∑ i : Fin d, Pi.single i (x i)) = x := by
    funext i
    simp only [Finset.sum_apply, Fintype.sum_pi_single]
  have hsumEq (s : Finset (Fin d)) :
      f (∑ i ∈ s, Pi.single i (x i)) =
        g (∑ i ∈ s, Pi.single i (x i)) := by
    induction s using Finset.induction_on with
    | empty => simp [hfzero, hgzero]
    | @insert i s hi ih =>
        simp only [Finset.sum_insert hi,
          hfadd, hgadd, hterm i, ih]
  rw [← hsum]
  exact hsumEq Finset.univ

/-- The explicit coordinate `κ` represents the full trilinear
third derivative, not just its basis values. -/
theorem booleanThirdKappa_represents
    (d : ℕ) (q : (Fin d → ZMod 2) → ℂˣ)
    (hfour : ∀ a b c e x,
      groupFourthDerivative q a b c e x = 1)
    (s t r : Fin d → ZMod 2) :
    booleanDotSign d (booleanThirdKappa d q s t) r =
      groupThirdDerivative q s t r 0 := by
  apply booleanCharacters_eq_of_single d
  · exact booleanSign_zero_right
      (booleanDotSign d) (booleanDotSign_add_right d) _
  · simp [groupThirdDerivative, groupFirstDerivative]
  · intro x y
    exact booleanDotSign_add_right d _ x y
  · intro x y
    exact groupThirdDerivative_add_third q hfour s t x y
  · intro i
    exact booleanThirdKappa_single_sign d q hfour s t i

/-- The dot sign character determines the vector. -/
theorem booleanDotSign_injective_left (d : ℕ)
    (x y : Fin d → ZMod 2)
    (h : ∀ z, booleanDotSign d x z =
      booleanDotSign d y z) : x = y := by
  have hsum : x + y = 0 := by
    apply booleanDotSign_separates d
    intro z
    rw [booleanDotSign_add_left d x y z, h z]
    have htwo := booleanDotSign_add_left d y y z
    rw [booleanVector_two_eq_zero d y] at htwo
    have hzero := booleanSign_zero_left
      (booleanDotSign d) (booleanDotSign_add_left d) z
    simpa [hzero, pow_two] using htwo.symm
  calc
    x = x + (y + y) := by rw [booleanVector_two_eq_zero, add_zero]
    _ = (x + y) + y := by abel
    _ = y := by rw [hsum, zero_add]

/-- The canonical dot pairing makes the coordinatewise third-sign
vector into the exact bilinear correction of the hidden-colour group. -/
noncomputable def canonicalBooleanKappa
    (d : ℕ) (q : (Fin d → ZMod 2) → ℂˣ)
    (hfour : ∀ a b c e x,
      groupFourthDerivative q a b c e x = 1) :
    BooleanKappa (Fin d → ZMod 2) :=
  booleanKappaOfThirdDerivative q
    (booleanVector_two_eq_zero d) hfour
    (booleanDotSign d)
    (booleanDotSign_add_left d)
    (booleanDotSign_injective_left d)
    (booleanThirdKappa d q)
    (booleanThirdKappa_represents d q hfour)

end SymPlGH.Core
