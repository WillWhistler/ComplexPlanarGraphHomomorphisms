/-
Provenance. Copied from the `undec-formal` repository at revision
`360b06e0919b7e9a910fdee5caebb34b2a02ad22`:
* `Undec/Recognition/PolynomialCertificates.lean`, all declarations;
* `Undec/Recognition/PolynomialSearch.lean`, the section `Arithmetic`
  through `verifies_primrec` (the semidecision theorem is omitted).
Changes: module wrappers and project imports removed; namespace
`Undec.Recognition` renamed to `SymPlGH.Decision`. `ratEval`, `ratHorner` and
`ratVerifier` are new; they keep
`value_primrec` and `horner_primrec` private.
-/
module

public import SymPlGH.Decision.Lists
public import SymPlGH.Decision.Rational
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Computability.RE
public import Mathlib.Data.List.GetD
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.PrimitiveElement
public import Batteries.Data.List.Count
public import Mathlib.Algebra.Algebra.Subalgebra.IsSimpleOrder
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Star.Pi
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.List.Indexes
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.FieldTheory.Minpoly.Finite
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.Adjoin.Dimension
public import Mathlib.RingTheory.Adjoin.Singleton
public import Mathlib.RingTheory.Artinian.Algebra
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.MvPolynomial.Tower
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam

/-!
# Polynomial equations and certificates

`Equation R` is a list of coefficients paired with lists of variable indices;
repetition means a power and an empty product is one. A certificate for a
finite system gives a monic polynomial for a common primitive element, a
polynomial representative for each unknown and the quotients; it is checked at
finitely many points. `solvable_of_verifies` and `verifies_of_solvable` give
both directions over an algebraic closure. `ratEval`, `ratHorner` and
`ratVerifier` are the rational instances of the evaluator and the verifier.

Used for the polynomial leaves of the real tests, Lemmas 17.29 and 45.3.
-/

@[expose] public section

namespace SymPlGH.Decision.PolynomialCertificates

open Polynomial

/-- A sum of terms, each given by a coefficient and a list of variables. -/
abbrev Equation (R : Type) := List (R × List ℕ)

/-- A finite system of polynomial equations. -/
abbrev System (R : Type) := List (Equation R)

/-- The value of an equation at an assignment, with coefficients mapped by
`coeff` (Lemma 17.29). -/
def value {R S : Type} [Semiring R] [CommSemiring S] (coeff : R →+* S)
    (v : ℕ → S) (eq : Equation R) : S :=
  (eq.map fun term => coeff term.1 * (term.2.map v).prod).sum

/-- Coefficients below the leading one, unknowns, and equation quotients. -/
abbrev Certificate (R : Type) := List R × List (List R) × List (List R)

private noncomputable def poly {R : Type} [Semiring R] : List R → R[X]
  | [] => 0
  | a :: tail => C a + X * poly tail

/-- Evaluate a coefficient list starting at its constant term. -/
def horner {R : Type} [Semiring R] (x : R) (cs : List R) : R :=
  cs.foldr (fun a r => a + x * r) 0

private theorem eval_poly {R : Type} [CommSemiring R] (x : R) (cs : List R) :
    eval x (poly cs) = horner x cs := by
  induction cs with
  | nil => simp [poly, horner]
  | cons a cs ih => simp [poly, horner, show _ = _ from ih]

def below {R : Type} [Semiring R] (p : R[X]) (n : ℕ) : List R :=
  List.ofFn (fun i : Fin n => p.coeff i.val)

theorem below_getD {R : Type} [Semiring R] (p : R[X]) (n i : ℕ) :
    (below p n).getD i 0 = if i < n then p.coeff i else 0 := by
  by_cases h : i < n
  · have hi : i < (below p n).length := by simpa [below] using h
    rw [List.getD_eq_getElem _ _ hi, ite_eq_left h]
    exact List.getElem_ofFn ..
  · have hi : (below p n).length ≤ i := by simpa [below] using Nat.le_of_not_gt h
    rw [List.getD_eq_default _ _ hi, ite_eq_right h]

private noncomputable def modulus {R : Type} [Semiring R] (cs : List R) : R[X] := X ^ cs.length + poly cs

private theorem value_map {R S T : Type} [Semiring R] [CommSemiring S] [CommSemiring T]
    (f : R →+* S) (g : S →+* T) (v : ℕ → S) (eq : Equation R) :
    g (value f v eq) = value (g.comp f) (g ∘ v) eq := by
  simp only [value, map_list_sum, List.map_map, Function.comp_def, map_mul, map_list_prod,
    RingHom.comp_apply]

/-- A degree upper bound for both sides of the certificate identity. -/
def degreeBound {R : Type} (cert : Certificate R) (eq : Equation R) (j : ℕ) : ℕ :=
  cert.1.length + (cert.2.2.getD j []).length +
    (eq.map fun term => (term.2.map fun i => (cert.2.1.getD i []).length).sum).sum

variable {R : Type} [Field R] [CharZero R]

end SymPlGH.Decision.PolynomialCertificates

namespace SymPlGH.Decision.PolynomialCertificates

open Primrec

section Arithmetic

variable {R : Type} [CommSemiring R] [Primcodable R]

/-- Powers are primitive recursive when multiplication is. -/
theorem pow_primrec (mul : Primrec₂ ((· * ·) : R → R → R)) : Primrec₂ ((· ^ ·) : R → ℕ → R) := by
  refine (nat_rec (const 1) (mul.comp (snd.comp snd) fst).to₂).of_eq fun x n => ?_
  induction n with
  | zero => exact (pow_zero x).symm
  | succ _ ih => rw [pow_succ]; exact congrArg (· * x) ih

end Arithmetic

end SymPlGH.Decision.PolynomialCertificates

namespace SymPlGH.Decision

open Primrec PolynomialCertificates

attribute [local instance] ratPrimcodable

end SymPlGH.Decision
