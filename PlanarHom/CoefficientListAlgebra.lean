/-
Adapted from `planar-homomorphisms-lean/PlanarHom/CoefficientListAlgebra.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Data.List.Enum
public import Mathlib.Tactic.Ring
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
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.NoZeroSMulDivisors.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Finsupp.Antidiagonal
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.ComputeDegree
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.TypeStar

/-! Polynomial coefficient lists over commutative rings, allowing zero divisors
and explicit trailing zeros. Synthetic division uses no division in the ring. -/

@[expose] public section

namespace PlanarHom.CoefficientListAlgebra
variable {R : Type} [CommRing R]

noncomputable def polynomial : List R → Polynomial R
  | [] => 0
  | c :: cs => Polynomial.C c + Polynomial.X * polynomial cs

def evaluate (b : R) (cs : List R) : R :=
  (cs.zipIdx.map (fun p => p.1 * b ^ p.2)).sum

theorem shifted_sum (b : R) (cs : List R) (j : ℕ) :
    ((cs.zipIdx j).map (fun p => p.1 * b ^ p.2)).sum =
      b ^ j * (polynomial cs).eval b := by
  induction cs generalizing j with
  | nil => simp [polynomial]
  | cons c cs ih =>
    simp only [List.zipIdx_cons, List.map_cons, List.sum_cons, ih, polynomial,
      Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_X, pow_succ]
    ring

theorem evaluate_eq (b : R) (cs : List R) :
    evaluate b cs = (polynomial cs).eval b := by
  simpa [evaluate] using shifted_sum b cs 0

@[simp] theorem evaluate_nil (b : R) : evaluate b [] = 0 := by simp [evaluate]

@[simp] theorem evaluate_cons (b c : R) (cs : List R) :
    evaluate b (c :: cs) = c + b * evaluate b cs := by
  simp [evaluate_eq, polynomial]

/-- The final zero is retained; this makes every output position an actual
indexed evaluation of a strict suffix of the input coefficient list. -/
def quotientCoefficients (b : R) (cs : List R) : List R :=
  cs.zipIdx.map (fun p => evaluate b (cs.drop (p.2 + 1)))

@[simp] theorem quotientCoefficients_nil (b : R) : quotientCoefficients b [] = [] := rfl

@[simp] theorem quotientCoefficients_cons (b c : R) (cs : List R) :
    quotientCoefficients b (c :: cs) = evaluate b cs :: quotientCoefficients b cs := by
  simp only [quotientCoefficients, List.zipIdx_cons, List.map_cons, Nat.zero_add,
    List.drop_succ_cons, List.drop_zero]
  congr 1
  rw [List.zipIdx_succ, List.map_map]
  rfl

@[simp] theorem quotientCoefficients_length (b : R) (cs : List R) :
    (quotientCoefficients b cs).length = cs.length := by
  simp [quotientCoefficients]

/-- Exact polynomial division identity over an arbitrary commutative ring. -/
theorem quotient_identity (b : R) (cs : List R) :
    (Polynomial.X - Polynomial.C b) * polynomial (quotientCoefficients b cs) =
      polynomial cs - Polynomial.C (evaluate b cs) := by
  induction cs with
  | nil => simp [polynomial]
  | cons c cs ih =>
    rw [quotientCoefficients_cons, polynomial, polynomial, evaluate_cons]
    rw [Polynomial.C_add, Polynomial.C_mul]
    calc
      _ = Polynomial.X * ((Polynomial.X - Polynomial.C b) *
        polynomial (quotientCoefficients b cs)) +
        (Polynomial.X - Polynomial.C b) * Polynomial.C (evaluate b cs) := by ring
      _ = _ := by rw [ih]; ring

/-- The executable suffix construction represents the library monic quotient. -/
theorem quotient_polynomial (b : R) (cs : List R) :
    polynomial (quotientCoefficients b cs) =
      polynomial cs /ₘ (Polynomial.X - Polynomial.C b) := by
  have h := Polynomial.X_sub_C_mul_divByMonic_eq_sub_modByMonic (polynomial cs) b
  rw [Polynomial.modByMonic_X_sub_C_eq_C_eval, ← evaluate_eq] at h
  have he := (quotient_identity b cs).trans h.symm
  have hd := congrArg (fun p : Polynomial R => p /ₘ (Polynomial.X - Polynomial.C b)) he
  simpa only [Polynomial.mul_divByMonic_cancel_left _ (Polynomial.monic_X_sub_C b)] using hd

end PlanarHom.CoefficientListAlgebra
