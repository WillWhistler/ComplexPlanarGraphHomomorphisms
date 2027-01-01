/-
Adapted from `planar-homomorphisms-lean/PlanarHom/TensorDenominatorProduct.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.List.Count
public import Batteries.Data.List.Pairwise
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Interval.Finset.SuccPred
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.TypeStar

/-! denominator product lemma for the integer tensor obstruction in §7.
For each prime, select exactly the denominators it divides. Coprimality prevents
cancellation by the selected numerators, so their full denominator product must
divide the original integer scalar. -/

@[expose] public section

noncomputable section
set_option autoImplicit false
open Classical
open scoped BigOperators
namespace PlanarHom.TensorDenominatorProduct
variable {I : Type} [Fintype I]

theorem product_dvd (n : ℕ) (a b : I → ℕ) (hc : ∀i,Nat.Coprime (a i) (b i))
    (hsub : ∀S : Finset I, (∏i∈S,b i) ∣ n*(∏i∈S,a i)) : (∏i,b i) ∣ n := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd n (∏i,b i)).mpr
  intro p k hp hpk
  let S : Finset I := Finset.univ.filter (fun i=>p ∣ b i)
  let T : Finset I := Finset.univ.filter (fun i=>¬p ∣ b i)
  have hsplit : (∏i∈S,b i)*(∏i∈T,b i)=∏i,b i :=
    Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i=>p ∣ b i) b
  have hpT : Nat.Coprime (p^k) (∏i∈T,b i) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro i hi
    exact (hp.coprime_pow_of_not_dvd (Finset.mem_filter.mp hi).2).symm
  have hselected : p^k ∣ ∏i∈S,b i := by
    rw [←hsplit] at hpk
    exact hpT.dvd_of_dvd_mul_right hpk
  have hpS : Nat.Coprime (p^k) (∏i∈S,a i) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro i hi
    apply Nat.Coprime.symm
    apply hp.coprime_pow_of_not_dvd
    intro hpa
    have hpb := (Finset.mem_filter.mp hi).2
    have hh := Nat.dvd_gcd hpa hpb
    have hcop : Nat.gcd (a i) (b i)=1 := hc i
    rw [hcop] at hh
    exact hp.ne_one (Nat.dvd_one.mp hh)
  exact hpS.dvd_of_dvd_mul_right (hselected.trans (hsub S))

end PlanarHom.TensorDenominatorProduct
