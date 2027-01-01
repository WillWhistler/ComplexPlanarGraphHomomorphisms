module

public import PlanarHom.Boolean
public import PlanarHom.ProductCompatibility
public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.Data.Nat.Factorization.Defs
public import Batteries.Data.List.Count
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Tactic.DSimpPercent

/-!
# A positive prime table for tied binary weights

The exponent of a distinct prime records the number of equal or unequal
coordinates assigned to its group. Product interpolation can consequently
replace each group weight by a prescribed scalar, including zero.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom.Boolean (Cube)
open PlanarHom.ProductCompatibility
open scoped BigOperators

variable {G : Type} {d : ℕ}

/-- The two weights of each group are shared by all its coordinates.
The second index is true on an equal pair of bits. -/
def tiedBinaryWeight {R : Type} [CommMonoid R]
    (group : Fin d → G) (weight : G × Bool → R) (x y : Cube d) : R :=
  ∏ i, weight (group i, decide (x i = y i))

/-- Monoid homomorphisms commute with tied binary weights. -/
theorem map_tiedBinaryWeight {R S : Type} [CommMonoid R] [CommMonoid S]
    (map : R →* S) (group : Fin d → G) (weight : G × Bool → R) (x y : Cube d) :
    map (tiedBinaryWeight group weight x y) =
      tiedBinaryWeight group (fun j => map (weight j)) x y := by
  exact map_prod map _ _

/-- A finite set of groups can use distinct primes for both outcomes. -/
theorem exists_tiedGridPrimes (G : Type) [Fintype G] :
    ∃ p : G × Bool → ℕ, (∀ j, (p j).Prime) ∧ Function.Injective p := by
  let _ : Infinite {p : ℕ // p.Prime} :=
    (Set.infinite_of_not_bddAbove Nat.not_bddAbove_setOfPred_prime).to_subtype
  let positions := (Fintype.equivFin (G × Bool)).toEmbedding
  let read : G × Bool → {p : ℕ // p.Prime} :=
    fun j => Infinite.natEmbedding _ (positions j).val
  have injective : Function.Injective read :=
    (Infinite.natEmbedding _).injective.comp (Fin.val_injective.comp positions.injective)
  exact ⟨fun j => (read j).val, fun j => (read j).property, Subtype.val_injective.comp injective⟩

variable [Fintype G]

private def tiedCount [DecidableEq G] (group : Fin d → G)
    (p : Cube d × Cube d) (j : G × Bool) : ℕ :=
  (Finset.univ.filter fun i => (group i, decide (p.1 i = p.2 i)) = j).card

private theorem tiedBinaryWeight_eq_prod_pow [DecidableEq G] {R : Type} [CommMonoid R]
    (group : Fin d → G) (weight : G × Bool → R) (p : Cube d × Cube d) :
    tiedBinaryWeight group weight p.1 p.2 =
      ∏ j, weight j ^ tiedCount group p j := by
  unfold tiedBinaryWeight
  rw [← Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := fun i => (group i, decide (p.1 i = p.2 i))) (fun _ _ => Finset.mem_univ _)]
  apply Finset.prod_congr rfl
  intro j _
  rw [tiedCount, ← Finset.prod_const]
  apply Finset.prod_congr rfl
  intro i hi
  exact congrArg weight (Finset.mem_filter.mp hi).2

private theorem wordProduct_eq_prod_pow [DecidableEq G] {R : Type} [CommMonoid R]
    (group : Fin d → G) (weight : G × Bool → R) (word : List (Cube d × Cube d)) :
    (word.map fun p => tiedBinaryWeight group weight p.1 p.2).prod =
      ∏ j, weight j ^ (word.map fun p => tiedCount group p j).sum := by
  induction word with
  | nil => simp
  | cons p word ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, ih, pow_add]
    rw [tiedBinaryWeight_eq_prod_pow, Finset.prod_mul_distrib]

private theorem factorization_tiedProduct [DecidableEq G] (prime : G × Bool → ℕ)
    (hprime : ∀ j, (prime j).Prime) (separate : Function.Injective prime)
    (count : G × Bool → ℕ) (j : G × Bool) :
    (∏ i, prime i ^ count i).factorization (prime j) = count j := by
  rw [Nat.factorization_prod (fun i _ => pow_ne_zero _ (hprime i).ne_zero),
    Finsupp.finsetSum_apply, Finset.sum_eq_single j]
  · rw [Nat.Prime.factorization_pow (hprime j), Finsupp.single_eq_same]
  · intro i _ different
    rw [Nat.Prime.factorization_pow (hprime i), Finsupp.single_eq_of_ne]
    exact fun equal => different (separate equal.symm)
  · intro missing
    exact (missing (Finset.mem_univ j)).elim

/-- Parallel interpolation from the same positive integer seed pays
any tied table over the current field. The target weights can vanish. -/
theorem tiedBinaryWeight_hasProductMaps {K : Type} [Field K] [CharZero K]
    (group : Fin d → G) (prime : G × Bool → ℕ)
    (hprime : ∀ j, (prime j).Prime) (separate : Function.Injective prime) (weight : G × Bool → K) :
    HasProductMaps
      (fun p : Cube d × Cube d => tiedBinaryWeight group (fun j => (prime j : K)) p.1 p.2)
      (fun p : Cube d × Cube d => tiedBinaryWeight group weight p.1 p.2) := by
  classical
  apply hasProductMaps_of_compatible
  intro xs ys _ _ _ same
  rw [wordProduct_eq_prod_pow, wordProduct_eq_prod_pow] at same ⊢
  have counts (j : G × Bool) : (xs.map fun p => tiedCount group p j).sum =
      (ys.map fun p => tiedCount group p j).sum := by
    have natSame :
        (∏ i, prime i ^ (xs.map fun p => tiedCount group p i).sum) =
          ∏ i, prime i ^ (ys.map fun p => tiedCount group p i).sum := by
      apply Nat.cast_injective (R := K)
      simpa only [Nat.cast_prod, Nat.cast_pow] using same
    simpa only [factorization_tiedProduct prime hprime separate] using
      congrArg (fun n : ℕ => n.factorization (prime j)) natSame
  exact Finset.prod_congr rfl (fun j _ => congrArg (weight j ^ ·) (counts j))

end SymPlGH.TwoSorted
