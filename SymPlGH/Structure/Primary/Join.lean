module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.Group.Subgroup.Basic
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
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Logic.Embedding.Set
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.TypeStar

/-!
# Joining the odd primary factors

See Lemma 9.6. A finite set `S` of elements of a commutative monoid
(the distinct rows of the odd part, under entrywise multiplication) is
given with one exponent `f p` for each prime `p` of a finite set, such that
every element is the product of its `f p`-th powers. Suppose that for every
`p` the `f p`-th powers of `S` are closed under products, that their number
is a power of `p`, and that the fibres of `x ↦ x ^ f p` on `S` all have the
same size. Then `S` itself is closed under products and its size is the
product of the sizes of the primary images.

* `card_dvd_of_fibres`, `prod_dvd_of_primePowers`: the divisibilities of
  Lemma 9.6.
* `join_closed`: closure of `S` and its size.
-/

@[expose] public section

namespace SymPlGH.Structure.Primary

open scoped BigOperators

/-- Equal fibre sizes make the size of the image divide the size of the
source (Lemma 9.6). -/
theorem card_dvd_of_fibres {α β : Type*} [DecidableEq β] (S : Finset α) (g : α → β) (c : ℕ)
    (fibre : ∀ y ∈ S.image g, (S.filter fun x => g x = y).card = c) :
    (S.image g).card ∣ S.card := by
  refine ⟨c, ?_⟩
  rw [Finset.card_eq_sum_card_image g S, Finset.sum_congr rfl fibre, Finset.sum_const, smul_eq_mul]

/-- Powers of distinct primes, each dividing `n`, have their product dividing
`n`. -/
theorem prod_dvd_of_primePowers (P : Finset ℕ) (prime : ∀ p ∈ P, p.Prime) (N : ℕ → ℕ)
    (power : ∀ p ∈ P, ∃ k, N p = p ^ k) (n : ℕ) (divides : ∀ p ∈ P, N p ∣ n) :
    (∏ p ∈ P, N p) ∣ n := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | insert a P notMem ih =>
    rw [Finset.prod_insert notMem]
    have rest := ih (fun p hp => prime p (Finset.mem_insert_of_mem hp))
      (fun p hp => power p (Finset.mem_insert_of_mem hp))
      (fun p hp => divides p (Finset.mem_insert_of_mem hp))
    obtain ⟨k, hk⟩ := power a (Finset.mem_insert_self a P)
    have coprime : Nat.Coprime (N a) (∏ p ∈ P, N p) := by
      rw [hk]
      apply Nat.Coprime.prod_right
      intro p hp
      obtain ⟨j, hj⟩ := power p (Finset.mem_insert_of_mem hp)
      rw [hj]
      apply Nat.Coprime.pow
      exact (Nat.coprime_primes (prime a (Finset.mem_insert_self a P))
        (prime p (Finset.mem_insert_of_mem hp))).mpr (fun h => notMem (h ▸ hp))
    exact coprime.mul_dvd_of_dvd_of_dvd (divides a (Finset.mem_insert_self a P)) rest

/-- Lemma 9.6: the odd rows are closed under products, and their
number is the product of the numbers of primary rows. -/
theorem join_closed {M : Type*} [CommMonoid M] [DecidableEq M] (S : Finset M) (nonempty : S.Nonempty)
    (P : Finset ℕ) (prime : ∀ p ∈ P, p.Prime) (f : ℕ → ℕ)
    (recon : ∀ x ∈ S, x = ∏ p ∈ P, x ^ f p)
    (closure : ∀ p ∈ P, ∀ x ∈ S, ∀ y ∈ S, ∃ z ∈ S, z ^ f p = x ^ f p * y ^ f p)
    (power : ∀ p ∈ P, ∃ k, (S.image fun x => x ^ f p).card = p ^ k)
    (fibre : ∀ p ∈ P, ∃ c, ∀ y ∈ S.image (fun x => x ^ f p),
      (S.filter fun x => x ^ f p = y).card = c) :
    (∀ x ∈ S, ∀ y ∈ S, x * y ∈ S) ∧ S.card = ∏ p ∈ P, (S.image fun x => x ^ f p).card := by
  classical
  let image (p : ℕ) := S.image fun x => x ^ f p
  -- the tuple of primary parts
  let tuple : S → ((p : P) → image p.val) := fun x p => ⟨x.val ^ f p.val, Finset.mem_image_of_mem _ x.property⟩
  have injective : Function.Injective tuple := by
    intro x y same
    apply Subtype.ext
    rw [recon x.val x.property, recon y.val y.property]
    rw [← Finset.prod_attach P, ← Finset.prod_attach P (fun p => y.val ^ f p)]
    refine Finset.prod_congr rfl fun p _ => ?_
    exact congrArg Subtype.val (congrFun same p)
  have cardPi : Fintype.card ((p : P) → image p.val) = ∏ p ∈ P, (image p).card := by
    rw [Fintype.card_pi]
    simp only [Fintype.card_coe]
    exact Finset.prod_coe_sort P (fun p => (image p).card)
  have le : S.card ≤ ∏ p ∈ P, (image p).card := by
    have := Fintype.card_le_of_injective tuple injective
    rw [Fintype.card_coe, cardPi] at this
    exact this
  have dvd : (∏ p ∈ P, (image p).card) ∣ S.card :=
    prod_dvd_of_primePowers P prime (fun p => (image p).card) power S.card fun p hp => by
      obtain ⟨c, hc⟩ := fibre p hp
      exact card_dvd_of_fibres S _ c hc
  have equal : S.card = ∏ p ∈ P, (image p).card :=
    le_antisymm le (Nat.le_of_dvd (Finset.card_pos.mpr nonempty) dvd)
  have bijective : Function.Bijective tuple := by
    refine (Fintype.bijective_iff_injective_and_card tuple).mpr ⟨injective, ?_⟩
    rw [Fintype.card_coe, cardPi, equal]
  refine ⟨fun x hx y hy => ?_, equal⟩
  let target : (p : P) → image p.val := fun p =>
    ⟨x ^ f p.val * y ^ f p.val, by
      obtain ⟨z, hz, read⟩ := closure p.val p.property x hx y hy
      exact Finset.mem_image.mpr ⟨z, hz, read⟩⟩
  obtain ⟨z, hz⟩ := bijective.2 target
  have zpow (p : P) : z.val ^ f p.val = x ^ f p.val * y ^ f p.val :=
    congrArg Subtype.val (congrFun hz p)
  have : z.val = x * y := by
    rw [recon z.val z.property, ← Finset.prod_attach P, Finset.prod_congr rfl fun p _ => zpow p,
      Finset.prod_mul_distrib, Finset.prod_attach P (fun p => x ^ f p),
      Finset.prod_attach P (fun p => y ^ f p), ← recon x hx, ← recon y hy]
  rw [← this]
  exact z.property

end SymPlGH.Structure.Primary
