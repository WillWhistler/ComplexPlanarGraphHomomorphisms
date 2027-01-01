module

public import SymPlGH.Source.FinitePairing
public import Mathlib.Tactic

/-!
# Signs at paired boundary endpoints

A noninterleaving pairing pairs the strict interval between the two
ends of a pair internally. Consequently the two ends have opposite
signs in the alternating sum indexed by boundary ranks.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

variable {V : Type*} [LinearOrder V]

theorem matchingBoundaryInterval_even_of_noncrossing (ports : Finset V)
    (partner : ↥ports → ↥ports) (involutive : Function.Involutive partner)
    (fixedPointFree : ∀ p, partner p ≠ p)
    (noninterleave : ∀ first p : ↥ports, first < p → p < partner first →
      first < partner p ∧ partner p < partner first)
    (first : ↥ports) :
    Even (ports.filter (fun port => first.val < port ∧ port < (partner first).val)).card := by
  let interval := ports.filter (fun port => first.val < port ∧ port < (partner first).val)
  let lift (port : ↥interval) : ↥ports := ⟨port.val, (Finset.mem_filter.mp port.property).1⟩
  let restrict (port : ↥interval) : ↥interval :=
    ⟨(partner (lift port)).val, by
      obtain ⟨_, afterFirst, beforePartner⟩ := Finset.mem_filter.mp port.property
      exact Finset.mem_filter.mpr ⟨(partner (lift port)).property,
        noninterleave first (lift port) afterFirst beforePartner⟩⟩
  have restrict_inv : Function.Involutive restrict := by
    intro port
    exact Subtype.ext (congrArg (fun p : ↥ports => p.val) (involutive (lift port)))
  have restrict_ne (port : ↥interval) : restrict port ≠ port := by
    intro equal
    exact fixedPointFree (lift port) (congrArg lift equal)
  change Even interval.card
  rw [← Fintype.card_coe]
  exact SymPlGH.Source.FinitePairing.even_card_of_involutive_fixedPointFree
    restrict restrict_inv restrict_ne

theorem matchingBoundaryRank_sign_neg_of_even_interval {K : Type*} [Field K]
    (ports : Finset V) (a b : V) (a_mem : a ∈ ports) (ordered : a < b)
    (even : Even (ports.filter fun port => a < port ∧ port < b).card) :
    (-1 : K) ^ (ports.filter (· < b)).card = -(-1 : K) ^ (ports.filter (· < a)).card := by
  let before := ports.filter (· < a)
  let interval := ports.filter (fun port => a < port ∧ port < b)
  have split : ports.filter (· < b) = insert a (before ∪ interval) := by
    ext port
    rcases lt_trichotomy port a with less | equal | greater
    · simp [before, interval, less, less.trans ordered, ne_of_lt less, not_lt_of_ge less.le]
    · subst port
      simp [a_mem, ordered]
    · simp [before, interval, greater, ne_of_gt greater, not_lt_of_ge greater.le]
  have disjoint : Disjoint before interval := by
    apply Finset.disjoint_left.mpr
    intro port hBefore hInterval
    exact lt_asymm (Finset.mem_filter.mp hBefore).2 (Finset.mem_filter.mp hInterval).2.1
  have absent : a ∉ before ∪ interval := by simp [before, interval]
  have rank : (ports.filter (· < b)).card = before.card + interval.card + 1 := by
    rw [split, Finset.card_insert_of_notMem absent, Finset.card_union_of_disjoint disjoint]
  obtain ⟨pairs, parity⟩ := even
  change interval.card = pairs + pairs at parity
  have even_sign : (-1 : K) ^ (pairs + pairs) = 1 := by
    rw [← two_mul, pow_mul]
    simp
  rw [rank, parity, pow_succ, pow_add, even_sign, mul_one]
  ring

end SymPlGH.Algorithm.Pfaffian
