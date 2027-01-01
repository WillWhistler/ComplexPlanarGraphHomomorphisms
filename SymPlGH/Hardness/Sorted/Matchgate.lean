module

public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import SymPlGH.Hardness.Sorted.PumpExtremes
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuMatchgatePivotPfaffian

/-!
# Matchgate identities: the pair flip and the four-leg test

Theorem 2.6 and Lemma 27.15, on the
ordered identities `SymPlGH.Bridge.CaiFuMatchgateIdentities` (signatures on
subsets of ports, sign `(-1)^{#{d ∈ D, d < i}}`).

* `caiFuMatchgateIdentities_pairFlip` Lemma 27.15: `f + t f(· ∆ {j, j+1})`
  satisfies the identities when `f` does. With `Q(i)` the mixed product,
  `Q(j) = Q(j+1)`, and the signs of `D` and `D ∆ {j, j+1}` agree off
  `{j, j+1}`; the four memberships of `j, j+1` are checked by hand.
* `isFourMatchgate_of_caiFuMatchgateIdentities`: in characteristic zero a
  four-leg table satisfying the identities passes `IsFourMatchgate`, the
  interface of `PumpExtremes` (Corollary 29.8 and Lemma 29.9). Parity comes from
  `caiFuMatchgateIdentities_zero_of_odd_from_pivot`.

Translation and uniqueness from pairs are
`CaiFuMatchgateIdentities.translate` and
`caiFuMatchgateIdentities_eq_of_pivot`.
-/

@[expose] public section

namespace SymPlGH.Hardness.Sorted

open Finset SymPlGH.Bridge
open scoped symmDiff

variable {K : Type} [Field K] {n : ℕ}

/-- The sign `(-1)^{#{d ∈ D, d < i}}`. -/
def mgSign (D : Finset (Fin n)) (i : Fin n) : K := (-1) ^ (D.filter (· < i)).card

/-- The matchgate expression at the patterns `a, b`. -/
def mgExpr (f : Finset (Fin n) → K) (a b : Finset (Fin n)) : K :=
  ∑ i ∈ a ∆ b, mgSign (a ∆ b) i * f (a ∆ {i}) * f (b ∆ {i})

private theorem card_symmDiff_add (A B : Finset (Fin n)) :
    (A ∆ B).card + 2 * (A ∩ B).card = A.card + B.card := by
  have h1 : A ∆ B = (A \ B) ∪ (B \ A) := rfl
  have hd : Disjoint (A \ B) (B \ A) := disjoint_sdiff_sdiff
  rw [h1, card_union_of_disjoint hd]
  have hA := card_sdiff_add_card_inter A B
  have hB := card_sdiff_add_card_inter B A
  rw [inter_comm B A] at hB
  omega

private theorem neg_one_pow_card_symmDiff (A B : Finset (Fin n)) :
    ((-1 : K) ^ (A ∆ B).card) = (-1) ^ A.card * (-1) ^ B.card := by
  rw [← pow_add, ← card_symmDiff_add A B, pow_add, pow_mul]
  simp

private theorem filter_symmDiff' (A B : Finset (Fin n)) (p : Fin n → Prop) [DecidablePred p] :
    (A ∆ B).filter p = A.filter p ∆ B.filter p := by
  ext x
  simp only [mem_filter, mem_symmDiff]
  tauto

private theorem mgSign_symmDiff (D V : Finset (Fin n)) (i : Fin n) :
    (mgSign (D ∆ V) i : K) = mgSign D i * mgSign V i := by
  unfold mgSign
  rw [filter_symmDiff', neg_one_pow_card_symmDiff]

private theorem sum_univ_ite (D : Finset (Fin n)) (g : Fin n → K) :
    ∑ i ∈ D, g i = ∑ i, if i ∈ D then g i else 0 := by
  rw [← sum_filter]
  congr 1
  ext i
  simp
/-- The sum over a difference set, written over all positions. -/
theorem mgExpr_eq (f : Finset (Fin n) → K) (a b : Finset (Fin n)) :
    mgExpr f a b = ∑ i, if i ∈ a ∆ b then
      mgSign (a ∆ b) i * f (a ∆ {i}) * f (b ∆ {i}) else 0 := by
  rw [mgExpr, ← sum_filter]
  congr 1
  ext i
  simp


/-- Translation by a fixed set preserves every matchgate expression. -/
private theorem mgExpr_translate (f : Finset (Fin n) → K) (W a b : Finset (Fin n)) :
    mgExpr (fun s => f (s ∆ W)) a b = mgExpr f (a ∆ W) (b ∆ W) := by
  have hD : (a ∆ W) ∆ (b ∆ W) = a ∆ b := by
    rw [symmDiff_symmDiff_symmDiff_comm, symmDiff_self, symmDiff_bot]
  unfold mgExpr
  rw [hD]
  refine sum_congr rfl fun i _ => ?_
  rw [symmDiff_right_comm a W {i}, symmDiff_right_comm b W {i}]

private theorem pair_symmDiff_left {j j' : Fin n} (h : j ≠ j') : ({j, j'} : Finset (Fin n)) ∆ {j} = {j'} := by
  ext x
  simp only [mem_symmDiff, mem_insert, mem_singleton]
  constructor
  · rintro (⟨rfl | rfl, hx⟩ | ⟨rfl, hx⟩)
    · exact absurd rfl hx
    · rfl
    · exact absurd (Or.inl rfl) hx
  · rintro rfl
    exact Or.inl ⟨Or.inr rfl, fun e => h e.symm⟩

private theorem pair_symmDiff_right {j j' : Fin n} (h : j ≠ j') :
    ({j, j'} : Finset (Fin n)) ∆ {j'} = {j} := by
  rw [Finset.pair_comm, pair_symmDiff_left h.symm]

/-- The pair `{j, j+1}` of adjacent positions. -/
def adjPair (j j' : Fin n) : Finset (Fin n) := {j, j'}

section PairFlip

variable {j j' : Fin n} (hjj : j.val + 1 = j'.val)
include hjj

private theorem mgSign_adjPair_of_not_mem {i : Fin n} (hi : i ∉ adjPair j j') :
    (mgSign (adjPair j j') i : K) = 1 := by
  unfold mgSign adjPair at *
  simp only [mem_insert, mem_singleton, not_or] at hi
  have hne : j ≠ j' := fun e => by rw [e] at hjj; omega
  by_cases hlt : i < j
  · have : ({j, j'} : Finset (Fin n)).filter (· < i) = ∅ := by
      ext x
      simp only [mem_filter, mem_insert, mem_singleton, Finset.notMem_empty, iff_false, not_and]
      rintro (rfl | rfl) hx
      · exact absurd (lt_trans hx hlt) (lt_irrefl _)
      · have : x.val < j.val := lt_trans hx hlt
        omega
    rw [this, card_empty, pow_zero]
  · have hgt : j' < i := by
      have h1 : j.val ≤ i.val := Nat.le_of_not_lt hlt
      have h2 : i.val ≠ j.val := fun e => hi.1 (Fin.ext e)
      have h3 : i.val ≠ j'.val := fun e => hi.2 (Fin.ext e)
      show j'.val < i.val
      omega
    have : ({j, j'} : Finset (Fin n)).filter (· < i) = {j, j'} := by
      ext x
      simp only [mem_filter, mem_insert, mem_singleton, and_iff_left_iff_imp]
      rintro (rfl | rfl)
      · show x.val < i.val
        have : j'.val < i.val := hgt
        omega
      · exact hgt
    rw [this, card_pair hne]
    norm_num

private theorem mgSign_adjPair_left : (mgSign (adjPair j j') j : K) = 1 := by
  unfold mgSign adjPair
  have : ({j, j'} : Finset (Fin n)).filter (· < j) = ∅ := by
    ext x
    simp only [mem_filter, mem_insert, mem_singleton, Finset.notMem_empty, iff_false, not_and]
    rintro (rfl | rfl) hx
    · exact lt_irrefl _ hx
    · have : x.val < j.val := hx
      omega
  rw [this, card_empty, pow_zero]

private theorem mgSign_adjPair_right : (mgSign (adjPair j j') j' : K) = -1 := by
  unfold mgSign adjPair
  have hne : j ≠ j' := fun e => by rw [e] at hjj; omega
  have : ({j, j'} : Finset (Fin n)).filter (· < j') = {j} := by
    ext x
    simp only [mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, hx⟩
      · rfl
      · exact absurd hx (lt_irrefl _)
    · rintro rfl
      exact ⟨Or.inl rfl, show x.val < j'.val by omega⟩
  rw [this, card_singleton, pow_one]

/-- The sign at `j'` is the sign at `j` times the membership of `j`. -/
private theorem mgSign_succ (D : Finset (Fin n)) :
    (mgSign D j' : K) = mgSign D j * (if j ∈ D then -1 else 1) := by
  unfold mgSign
  have hsplit : D.filter (· < j') = D.filter (· < j) ∪ (if j ∈ D then {j} else ∅) := by
    ext x
    simp only [mem_filter, mem_union]
    split_ifs with hj
    · simp only [mem_singleton]
      constructor
      · rintro ⟨hx, hxl⟩
        by_cases hxj : x = j
        · exact Or.inr hxj
        · left
          refine ⟨hx, ?_⟩
          have h1 : x.val < j'.val := hxl
          have h2 : x.val ≠ j.val := fun e => hxj (Fin.ext e)
          show x.val < j.val
          omega
      · rintro (⟨hx, hxl⟩ | rfl)
        · exact ⟨hx, show x.val < j'.val by have : x.val < j.val := hxl; omega⟩
        · exact ⟨hj, show x.val < j'.val by omega⟩
    · simp only [Finset.notMem_empty, or_false]
      constructor
      · rintro ⟨hx, hxl⟩
        refine ⟨hx, ?_⟩
        have h1 : x.val < j'.val := hxl
        have h2 : x.val ≠ j.val := fun e => hj (by rw [← Fin.ext e]; exact hx)
        show x.val < j.val
        omega
      · rintro ⟨hx, hxl⟩
        exact ⟨hx, show x.val < j'.val by have : x.val < j.val := hxl; omega⟩
  rw [hsplit]
  split_ifs with hj
  · rw [card_union_of_disjoint (by simp), card_singleton, pow_succ]
  · rw [union_empty, mul_one]

/-- **(Lemma 27.15).** The pair flip `f + t f(· ∆ {j, j+1})` of a matchgate
is a matchgate. -/
theorem caiFuMatchgateIdentities_pairFlip {f : Finset (Fin n) → K}
    (hf : CaiFuMatchgateIdentities f) (t : K) :
    CaiFuMatchgateIdentities (fun s => f s + t * f (s ∆ adjPair j j')) := by
  classical
  have hne : j ≠ j' := fun e => by rw [e] at hjj; omega
  set V := adjPair j j' with hV
  have hid : ∀ a b, mgExpr f a b = 0 := hf
  intro a b
  show mgExpr (fun s => f s + t * f (s ∆ V)) a b = 0
  -- Expand the product of the two binomials.
  set D := a ∆ b with hDdef
  let Q : Fin n → K := fun i => f (a ∆ V ∆ {i}) * f (b ∆ {i}) + f (a ∆ {i}) * f (b ∆ V ∆ {i})
  have hexp : mgExpr (fun s => f s + t * f (s ∆ V)) a b =
      mgExpr f a b + t * (∑ i ∈ D, mgSign D i * Q i) + t ^ 2 * mgExpr f (a ∆ V) (b ∆ V) := by
    have h2 := mgExpr_translate f V a b
    unfold mgExpr at h2 ⊢
    rw [← h2, ← hDdef, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [Q]
    rw [symmDiff_right_comm a V {i}, symmDiff_right_comm b V {i}]
    ring
  -- The linear term is the sum of two identities at `D ∆ V`.
  have hlin : ∑ i ∈ D, mgSign D i * Q i = mgExpr f (a ∆ V) b + mgExpr f a (b ∆ V) := by
    have hD1 : (a ∆ V) ∆ b = D ∆ V := by rw [hDdef, symmDiff_right_comm]
    have hD2 : a ∆ (b ∆ V) = D ∆ V := by rw [hDdef, symmDiff_assoc]
    have hsum : mgExpr f (a ∆ V) b + mgExpr f a (b ∆ V) = ∑ i ∈ D ∆ V, mgSign (D ∆ V) i * Q i := by
      unfold mgExpr
      rw [hD1, hD2, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      simp only [Q]
      ring
    rw [hsum, sum_univ_ite D, sum_univ_ite (D ∆ V)]
    -- compare position by position off `V`, and by hand on `V`
    have hQ : Q j = Q j' := by
      simp only [Q, hV, adjPair]
      have e1 : a ∆ {j, j'} ∆ {j} = a ∆ {j'} := by rw [symmDiff_assoc, pair_symmDiff_left hne]
      have e2 : a ∆ {j, j'} ∆ {j'} = a ∆ {j} := by rw [symmDiff_assoc, pair_symmDiff_right hne]
      have e3 : b ∆ {j, j'} ∆ {j} = b ∆ {j'} := by rw [symmDiff_assoc, pair_symmDiff_left hne]
      have e4 : b ∆ {j, j'} ∆ {j'} = b ∆ {j} := by rw [symmDiff_assoc, pair_symmDiff_right hne]
      rw [e1, e2, e3, e4]
      ring
    have off : ∀ i, i ∉ V → (if i ∈ D then mgSign D i * Q i else 0) =
        (if i ∈ D ∆ V then mgSign (D ∆ V) i * Q i else 0) := by
      intro i hi
      have hmem : (i ∈ D ∆ V) ↔ i ∈ D := by
        rw [mem_symmDiff]; tauto
      rw [mgSign_symmDiff D V i, show (mgSign V i : K) = 1 from mgSign_adjPair_of_not_mem hjj hi,
        mul_one]
      simp only [hmem]
    rw [← Finset.add_sum_erase _ _ (mem_univ j), ← Finset.add_sum_erase _ _ (mem_univ j),
      ← Finset.add_sum_erase _ _ (mem_erase.mpr ⟨hne.symm, mem_univ j'⟩),
      ← Finset.add_sum_erase _ _ (mem_erase.mpr ⟨hne.symm, mem_univ j'⟩)]
    rw [sum_congr rfl fun i hi => off i (by
      simp only [mem_erase] at hi
      simp only [hV, adjPair, mem_insert, mem_singleton]
      tauto)]
    have hjV : j ∈ V := by simp [hV, adjPair]
    have hj'V : j' ∈ V := by simp [hV, adjPair]
    have mj : (j ∈ D ∆ V) ↔ ¬ j ∈ D := by rw [mem_symmDiff]; tauto
    have mj' : (j' ∈ D ∆ V) ↔ ¬ j' ∈ D := by rw [mem_symmDiff]; tauto
    have sj : (mgSign (D ∆ V) j : K) = mgSign D j := by
      rw [mgSign_symmDiff, hV, mgSign_adjPair_left hjj, mul_one]
    have sj' : (mgSign (D ∆ V) j' : K) = mgSign D j' * (-1) := by
      rw [mgSign_symmDiff, hV, mgSign_adjPair_right hjj]
    rw [sj', sj, mgSign_succ hjj D, ← hQ]
    simp only [mj, mj']
    by_cases h1 : j ∈ D <;> by_cases h2 : j' ∈ D <;> simp [h1, h2]
  rw [hexp, hlin, hid, hid, hid, hid]
  ring

end PairFlip

/-- A four-leg Boolean tensor read on subsets of `Fin 4`. -/
def subsetsOfFour (f : Bool → Bool → Bool → Bool → K) (s : Finset (Fin 4)) : K :=
  f (decide (0 ∈ s)) (decide (1 ∈ s)) (decide (2 ∈ s)) (decide (3 ∈ s))

private theorem mgSign_univ_four_zero : (mgSign (univ : Finset (Fin 4)) 0 : K) = 1 := by
  simp [mgSign]

private theorem mgSign_univ_four_one : (mgSign (univ : Finset (Fin 4)) 1 : K) = -1 := by
  rw [mgSign, show (univ.filter (· < (1 : Fin 4))).card = 1 by decide]
  ring

private theorem mgSign_univ_four_two : (mgSign (univ : Finset (Fin 4)) 2 : K) = 1 := by
  rw [mgSign, show (univ.filter (· < (2 : Fin 4))).card = 2 by decide]
  ring

private theorem mgSign_univ_four_three : (mgSign (univ : Finset (Fin 4)) 3 : K) = -1 := by
  rw [mgSign, show (univ.filter (· < (3 : Fin 4))).card = 3 by decide]
  ring

/-- **Arity four** (for Lemma 29.5): a matchgate satisfies the two four-leg
identities of `IsFourMatchgate`. -/
theorem isFourMatchgate_of_caiFuMatchgateIdentities [CharZero K]
    {f : Bool → Bool → Bool → Bool → K}
    (hf : CaiFuMatchgateIdentities (subsetsOfFour f)) : IsFourMatchgate f := by
  have hid : ∀ a b, mgExpr (subsetsOfFour f) a b = 0 := hf
  obtain ⟨p, hp⟩ : ∃ p : ℕ, ∀ s : Finset (Fin 4), s.card % 2 ≠ p % 2 → subsetsOfFour f s = 0 := by
    by_cases hz : ∀ s, subsetsOfFour f s = 0
    · exact ⟨0, fun s _ => hz s⟩
    · push Not at hz
      obtain ⟨P, hP⟩ := hz
      refine ⟨P.card, fun s hs =>
        caiFuMatchgateIdentities_zero_of_odd_from_pivot _ hf P s hP ?_⟩
      rw [Nat.odd_iff]
      have := card_symmDiff_add s P
      omega
  refine ⟨?_, ?_, ?_⟩
  · rcases Nat.mod_two_eq_zero_or_one p with h | h
    · left
      intro a b c d hpar
      have := hp ((({0} : Finset (Fin 4)).filter fun _ => a) ∪
        (({1} : Finset (Fin 4)).filter fun _ => b) ∪
        (({2} : Finset (Fin 4)).filter fun _ => c) ∪ (({3} : Finset (Fin 4)).filter fun _ => d))
      cases a <;> cases b <;> cases c <;> cases d <;> simp_all [parity4, subsetsOfFour]
    · right
      intro a b c d hpar
      have := hp ((({0} : Finset (Fin 4)).filter fun _ => a) ∪
        (({1} : Finset (Fin 4)).filter fun _ => b) ∪
        (({2} : Finset (Fin 4)).filter fun _ => c) ∪ (({3} : Finset (Fin 4)).filter fun _ => d))
      cases a <;> cases b <;> cases c <;> cases d <;> simp_all [parity4, subsetsOfFour]
  · have := hid {0} {1, 2, 3}
    have hD : ({0} : Finset (Fin 4)) ∆ {1, 2, 3} = univ := by decide
    rw [mgExpr, hD, Fin.sum_univ_four, mgSign_univ_four_zero, mgSign_univ_four_one,
      mgSign_univ_four_two, mgSign_univ_four_three] at this
    simp only [subsetsOfFour] at this
    simp (config := {decide := true}) at this
    linear_combination this
  · have := hid ∅ {0, 1, 2, 3}
    have hD : (∅ : Finset (Fin 4)) ∆ {0, 1, 2, 3} = univ := by decide
    rw [mgExpr, hD, Fin.sum_univ_four, mgSign_univ_four_zero, mgSign_univ_four_one,
      mgSign_univ_four_two, mgSign_univ_four_three] at this
    simp only [subsetsOfFour] at this
    simp (config := {decide := true}) at this
    linear_combination this

end SymPlGH.Hardness.Sorted
