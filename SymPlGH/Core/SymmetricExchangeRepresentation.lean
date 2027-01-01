module

public import SymPlGH.Core.InvolutiveExchangeWords
public import Mathlib.Algebra.Group.Submonoid.Operations
public import Mathlib.GroupTheory.Coxeter.Basic
public import Mathlib.GroupTheory.Perm.ClosureSwap
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.GroupTheory.Perm.Support.Disjoint
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.List.Pairwise
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Simp
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Action.FunLike
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.Submodule.EqLocus
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Int.CharZero
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.GroupAction.FixedPoints
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.ToFun
public import Mathlib.Tactic.TypeStar

/-!
# Coherence of adjacent exchanges

Adjacent involutions with the braid and disjoint commutation laws
represent the permutation group of the ordered wires. The proof
identifies the type-A Coxeter group with that permutation group by
counting the insertion-word representatives.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Equiv

private theorem aba_commute_of_pow_two {G : Type*} [Monoid G] {a b : G}
    (ha : a * a = 1) (hb : b * b = 1) (hp : (a * b) ^ 2 = 1) :
    Commute a b := by
  change a * b = b * a
  have e := congrArg (fun x => a * x * b) hp
  simpa only [pow_two, mul_assoc, ← mul_assoc a a, ha, one_mul, ← mul_assoc b b, hb,
    mul_one] using e.symm

private theorem aba_braid_of_pow_three {G : Type*} [Monoid G] {a b : G}
    (ha : a * a = 1) (hb : b * b = 1) (hp : (a * b) ^ 3 = 1) :
    a * b * a = b * a * b := by
  have e : (a * b * a) * (b * a * b) = 1 := by
    simpa only [pow_succ, pow_zero, one_mul, mul_assoc] using hp
  have self : (b * a * b) * (b * a * b) = 1 := by
    simp only [mul_assoc, ← mul_assoc b b, hb, one_mul, ← mul_assoc a a, ha]
  calc
    a * b * a = (a * b * a) * (b * a * b) * (b * a * b) := by
      rw [mul_assoc (a * b * a), self, mul_one]
    _ = _ := by rw [e, one_mul]

private theorem pow_three_of_aba_braid {G : Type*} [Monoid G] {a b : G}
    (ha : a * a = 1) (hb : b * b = 1) (braid : a * b * a = b * a * b) :
    (a * b) ^ 3 = 1 := by
  calc
    (a * b) ^ 3 = (a * b * a) * (b * a * b) := by
      simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    _ = _ := by
      rw [braid]
      simp only [mul_assoc, ← mul_assoc b b, hb, one_mul, ← mul_assoc a a, ha]

private theorem typeA_entry {n : ℕ} (i j : Fin n) :
    (CoxeterMatrix.A n).M i j =
      if i = j then 1 else if j.val + 1 = i.val ∨ i.val + 1 = j.val then 3 else 2 :=
  rfl

theorem typeA_liftable {n : ℕ} {G : Type*} [Monoid G] (r : Fin n → G)
    (involutive : ∀ i, r i * r i = 1)
    (braid : ∀ i j, i.val + 1 = j.val → r i * r j * r i = r j * r i * r j)
    (far : ∀ i j, i.val + 1 < j.val → Commute (r i) (r j)) :
    CoxeterMatrix.IsLiftable (CoxeterMatrix.A (n := n)) r := by
  intro i j
  rw [typeA_entry]
  by_cases he : i = j
  · subst j
    simp [involutive]
  rw [ite_eq_right he]
  by_cases ha : j.val + 1 = i.val ∨ i.val + 1 = j.val
  · rw [ite_eq_left ha]
    apply pow_three_of_aba_braid (involutive i) (involutive j)
    rcases ha with ha | ha
    · exact (braid j i ha).symm
    · exact braid i j ha
  · rw [ite_eq_right ha]
    have hne : i.val ≠ j.val := fun h => he (Fin.ext h)
    have comm : Commute (r i) (r j) := by
      by_cases h : i.val < j.val
      · exact far i j (by omega)
      · exact (far j i (by omega)).symm
    rw [comm.mul_pow, pow_two, pow_two, involutive i, involutive j, one_mul]

/-- Exchange of neighbouring positions in an ordered set of wires. -/
def adjacentSwap {n : ℕ} (i : Fin n) : Perm (Fin (n + 1)) :=
  swap i.castSucc i.succ

theorem adjacentSwap_involutive {n : ℕ} (i : Fin n) :
    adjacentSwap i * adjacentSwap i = 1 :=
  Equiv.swap_mul_self _ _

theorem adjacentSwap_braid {n : ℕ} (i j : Fin n) (h : i.val + 1 = j.val) :
    adjacentSwap i * adjacentSwap j * adjacentSwap i =
      adjacentSwap j * adjacentSwap i * adjacentSwap j := by
  have mid : i.succ = j.castSucc := Fin.ext h
  let a := i.castSucc
  let b := j.castSucc
  let c := j.succ
  have hab : a ≠ b := fun eq => by
    have e := congrArg Fin.val eq
    dsimp only [a,b,Fin.val_castSucc] at e
    omega
  have hbc : b ≠ c := fun eq => by
    have e := congrArg Fin.val eq
    dsimp only [b,c,Fin.val_castSucc,Fin.val_succ] at e
    omega
  have hac : a ≠ c := fun eq => by
    have e := congrArg Fin.val eq
    dsimp only [a,c,Fin.val_castSucc,Fin.val_succ] at e
    omega
  simp only [adjacentSwap, mid]
  change swap a b * swap b c * swap a b = swap b c * swap a b * swap b c
  calc
    swap a b * swap b c * swap a b = swap b a * swap c b * swap b a := by
      rw [swap_comm b a, swap_comm c b]
    _ = swap a c := Equiv.swap_mul_swap_mul_swap hbc.symm hac.symm
    _ = _ := by rw [Equiv.swap_mul_swap_mul_swap hab hac, swap_comm c a]

theorem adjacentSwap_far {n : ℕ} (i j : Fin n) (h : i.val + 1 < j.val) :
    Commute (adjacentSwap i) (adjacentSwap j) := by
  apply Perm.Disjoint.commute
  apply Perm.disjoint_swap_swap
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true, ← Fin.val_ne_iff, Fin.val_castSucc, Fin.val_succ]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, not_false⟩ <;> omega

private theorem all_swaps_mem {n : ℕ} (S : Submonoid (Perm (Fin (n + 1))))
    (hs : ∀ i : Fin n, adjacentSwap i ∈ S) (a b : Fin (n + 1)) : swap a b ∈ S := by
  have ordered : ∀ k (a b : Fin (n + 1)), a.val + k = b.val → swap a b ∈ S := by
    intro k
    induction k with
    | zero =>
      intro a b eq
      rw [show a = b from Fin.ext (by omega), swap_self]
      exact S.one_mem
    | succ k ih =>
      intro a b eq
      let j : Fin n := ⟨a.val + k, by omega⟩
      have mid : swap j.castSucc b ∈ S := by
        have endpt : j.succ = b := Fin.ext (by dsimp [j]; omega)
        simpa only [adjacentSwap, endpt] using hs j
      exact SubmonoidClass.swap_mem_trans S (ih a j.castSucc rfl) mid
  rcases le_total a.val b.val with h | h
  · exact ordered (b.val - a.val) a b (by omega)
  · rw [swap_comm]
    exact ordered (a.val - b.val) b a (by omega)

/-- Adjacent transpositions generate the finite permutation monoid. -/
theorem adjacentSwap_closure (n : ℕ) :
    Submonoid.closure (Set.range (adjacentSwap (n := n))) = ⊤ := by
  apply top_unique
  intro σ _
  let S := Submonoid.closure (Set.range (adjacentSwap (n := n)))
  change σ ∈ S
  induction σ using Perm.swap_induction_on with
  | one => exact S.one_mem
  | swap_mul σ a b _ ih =>
    exact S.mul_mem (all_swaps_mem S (fun i => Submonoid.subset_closure ⟨i, rfl⟩) a b) (ih (Submonoid.mem_top σ))

abbrev TypeA (n : ℕ) := (CoxeterMatrix.A (n := n)).Group
abbrev typeASystem (n : ℕ) := (CoxeterMatrix.A (n := n)).toCoxeterSystem

def typeAPerm (n : ℕ) : TypeA n →* Perm (Fin (n + 1)) :=
  (typeASystem n).lift ⟨adjacentSwap, typeA_liftable adjacentSwap
    adjacentSwap_involutive adjacentSwap_braid adjacentSwap_far⟩

private theorem typeAPerm_apply_simple {n : ℕ} (i : Fin n) :
    typeAPerm n ((typeASystem n).simple i) = adjacentSwap i :=
  CoxeterSystem.lift_apply_simple _ _ i

theorem typeAPerm_surjective (n : ℕ) : Function.Surjective (typeAPerm n) := by
  have contains : Submonoid.closure (Set.range (adjacentSwap (n := n))) ≤
      MonoidHom.mrange (typeAPerm n) := by
    apply Submonoid.closure_le.mpr
    rintro _ ⟨i, rfl⟩
    exact ⟨(typeASystem n).simple i, typeAPerm_apply_simple i⟩
  rw [adjacentSwap_closure] at contains
  exact fun σ => contains (Submonoid.mem_top σ)

private def typeALower (n : ℕ) : TypeA n →* TypeA (n + 1) :=
  (typeASystem n).lift ⟨fun i => (typeASystem (n + 1)).simple i.castSucc, by
    intro i j
    change ((typeASystem (n + 1)).simple i.castSucc * (typeASystem (n + 1)).simple j.castSucc) ^
      (CoxeterMatrix.A n).M i j = 1
    simpa only [typeA_entry, Fin.val_castSucc, Fin.castSucc_inj] using
      (typeASystem (n + 1)).simple_mul_simple_pow i.castSucc j.castSucc⟩

private theorem typeALower_apply_simple {n : ℕ} (i : Fin n) :
    typeALower n ((typeASystem n).simple i) = (typeASystem (n + 1)).simple i.castSucc :=
  CoxeterSystem.lift_apply_simple _ _ i

private def typeASimpleNat (n i : ℕ) : TypeA n :=
  if hi : i < n then (typeASystem n).simple ⟨i, hi⟩ else 1

private theorem typeASimpleNat_involutive {n i : ℕ} (hi : i < n) :
    typeASimpleNat n i * typeASimpleNat n i = 1 := by
  simp only [typeASimpleNat, dite_eq_left hi]
  exact (typeASystem n).simple_mul_simple_self _

private theorem typeASimpleNat_far {n i j : ℕ} (h : i + 1 < j) (hj : j < n) :
    Commute (typeASimpleNat n i) (typeASimpleNat n j) := by
  have hi : i < n := by omega
  apply aba_commute_of_pow_two (typeASimpleNat_involutive hi) (typeASimpleNat_involutive hj)
  have ex : (CoxeterMatrix.A n).M (⟨i, hi⟩ : Fin n) ⟨j, hj⟩ = 2 := by
    rw [typeA_entry]
    simp [show i ≠ j by omega, show j + 1 ≠ i by omega, show i + 1 ≠ j by omega]
  simpa only [typeASimpleNat, dite_eq_left hi, dite_eq_left hj, ← ex] using
    (typeASystem n).simple_mul_simple_pow ⟨i, hi⟩ ⟨j, hj⟩

private theorem typeASimpleNat_braid {n i : ℕ} (h : i + 1 < n) :
    typeASimpleNat n i * typeASimpleNat n (i + 1) * typeASimpleNat n i =
      typeASimpleNat n (i + 1) * typeASimpleNat n i * typeASimpleNat n (i + 1) := by
  have hi : i < n := by omega
  apply aba_braid_of_pow_three (typeASimpleNat_involutive hi) (typeASimpleNat_involutive h)
  have ex : (CoxeterMatrix.A n).M (⟨i, hi⟩ : Fin n) ⟨i + 1, h⟩ = 3 := by
    rw [typeA_entry]
    simp
  simpa only [typeASimpleNat, dite_eq_left hi, dite_eq_left h, ← ex] using
    (typeASystem n).simple_mul_simple_pow ⟨i, hi⟩ ⟨i + 1, h⟩

private def typeAInsert (n : ℕ) (kw : Fin (n + 2) × TypeA n) : TypeA (n + 1) :=
  insertionWord (typeASimpleNat (n + 1)) kw.1.val (n + 1) * typeALower n kw.2

private theorem typeAInsert_surjective (n : ℕ) : Function.Surjective (typeAInsert n) := by
  intro w
  apply (typeASystem (n + 1)).simple_induction_left w
  · refine ⟨⟨Fin.last (n + 1), 1⟩, ?_⟩
    simp [typeAInsert, insertionWord_eq_one]
  · intro w i hw
    obtain ⟨⟨k, x⟩, rfl⟩ := hw
    obtain ⟨l, hl, hlEq | ⟨j, hj, hlEq⟩⟩ :=
      exchange_mul_insertionWord (typeASimpleNat (n + 1)) (i := i.val) (k := k.val)
        (fun _ _ => typeASimpleNat_far) (fun _ => typeASimpleNat_braid)
        (fun _ => typeASimpleNat_involutive) i.isLt (by have := k.isLt; omega)
    · refine ⟨⟨⟨l, by omega⟩, x⟩, ?_⟩
      simpa only [typeAInsert, ← mul_assoc, typeASimpleNat, dite_eq_left i.isLt] using
        congrArg (· * typeALower n x) hlEq.symm
    · have hj' : j < n := by omega
      let j' : Fin n := ⟨j, hj'⟩
      have hcast : j'.castSucc = ⟨j, by omega⟩ := Fin.ext rfl
      refine ⟨⟨⟨l, by omega⟩, (typeASystem n).simple j' * x⟩, ?_⟩
      simpa only [typeAInsert, map_mul, typeALower_apply_simple, hcast, ← mul_assoc,
        typeASimpleNat, dite_eq_left i.isLt, dite_eq_left (show j < n + 1 by omega)] using
        congrArg (· * typeALower n x) hlEq.symm

private theorem typeA_zero_eq_one (w : TypeA 0) : w = 1 :=
  (typeASystem 0).simple_induction_left (p := fun x => x = 1) w rfl (fun _ i _ => i.elim0)

theorem typeA_finite (n : ℕ) : Finite (TypeA n) := by
  induction n with
  | zero =>
    have : Subsingleton (TypeA 0) :=
      ⟨fun a b => (typeA_zero_eq_one a).trans (typeA_zero_eq_one b).symm⟩
    infer_instance
  | succ n ih =>
    let _ : Finite (TypeA n) := ih
    exact Finite.of_surjective _ (typeAInsert_surjective n)

theorem typeA_card_le (n : ℕ) : Nat.card (TypeA n) ≤ (n + 1).factorial := by
  induction n with
  | zero =>
    have : Unique (TypeA 0) := ⟨⟨1⟩, typeA_zero_eq_one⟩
    rw [Nat.card_unique]
    decide
  | succ n ih =>
    let _ : Finite (TypeA n) := typeA_finite n
    calc
      Nat.card (TypeA (n + 1)) ≤ Nat.card (Fin (n + 2) × TypeA n) :=
        Nat.card_le_card_of_surjective _ (typeAInsert_surjective n)
      _ = (n + 2) * Nat.card (TypeA n) := by rw [Nat.card_prod, Nat.card_fin]
      _ ≤ (n + 2) * (n + 1).factorial := Nat.mul_le_mul_left _ ih
      _ = (n + 1 + 1).factorial := (Nat.factorial_succ _).symm

def typeAEquivPerm (n : ℕ) : TypeA n ≃* Perm (Fin (n + 1)) := by
  letI : Finite (TypeA n) := typeA_finite n
  refine MulEquiv.ofBijective (typeAPerm n) ((typeAPerm_surjective n).bijective_of_nat_card_le ?_)
  simpa only [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin] using typeA_card_le n

/-- An adjacent exchange satisfying the involution, braid and
disjoint commutation relations extends to a representation of every
permutation of the ordered wires. -/
def adjacentExchangeRepresentation {n : ℕ} {G : Type*} [Monoid G] (r : Fin n → G)
    (involutive : ∀ i, r i * r i = 1)
    (braid : ∀ i j, i.val + 1 = j.val → r i * r j * r i = r j * r i * r j)
    (far : ∀ i j, i.val + 1 < j.val → Commute (r i) (r j)) :
    Perm (Fin (n + 1)) →* G :=
  ((typeASystem n).lift ⟨r, typeA_liftable r involutive braid far⟩).comp
    (typeAEquivPerm n).symm.toMonoidHom

/-- The adjacent exchange representation sends the adjacent swap at `i` to `r i`. -/
@[simp] theorem adjacentExchangeRepresentation_swap {n : ℕ} {G : Type*} [Monoid G]
    (r : Fin n → G) (involutive : ∀ i, r i * r i = 1)
    (braid : ∀ i j, i.val + 1 = j.val → r i * r j * r i = r j * r i * r j)
    (far : ∀ i j, i.val + 1 < j.val → Commute (r i) (r j)) (i : Fin n) :
    adjacentExchangeRepresentation r involutive braid far (adjacentSwap i) = r i := by
  have e : (typeAEquivPerm n).symm (adjacentSwap i) = (typeASystem n).simple i :=
    (MulEquiv.symm_apply_eq _).2 (typeAPerm_apply_simple i).symm
  simp only [adjacentExchangeRepresentation, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, e,
    CoxeterSystem.lift_apply_simple]

/-- The generators determine the representation. -/
theorem adjacentExchangeRepresentation_unique {n : ℕ} {G : Type*} [MulOneClass G]
    {f g : Perm (Fin (n + 1)) →* G}
    (agree : ∀ i, f (adjacentSwap i) = g (adjacentSwap i)) : f = g :=
  MonoidHom.eq_of_eqOn_denseM (adjacentSwap_closure n) (fun _ ⟨i, hi⟩ => hi ▸ agree i)

end SymPlGH.CopyPartition
