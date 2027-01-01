module

public import SymPlGH.Core.Physical.PhysicalCopyAdjacentTests

/-!
# Equality relations of the transported COPY tests

Transport reduces overlapping comparisons to three consecutive
positions, and disjoint comparisons to two consecutive pairs.
The adjacent coordinate projections yield commutation. Fixing the
copied diagonal gives the transitivity relation at a triple.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical

variable {C : Type*} [Fintype C] [DecidableEq C] {n : ℕ}
variable (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ)
  (square : R * R = 1) (braid : SatisfiesAdjacentBraid R) (self : Rᴴ = R)
  (fix : ∀ c x, R x (fun _ => c) = if x = (fun _ => c) then 1 else 0)
  (natural : SatisfiesCopyNaturality R)

local notation "E" => physicalCopyPairTest R square braid

include self fix natural in
/-- A numerically consecutive pair reads the coordinate COPY test. -/
theorem physicalCopyPairTest_consecutive {i j : Fin (n + 2)} (h : i.val + 1 = j.val) :
    E i j = coordinateEqualityProjection i j := by
  let k : Fin (n + 1) := ⟨i.val, by have := j.isLt; omega⟩
  have left : k.castSucc = i := Fin.ext rfl
  have right : k.succ = j := Fin.ext h
  simpa only [left, right] using physicalCopyPairTest_adjacent R square braid self fix natural k

private theorem exists_perm_place_tuple {w k : ℕ} (x : Fin k → Fin w) (inj : x.Injective) :
    ∃ (h : k ≤ w) (σ : Equiv.Perm (Fin w)), ∀ i, σ (Fin.castLE h i) = x i := by
  have h : k ≤ w := by simpa using Fintype.card_le_of_injective x inj
  exact ⟨h, Equiv.Perm.exists_extending_pair (Fin.castLE h) x (Fin.castLE_injective h) inj⟩

variable {R square braid self fix natural}

include self fix in
private theorem transport_commute (σ : Equiv.Perm (Fin (n + 2)))
    {i j k l : Fin (n + 2)} (commute : Commute (E i j) (E k l)) :
    Commute (E (σ i) (σ j)) (E (σ k) (σ l)) := by
  have h := congrArg (conjugateByPermutation (physicalExchangeRepresentation R square braid) σ) commute.eq
  change E (σ i) (σ j) * E (σ k) (σ l) = E (σ k) (σ l) * E (σ i) (σ j)
  simpa only [conjugateByPermutation_mul, physicalCopyPairTest_covariant _ _ _ self fix] using h

variable (R square braid self fix natural)

include self fix natural in
private theorem physicalCopyPairTest_commute_overlap (a b c : Fin (n + 2)) :
    Commute (E a b) (E b c) := by
  by_cases ab : a = b
  · subst a
    simpa only [physicalCopyPairTest_same] using Commute.one_left (E b c)
  by_cases bc : b = c
  · subst c
    simpa only [physicalCopyPairTest_same] using Commute.one_right (E a b)
  by_cases ac : a = c
  · subst c
    rw [physicalCopyPairTest_symm _ _ _ self fix b a]
  let x : Fin 3 → Fin (n + 2) := ![a, b, c]
  have injective : x.Injective := by
    intro u v h
    fin_cases u <;> fin_cases v <;> simp_all [x]
  obtain ⟨h, σ, read⟩ := exists_perm_place_tuple x injective
  let p := Fin.castLE h (0 : Fin 3)
  let q := Fin.castLE h (1 : Fin 3)
  let r := Fin.castLE h (2 : Fin 3)
  have initial : Commute (E p q) (E q r) := by
    rw [physicalCopyPairTest_consecutive R square braid self fix natural (show p.val + 1 = q.val from rfl),
      physicalCopyPairTest_consecutive R square braid self fix natural (show q.val + 1 = r.val from rfl)]
    exact coordinateEqualityProjection_commute _ _ _ _
  have result := transport_commute (self := self) (fix := fix) σ initial
  have rp : σ p = a := read 0
  have rq : σ q = b := read 1
  have rr : σ r = c := read 2
  simpa only [rp, rq, rr] using result

include self fix natural in
/-- Every two transported equality tests commute. -/
theorem physicalCopyPairTest_commute (a b c d : Fin (n + 2)) :
    Commute (E a b) (E c d) := by
  by_cases ab : a = b
  · subst a
    simpa only [physicalCopyPairTest_same] using Commute.one_left (E c d)
  by_cases cd : c = d
  · subst d
    simpa only [physicalCopyPairTest_same] using Commute.one_right (E a b)
  by_cases bc : b = c
  · subst c
    exact physicalCopyPairTest_commute_overlap R square braid self fix natural a b d
  by_cases bd : b = d
  · subst d
    rw [physicalCopyPairTest_symm _ _ _ self fix c b]
    exact physicalCopyPairTest_commute_overlap R square braid self fix natural a b c
  by_cases ac : a = c
  · subst c
    rw [physicalCopyPairTest_symm _ _ _ self fix a b]
    exact physicalCopyPairTest_commute_overlap R square braid self fix natural b a d
  by_cases ad : a = d
  · subst d
    rw [physicalCopyPairTest_symm _ _ _ self fix a b, physicalCopyPairTest_symm _ _ _ self fix c a]
    exact physicalCopyPairTest_commute_overlap R square braid self fix natural b a c
  let x : Fin 4 → Fin (n + 2) := ![a, b, c, d]
  have injective : x.Injective := by
    intro u v h
    fin_cases u <;> fin_cases v <;> simp_all [x]
  obtain ⟨h, σ, read⟩ := exists_perm_place_tuple x injective
  let p := Fin.castLE h (0 : Fin 4)
  let q := Fin.castLE h (1 : Fin 4)
  let r := Fin.castLE h (2 : Fin 4)
  let s := Fin.castLE h (3 : Fin 4)
  have initial : Commute (E p q) (E r s) := by
    rw [physicalCopyPairTest_consecutive R square braid self fix natural (show p.val + 1 = q.val from rfl),
      physicalCopyPairTest_consecutive R square braid self fix natural (show r.val + 1 = s.val from rfl)]
    exact coordinateEqualityProjection_commute _ _ _ _
  have result := transport_commute (self := self) (fix := fix) σ initial
  have rp : σ p = a := read 0
  have rq : σ q = b := read 1
  have rr : σ r = c := read 2
  have rs : σ s = d := read 3
  simpa only [rp, rq, rr, rs] using result

include self fix natural in
private theorem physicalCopyPairTest_consecutive_triple {a b c : Fin (n + 2)}
    (ab : a.val + 1 = b.val) (bc : b.val + 1 = c.val) :
    E a b * E b c * E a c = E a b * E b c := by
  let j : Fin (n + 1) := ⟨b.val, by have := c.isLt; omega⟩
  let s := adjacentSwap j
  let S := placedExchange R j
  have left : j.castSucc = b := Fin.ext rfl
  have right : j.succ = c := Fin.ext bc
  have hb : s b = c := by
    simp only [s, adjacentSwap, left, right, Equiv.swap_apply_left]
  have ha : s a = a := by
    have abb : a ≠ b := fun eq => by have := congrArg Fin.val eq; omega
    have acc : a ≠ c := fun eq => by have := congrArg Fin.val eq; omega
    simp only [s, adjacentSwap, left, right, Equiv.swap_apply_of_ne_of_ne abb acc]
  have placement : localizeMatrix (adjacentWirePorts j)
      (coordinateEqualityProjection (C := C) (K := ℂ) (0 : Fin 2) 1) = E b c := by
    rw [localizeMatrix_coordinateEqualityProjection,
      physicalCopyPairTest_consecutive R square braid self fix natural bc]
    exact congrArg₂ coordinateEqualityProjection left right
  have absorbs : S * E b c = E b c := by
    rw [← placement]
    change localizeMatrix (adjacentWirePorts j) R * _ = _
    rw [← map_mul, exchange_mul_coordinateEqualityProjection R fix]
  have commute : Commute S (E b c) := by
    rw [← placement]
    exact (exchange_commute_coordinateEqualityProjection R self fix).map
      (localizeMatrix (adjacentWirePorts j)).toMonoidHom
  have transported := physicalCopyPairTest_covariant R square braid self fix s a b
  have sinv : s⁻¹ = s := Equiv.swap_inv _ _
  rw [ha, hb, conjugateByPermutation, sinv] at transported
  change physicalExchangeRepresentation R square braid (adjacentSwap j) * E a b *
    physicalExchangeRepresentation R square braid (adjacentSwap j) = E a c at transported
  rw [physicalExchangeRepresentation_swap] at transported
  have e : E a c = S * E a b * S := transported.symm
  have ecomm := (physicalCopyPairTest_commute_overlap R square braid self fix natural a b c).eq
  have hright : E b c * S = E b c := commute.eq.symm.trans absorbs
  calc
    E a b * E b c * E a c = E a b * (E b c * S) * E a b * S := by
      rw [e]
      simp only [mul_assoc]
    _ = E a b * E b c := by
      rw [hright, ecomm, mul_assoc (E b c), physicalCopyPairTest_idempotent,
        ← ecomm, mul_assoc, hright]

include self fix natural in
/-- If both pair equalities hold, the equality joining their outside
ports is redundant. -/
theorem physicalCopyPairTest_transitive (a b c : Fin (n + 2)) :
    E a b * E b c * E a c = E a b * E b c := by
  by_cases ab : a = b
  · subst a
    rw [physicalCopyPairTest_same, one_mul, physicalCopyPairTest_idempotent]
  by_cases bc : b = c
  · subst c
    rw [physicalCopyPairTest_same, mul_one, physicalCopyPairTest_idempotent]
  by_cases ac : a = c
  · subst c
    rw [physicalCopyPairTest_same, mul_one]
  let x : Fin 3 → Fin (n + 2) := ![a, b, c]
  have injective : x.Injective := by
    intro u v h
    fin_cases u <;> fin_cases v <;> simp_all [x]
  obtain ⟨h, σ, read⟩ := exists_perm_place_tuple x injective
  let p := Fin.castLE h (0 : Fin 3)
  let q := Fin.castLE h (1 : Fin 3)
  let r := Fin.castLE h (2 : Fin 3)
  have initial := physicalCopyPairTest_consecutive_triple R square braid self fix natural
    (show p.val + 1 = q.val from rfl) (show q.val + 1 = r.val from rfl)
  have transported := congrArg (conjugateByPermutation (physicalExchangeRepresentation R square braid) σ) initial
  have rp : σ p = a := read 0
  have rq : σ q = b := read 1
  have rr : σ r = c := read 2
  simpa only [conjugateByPermutation_mul, physicalCopyPairTest_covariant _ _ _ self fix,
    rp, rq, rr] using transported

end SymPlGH.CopyPartition
