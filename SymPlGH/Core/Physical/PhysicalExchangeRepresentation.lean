module

public import SymPlGH.Core.LocalizedPortMatrices
public import SymPlGH.Core.SymmetricExchangeRepresentation

/-!
# Physical exchanges along an ordered cable

The two-wire operator placed on consecutive ports generates a
coherent permutation action on a cable. Its braid law is checked on
three wires; disjoint commutation follows from the untouched wires.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical

/-- The two positions exchanged by the adjacent transposition. -/
def adjacentWirePorts {n : ℕ} (i : Fin n) : Fin 2 ↪ Fin (n + 1) :=
  ⟨fun p => ⟨i.val + p.val, by have := i.isLt; have := p.isLt; omega⟩,
    fun a b h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))⟩

private def threeWirePorts {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) :
    Fin 3 ↪ Fin (n + 1) :=
  ⟨fun p => ⟨i.val + p.val, by have := p.isLt; omega⟩,
    fun a b h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))⟩

variable {C K : Type*} [Fintype C] [DecidableEq C] [CommSemiring K]

/-- The three-wire Yang–Baxter relation for the local operator. -/
def SatisfiesAdjacentBraid (R : Matrix (Fin 2 → C) (Fin 2 → C) K) : Prop :=
  let L := localizeMatrix (adjacentWirePorts (0 : Fin 2)) R
  let M := localizeMatrix (adjacentWirePorts (1 : Fin 2)) R
  L * M * L = M * L * M

/-- The local exchange on an ordered cable at two consecutive ports. -/
def placedExchange {n : ℕ} (R : Matrix (Fin 2 → C) (Fin 2 → C) K) (i : Fin n) :
    Matrix (Fin (n + 1) → C) (Fin (n + 1) → C) K :=
  localizeMatrix (adjacentWirePorts i) R

theorem placedExchange_involutive {n : ℕ} (R : Matrix (Fin 2 → C) (Fin 2 → C) K)
    (square : R * R = 1) (i : Fin n) :
    placedExchange R i * placedExchange R i = 1 := by
  rw [placedExchange, ← map_mul, square, map_one]

theorem placedExchange_braid {n : ℕ} (R : Matrix (Fin 2 → C) (Fin 2 → C) K)
    (braid : SatisfiesAdjacentBraid R) (i j : Fin n) (h : i.val + 1 = j.val) :
    placedExchange R i * placedExchange R j * placedExchange R i =
      placedExchange R j * placedExchange R i * placedExchange R j := by
  let f := threeWirePorts i (h ▸ j.isLt)
  have hl : (adjacentWirePorts (0 : Fin 2)).trans f = adjacentWirePorts i := by
    ext p
    change i.val + (0 + p.val) = i.val + p.val
    rw [Nat.zero_add]
  have hr : (adjacentWirePorts (1 : Fin 2)).trans f = adjacentWirePorts j := by
    ext p
    change i.val + (1 + p.val) = j.val + p.val
    rw [← Nat.add_assoc, h]
  dsimp [SatisfiesAdjacentBraid] at braid
  simpa only [map_mul, localizeMatrix_trans, hl, hr, placedExchange] using
    congrArg (localizeMatrix (C := C) (K := K) f) braid

theorem placedExchange_far {n : ℕ} (R : Matrix (Fin 2 → C) (Fin 2 → C) K)
    (i j : Fin n) (h : i.val + 1 < j.val) :
    Commute (placedExchange R i) (placedExchange R j) := by
  apply localizeMatrix_commute _ _ _ R R
  intro p q hpq
  have he := congrArg Fin.val hpq
  change i.val + p.val = j.val + q.val at he
  have := p.isLt
  omega

/-- Extend an involutive local exchange to the permutation action of
a nonempty ordered cable. -/
def physicalExchangeRepresentation {n : ℕ} (R : Matrix (Fin 2 → C) (Fin 2 → C) K)
    (square : R * R = 1) (braid : SatisfiesAdjacentBraid R) :
    Equiv.Perm (Fin (n + 1)) →* Matrix (Fin (n + 1) → C) (Fin (n + 1) → C) K :=
  adjacentExchangeRepresentation (placedExchange R) (placedExchange_involutive R square)
    (placedExchange_braid R braid) (placedExchange_far R)

/-- The physical exchange representation sends the adjacent transposition at `i` to the exchange
    placed at `i`. -/
@[simp] theorem physicalExchangeRepresentation_swap {n : ℕ}
    (R : Matrix (Fin 2 → C) (Fin 2 → C) K) (square : R * R = 1)
    (braid : SatisfiesAdjacentBraid R) (i : Fin n) :
    physicalExchangeRepresentation R square braid (adjacentSwap i) = placedExchange R i :=
  adjacentExchangeRepresentation_swap _ _ _ _ i

/-- The adjoint of a coherent exchange is the inverse exchange. -/
theorem physicalExchangeRepresentation_conjTranspose {S : Type*} [CommSemiring S] [StarRing S]
    {n : ℕ} (R : Matrix (Fin 2 → C) (Fin 2 → C) S) (square : R * R = 1)
    (braid : SatisfiesAdjacentBraid R) (self : Rᴴ = R)
    (σ : Equiv.Perm (Fin (n + 1))) :
    (physicalExchangeRepresentation R square braid σ)ᴴ =
      physicalExchangeRepresentation R square braid σ⁻¹ := by
  let ρ : Equiv.Perm (Fin (n + 1)) →* _ := physicalExchangeRepresentation R square braid
  let adjoint : Equiv.Perm (Fin (n + 1)) →* Matrix (Fin (n + 1) → C) (Fin (n + 1) → C) S :=
    { toFun := fun τ => (ρ τ⁻¹)ᴴ
      map_one' := by simp
      map_mul' τ π := by
        rw [mul_inv_rev, map_mul, Matrix.conjTranspose_mul] }
  have eq : adjoint = ρ := by
    apply adjacentExchangeRepresentation_unique
    intro i
    change (ρ (adjacentSwap i)⁻¹)ᴴ = ρ (adjacentSwap i)
    dsimp only [ρ]
    rw [show (adjacentSwap i)⁻¹ = adjacentSwap i from Equiv.swap_inv _ _,
      physicalExchangeRepresentation_swap, placedExchange, ← localizeMatrix_conjTranspose, self]
  have h := DFunLike.congr_fun eq σ⁻¹
  change (ρ (σ⁻¹)⁻¹)ᴴ = ρ σ⁻¹ at h
  rwa [inv_inv] at h

end SymPlGH.CopyPartition
