module

public import SymPlGH.Core.LocalCopyNaturality
public import SymPlGH.Core.Physical.PhysicalCopyPairTests

/-!
# Adjacent tests read coordinate COPY

The first-pair test is coordinate COPY. Moving it by one consecutive
position uses the three-wire coproduct naturality. Iterating that
move gives a coordinate read for every adjacent test.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical

variable {C : Type*} [Fintype C] [DecidableEq C]

private def shiftedThree {n : ℕ} (i : Fin n) : Fin 3 ↪ Fin (n + 2) :=
  ⟨fun p => ⟨i.val + p.val, by have := i.isLt; have := p.isLt; omega⟩,
    fun a b h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))⟩

private theorem adjacentSwap_shift_first {n : ℕ} (i : Fin n) :
    (adjacentSwap i.castSucc * adjacentSwap i.succ) i.castSucc.castSucc =
      i.succ.castSucc := by
  have a : i.castSucc.castSucc ≠ i.succ.castSucc := fun e => by
    have h : i.val = i.val + 1 := congrArg Fin.val e
    omega
  have b : i.castSucc.castSucc ≠ i.succ.succ := fun e => by
    have h : i.val = i.val + 1 + 1 := congrArg Fin.val e
    omega
  simp only [Equiv.Perm.mul_apply, adjacentSwap, Equiv.swap_apply_of_ne_of_ne a b,
    Equiv.swap_apply_left]
  rfl

private theorem adjacentSwap_shift_last {n : ℕ} (i : Fin n) :
    (adjacentSwap i.castSucc * adjacentSwap i.succ) i.castSucc.succ =
      i.succ.succ := by
  have same : i.castSucc.succ = i.succ.castSucc := Fin.ext rfl
  have a : i.succ.succ ≠ i.castSucc.castSucc := fun e => by
    have h : i.val + 1 + 1 = i.val := congrArg Fin.val e
    omega
  have b : i.succ.succ ≠ i.castSucc.succ := fun e => by
    have h : i.val + 1 + 1 = i.val + 1 := congrArg Fin.val e
    omega
  simp only [Equiv.Perm.mul_apply, adjacentSwap]
  rw [same] at b
  rw [same, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne a b]

private theorem physicalExchange_move_adjacent_projection {n : ℕ}
    (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ) (square : R * R = 1)
    (braid : SatisfiesAdjacentBraid R) (self : Rᴴ = R)
    (natural : SatisfiesCopyNaturality R) (i : Fin n) :
    conjugateByPermutation (physicalExchangeRepresentation R square braid)
      (adjacentSwap i.castSucc * adjacentSwap i.succ)
      (coordinateEqualityProjection i.castSucc.castSucc i.castSucc.succ) =
        coordinateEqualityProjection i.succ.castSucc i.succ.succ := by
  let f := shiftedThree i
  have left : (adjacentWirePorts (0 : Fin 2)).trans f = adjacentWirePorts i.castSucc := by
    ext p
    change i.val + (0 + p.val) = i.val + p.val
    rw [Nat.zero_add]
  have right : (adjacentWirePorts (1 : Fin 2)).trans f = adjacentWirePorts i.succ := by
    ext p
    change i.val + (1 + p.val) = i.val + 1 + p.val
    rw [Nat.add_assoc]
  have p0 : f 0 = i.castSucc.castSucc := Fin.ext rfl
  have p1l : f 1 = i.castSucc.succ := Fin.ext rfl
  have p2 : f 2 = i.succ.succ := Fin.ext rfl
  have hinv (p : Fin (n + 1)) : (adjacentSwap p)⁻¹ = adjacentSwap p := Equiv.swap_inv _ _
  rw [conjugateByPermutation, map_mul, mul_inv_rev, hinv, hinv, map_mul]
  simp only [physicalExchangeRepresentation_swap]
  have slide := congrArg (localizeMatrix (C := C) (K := ℂ) f)
    (placedExchange_move_coordinateEqualityProjection R square self natural)
  simp only [map_mul, localizeMatrix_coordinateEqualityProjection, placedExchange,
    localizeMatrix_trans, left, right] at slide
  rw [p0, p1l, p2] at slide
  exact slide

/-- The transported test on consecutive ports is the literal
coordinate COPY projection. -/
theorem physicalCopyPairTest_adjacent {n : ℕ}
    (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ) (square : R * R = 1)
    (braid : SatisfiesAdjacentBraid R) (self : Rᴴ = R)
    (fix : ∀ c x, R x (fun _ => c) = if x = (fun _ => c) then 1 else 0)
    (natural : SatisfiesCopyNaturality R) (i : Fin (n + 1)) :
    physicalCopyPairTest R square braid i.castSucc i.succ =
      coordinateEqualityProjection i.castSucc i.succ := by
  induction i using Fin.induction with
  | zero =>
    exact physicalCopyPairTest_first R square braid self fix
  | succ i ih =>
    have transport := physicalCopyPairTest_covariant R square braid self fix
      (adjacentSwap i.castSucc * adjacentSwap i.succ) i.castSucc.castSucc i.castSucc.succ
    rw [adjacentSwap_shift_first, adjacentSwap_shift_last, ih] at transport
    exact transport.symm.trans (physicalExchange_move_adjacent_projection R square braid self natural i)

end SymPlGH.CopyPartition
