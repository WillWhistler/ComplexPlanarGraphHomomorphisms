module

public import SymPlGH.Core.RawMergesNewWirePoint

/-!
# The adjoints of the raw merges carry the points of the later pairs to their slots (Lemmas 13.19 and 15.17)

Lemma 13.19 and Section 15 (with
several independent pairs the merges are made one pair at a time, the other slots passed literally).

* `withSpectators_adjoint_mulVec_last`: the adjoint of a map beside spectators, when it keeps the unit, keeps every
  function of the spectator wires;
* `rawTwoSlotCopy_adjoint_mulVec_one`: the adjoint of the raw copy of two slots keeps the unit;
* `rawPairStep_adjoint_mulVec_spectator`: **the adjoint of the raw copy of two slots beside spectators keeps the points
  of the spectator wires**, moved back past the two new wires;
* `rawPairMerges_two_adjoint_mulVec_second`: **the adjoint of the raw merges of two pairs carries the points of the
  wires of the second pair to the slots of its position**.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Equiv Matrix
open scoped Kronecker

variable {C : Type*} [Fintype C] [DecidableEq C]

/-- **Spectators beside a map that keeps the unit keep the functions of the spectator wires.** -/
theorem withSpectators_adjoint_mulVec_last (w : ℕ) {a b N M : ℕ} (hN : a + w = N) (hM : b + w = M)
    (X : Matrix (Fin a → C) (Fin b → C) ℂ) (hX : Xᴴ *ᵥ (fun _ => (1 : ℂ)) = fun _ => 1)
    (u : (Fin w → C) → ℂ) :
    (withSpectators w hN hM X)ᴴ *ᵥ (fun x : Fin N → C => u (splitCable a w N hN x).2) =
      fun y : Fin M → C => u (splitCable b w M hM y).2 := by
  funext y
  simp only [Matrix.mulVec, dotProduct, conjTranspose_apply, withSpectators, submatrix_apply, kroneckerMap_apply]
  rw [Fintype.sum_equiv (splitCable a w N hN) _
    (fun p => star (X p.1 (splitCable b w M hM y).1 * (1 : Matrix (Fin w → C) (Fin w → C) ℂ) p.2
      (splitCable b w M hM y).2) * u p.2) (fun _ => rfl), Fintype.sum_prod_type]
  have h1 := congrFun hX (splitCable b w M hM y).1
  simp only [Matrix.mulVec, dotProduct, conjTranspose_apply, mul_one] at h1
  calc ∑ x₁ : Fin a → C, ∑ x₂ : Fin w → C, star (X x₁ (splitCable b w M hM y).1 *
        (1 : Matrix (Fin w → C) (Fin w → C) ℂ) x₂ (splitCable b w M hM y).2) * u x₂
      = ∑ x₁ : Fin a → C, star (X x₁ (splitCable b w M hM y).1) * u (splitCable b w M hM y).2 := by
        refine Finset.sum_congr rfl fun x₁ _ => ?_
        rw [Finset.sum_eq_single (splitCable b w M hM y).2]
        · simp
        · intro t _ ht
          simp [Matrix.one_apply_ne ht]
        · intro h
          exact absurd (Finset.mem_univ _) h
    _ = _ := by rw [← Finset.sum_mul, h1, one_mul]

section Raw

variable {n : ℕ} (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ) (square : R * R = 1) (braid : SatisfiesAdjacentBraid R)
  (self : Rᴴ = R) (flip : SatisfiesCopyUnitFlip R)

include self flip in
/-- **The adjoint of the raw copy of two slots keeps the unit.** -/
theorem rawTwoSlotCopy_adjoint_mulVec_one (a b : Fin (n + 2)) :
    (rawTwoSlotCopy (n := n) R square braid a b)ᴴ *ᵥ (fun _ : Fin (n + 4) → C => (1 : ℂ)) = fun _ => 1 := by
  unfold rawTwoSlotCopy
  rw [conjTranspose_mul, ← Matrix.mulVec_mulVec]
  have h := appendWireMatrix_adjoint_mulVec_init (rawSlotCopy (n := n) R square braid a)
    (fun _ : Fin (n + 3) → C => (1 : ℂ))
  rw [rawSlotCopy_adjoint_mulVec_one R square braid self flip] at h
  exact (congrArg (fun z => (rawSlotCopy (n := n) R square braid b)ᴴ *ᵥ z) h).trans
    (rawSlotCopy_adjoint_mulVec_one R square braid self flip b)

include self flip in
/-- **The adjoint of the raw copy of two slots beside spectators keeps the points of the spectator wires**, moved
back past the two new wires. -/
theorem rawPairStep_adjoint_mulVec_spectator (w : ℕ) (a b : Fin (n + 2)) (j : ℕ) (hj : j < w) (c : C) :
    (rawPairStep (n := n) R square braid w a b)ᴴ *ᵥ wirePoint (⟨n + 4 + j, by omega⟩ : Fin (n + w + 4)) c =
      wirePoint (⟨n + 2 + j, by omega⟩ : Fin (n + w + 2)) c := by
  unfold rawPairStep
  have e1 : wirePoint (⟨n + 4 + j, by omega⟩ : Fin (n + w + 4)) c = fun x : Fin (n + w + 4) → C =>
      wirePoint (⟨j, hj⟩ : Fin w) c (splitCable (n + 4) w (n + w + 4) (by omega) x).2 := rfl
  have e2 : wirePoint (⟨n + 2 + j, by omega⟩ : Fin (n + w + 2)) c = fun y : Fin (n + w + 2) → C =>
      wirePoint (⟨j, hj⟩ : Fin w) c (splitCable (n + 2) w (n + w + 2) (by omega) y).2 := rfl
  rw [e1, e2]
  exact withSpectators_adjoint_mulVec_last w _ _ _ (rawTwoSlotCopy_adjoint_mulVec_one R square braid self flip a b) _

include self flip in
/-- **The adjoint of the raw merges of two pairs carries the points of the wires of the second pair to the slots of
its position.** -/
theorem rawPairMerges_two_adjoint_mulVec_second (cp : Fin 2 → Fin (n + 2) × Fin (n + 2)) (c : C) :
    (rawPairMerges (n := n) R square braid 2 cp)ᴴ *ᵥ wirePoint (⟨n + 4, by omega⟩ : Fin (n + 2 * 2 + 2)) c =
        wirePoint (cp 1).1 c ∧
    (rawPairMerges (n := n) R square braid 2 cp)ᴴ *ᵥ wirePoint (⟨n + 5, by omega⟩ : Fin (n + 2 * 2 + 2)) c =
        wirePoint (cp 1).2 c := by
  have e : rawPairMerges (n := n) R square braid 2 cp = rawPairStep (n := n) R square braid (2 * 1) (cp 0).1 (cp 0).2 *
      rawPairMerges (n := n) R square braid 1 (fun j => cp j.succ) := rfl
  have h0 := rawPairStep_adjoint_mulVec_spectator (n := n) R square braid self flip (2 * 1) (cp 0).1 (cp 0).2 0
    (by omega) c
  have h1 := rawPairStep_adjoint_mulVec_spectator (n := n) R square braid self flip (2 * 1) (cp 0).1 (cp 0).2 1
    (by omega) c
  have hf := rawPairMerges_adjoint_mulVec_first (n := n) R square braid self flip 0 (fun j => cp j.succ) c
  rw [e, conjTranspose_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  exact ⟨(congrArg _ h0).trans hf.1, (congrArg _ h1).trans hf.2⟩

end Raw

end SymPlGH.CopyPartition
