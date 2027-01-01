module

public import SymPlGH.Core.RawMergesWirePoint

/-!
# The adjoints of the raw copies carry the points of the new wires to the copied slots (Lemmas 13.19 and 15.17)

See Lemmas 13.19 and 15.17.

* `sum_wirePoint`: the points of one wire sum to the unit;
* `copyLastWireMatrix_adjoint_mulVec_wirePoint_last`: the adjoint of the COPY of the last wire carries the point of
  the new last wire to the point of the old last wire;
* `rawSlotCopy_adjoint_mulVec_wirePoint_last`: **the adjoint of the raw copy of the slot `i` carries the point of the
  new wire to the point of the slot `i`**; `rawSlotCopy_adjoint_mulVec_one`: it keeps the unit.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Equiv Matrix
open scoped Kronecker

variable {C : Type*} [Fintype C] [DecidableEq C]

/-- **The points of one wire sum to the unit.** -/
theorem sum_wirePoint {N : ℕ} (k : Fin N) : ∑ c : C, wirePoint k c = fun _ : Fin N → C => (1 : ℂ) := by
  funext x
  simp [Finset.sum_apply, wirePoint]

/-- **The adjoint of the COPY of the last wire carries the point of the new last wire to the old last wire.** -/
theorem copyLastWireMatrix_adjoint_mulVec_wirePoint_last {n : ℕ} (c : C) :
    (copyLastWireMatrix (C := C) (K := ℂ) (n := n))ᴴ *ᵥ wirePoint (Fin.last (n + 1)) c =
      wirePoint (Fin.last n) c := by
  funext x
  simp only [Matrix.mulVec, dotProduct, conjTranspose_apply, copyLastWireMatrix]
  rw [Finset.sum_eq_single (appendLastCopy x)]
  · simp [wirePoint, appendLastCopy]
  · intro y _ hy
    simp [Ne.symm hy]
  · intro h
    exact absurd (Finset.mem_univ _) h

section Raw

variable {n : ℕ} (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ) (square : R * R = 1) (braid : SatisfiesAdjacentBraid R)
  (self : Rᴴ = R) (flip : SatisfiesCopyUnitFlip R)

include self flip in
/-- **The adjoint of the raw copy of the slot `i` carries the point of the new wire to the point of the slot.** -/
theorem rawSlotCopy_adjoint_mulVec_wirePoint_last (i : Fin (n + 2)) (c : C) :
    (rawSlotCopy (n := n) R square braid i)ᴴ *ᵥ wirePoint (Fin.last (n + 2)) c = wirePoint i c := by
  unfold rawSlotCopy
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    physicalExchangeRepresentation_conjTranspose _ _ _ self, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    physicalExchangeRepresentation_mulVec_wirePoint R square braid flip]
  have e : (Perm.viaEmbeddingHom (Fin.castSuccEmb : Fin (n + 2) ↪ Fin (n + 3)) (swap (Fin.last (n + 1)) i))⁻¹
      (Fin.last (n + 2)) = Fin.last (n + 2) := by
    rw [← map_inv, Perm.viaEmbeddingHom_apply]
    exact Perm.viaEmbedding_apply_of_notMem _ _ _ (by
      rintro ⟨a, ha⟩
      exact Fin.castSucc_ne_last a ha)
  rw [e, copyLastWireMatrix_adjoint_mulVec_wirePoint_last, physicalExchangeRepresentation_mulVec_wirePoint R square
    braid flip, swap_apply_left]

include self flip in
/-- **The adjoint of the raw copy of a slot keeps the unit.** -/
theorem rawSlotCopy_adjoint_mulVec_one (i : Fin (n + 2)) :
    (rawSlotCopy (n := n) R square braid i)ᴴ *ᵥ (fun _ : Fin (n + 3) → C => (1 : ℂ)) = fun _ => 1 := by
  rw [← sum_wirePoint (C := C) (Fin.last (n + 2)), Matrix.mulVec_sum]
  simp only [rawSlotCopy_adjoint_mulVec_wirePoint_last R square braid self flip]
  exact sum_wirePoint (C := C) _

/-- A wire appended to a map keeps its action on the first wires beside a function of the last wire. -/
theorem appendWireMatrix_adjoint_mulVec_prod {a b : ℕ} (X : Matrix (Fin a → C) (Fin b → C) ℂ)
    (v : (Fin a → C) → ℂ) (u : C → ℂ) :
    (appendWireMatrix X)ᴴ *ᵥ (fun x : Fin (a + 1) → C => v (Fin.init x) * u (x (Fin.last a))) =
      fun y : Fin (b + 1) → C => (Xᴴ *ᵥ v) (Fin.init y) * u (y (Fin.last b)) := by
  funext y
  simp only [Matrix.mulVec, dotProduct, conjTranspose_apply, appendWireMatrix_apply]
  rw [← (Fin.snocEquiv (fun _ : Fin (a + 1) => C)).sum_comp, Fintype.sum_prod_type]
  have hs : ∀ (t : C) (x' : Fin a → C), (Fin.snocEquiv (fun _ : Fin (a + 1) => C)) (t, x') = Fin.snoc x' t :=
    fun _ _ => rfl
  simp only [hs, Fin.snoc_last, Fin.init_snoc]
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [Finset.sum_eq_single (y (Fin.last b))]
  · simp only [ite_true]
    ring
  · intro t _ ht
    simp [ht]
  · intro h
    exact absurd (Finset.mem_univ _) h

include self flip in
/-- **The adjoint of the raw copy of two slots carries the points of the two new wires to the copied slots**: the
first new wire to the slot `a`. -/
theorem rawTwoSlotCopy_adjoint_mulVec_first (a b : Fin (n + 2)) (c : C) :
    (rawTwoSlotCopy (n := n) R square braid a b)ᴴ *ᵥ wirePoint (Fin.last (n + 2)).castSucc c = wirePoint a c := by
  unfold rawTwoSlotCopy
  rw [conjTranspose_mul, ← Matrix.mulVec_mulVec, wirePoint_castSucc_eq_init, appendWireMatrix_adjoint_mulVec_init,
    rawSlotCopy_adjoint_mulVec_wirePoint_last R square braid self flip, ← wirePoint_castSucc_eq_init,
    rawSlotCopy_adjoint_mulVec_wirePoint R square braid self flip]

include self flip in
/-- The second new wire to the slot `b`. -/
theorem rawTwoSlotCopy_adjoint_mulVec_second (a b : Fin (n + 2)) (c : C) :
    (rawTwoSlotCopy (n := n) R square braid a b)ᴴ *ᵥ wirePoint (Fin.last (n + 3)) c = wirePoint b c := by
  unfold rawTwoSlotCopy
  have e : wirePoint (Fin.last (n + 3)) c = fun x : Fin (n + 4) → C =>
      (fun _ : Fin (n + 3) → C => (1 : ℂ)) (Fin.init x) * (fun t : C => if t = c then (1 : ℂ) else 0)
        (x (Fin.last (n + 3))) := by
    funext x
    simp [wirePoint]
  rw [conjTranspose_mul, ← Matrix.mulVec_mulVec, e]
  erw [appendWireMatrix_adjoint_mulVec_prod (rawSlotCopy (n := n) R square braid a) (fun _ => (1 : ℂ))
    (fun t : C => if t = c then (1 : ℂ) else 0)]
  rw [rawSlotCopy_adjoint_mulVec_one R square braid self flip]
  have e' : (fun y : Fin (n + 3) → C => (fun _ : Fin (n + 2) → C => (1 : ℂ)) (Fin.init y) *
      (fun t : C => if t = c then (1 : ℂ) else 0) (y (Fin.last (n + 2)))) = wirePoint (Fin.last (n + 2)) c := by
    funext y
    simp [wirePoint]
  rw [e', rawSlotCopy_adjoint_mulVec_wirePoint_last R square braid self flip]

include self flip in
/-- **The adjoint of the raw copy of two slots beside spectators carries the points of the two new wires to the
copied slots.** -/
theorem rawPairStep_adjoint_mulVec_new (w : ℕ) (a b : Fin (n + 2)) (c : C) :
    (rawPairStep (n := n) R square braid w a b)ᴴ *ᵥ wirePoint (⟨n + 2, by omega⟩ : Fin (n + w + 4)) c =
      wirePoint (⟨a, by omega⟩ : Fin (n + w + 2)) c ∧
    (rawPairStep (n := n) R square braid w a b)ᴴ *ᵥ wirePoint (⟨n + 3, by omega⟩ : Fin (n + w + 4)) c =
      wirePoint (⟨b, by omega⟩ : Fin (n + w + 2)) c := by
  unfold rawPairStep
  constructor
  · rw [wirePoint_mk_eq_split w (by omega : n + 4 + w = n + w + 4) (n + 2) (by omega),
      withSpectators_adjoint_mulVec_init]
    have e : wirePoint (⟨n + 2, by omega⟩ : Fin (n + 4)) c = wirePoint (Fin.last (n + 2)).castSucc c := rfl
    rw [e, rawTwoSlotCopy_adjoint_mulVec_first R square braid self flip]
    rfl
  · rw [wirePoint_mk_eq_split w (by omega : n + 4 + w = n + w + 4) (n + 3) (by omega),
      withSpectators_adjoint_mulVec_init]
    have e : wirePoint (⟨n + 3, by omega⟩ : Fin (n + 4)) c = wirePoint (Fin.last (n + 3)) c := rfl
    rw [e, rawTwoSlotCopy_adjoint_mulVec_second R square braid self flip]
    rfl

include self flip in
/-- **The adjoints of the raw merges carry the points of the wires of the first pair to the slots of its position**. -/
theorem rawPairMerges_adjoint_mulVec_first (p : ℕ) (cp : Fin (p + 1) → Fin (n + 2) × Fin (n + 2)) (c : C) :
    (rawPairMerges (n := n) R square braid (p + 1) cp)ᴴ *ᵥ
        wirePoint (⟨n + 2, by omega⟩ : Fin (n + 2 * (p + 1) + 2)) c = wirePoint (cp 0).1 c ∧
    (rawPairMerges (n := n) R square braid (p + 1) cp)ᴴ *ᵥ
        wirePoint (⟨n + 3, by omega⟩ : Fin (n + 2 * (p + 1) + 2)) c = wirePoint (cp 0).2 c := by
  have h := rawPairStep_adjoint_mulVec_new (n := n) R square braid self flip (2 * p) (cp 0).1 (cp 0).2 c
  rw [rawPairMerges, conjTranspose_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  constructor
  · erw [h.1]
    exact rawPairMerges_adjoint_mulVec_wirePoint R square braid self flip p _ (cp 0).1 (cp 0).1.isLt c
  · erw [h.2]
    exact rawPairMerges_adjoint_mulVec_wirePoint R square braid self flip p _ (cp 0).2 (cp 0).2.isLt c

end Raw

end SymPlGH.CopyPartition
