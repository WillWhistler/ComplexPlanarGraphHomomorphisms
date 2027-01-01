module

public import SymPlGH.Core.RawMergesWirePoint
public import SymPlGH.Core.RawMergesSpectatorPoint
public import SymPlGH.Core.RawMergesNewWirePoint

/-!
# The adjoints of the raw merges carry the points of a new wire to the copied old wire (Lemmas 13.19 and 15.17)

Lemma 13.19 (opened points: the merges copy slots into new wires), Section 13 (the crossings are natural for
the COPY and flip the unit) and Lemma 15.17.

For an exchange `R` that flips the unit and squares to the identity:

* `physicalExchangeRepresentation_mulVec_unit_of_flip`, `rawSlotCopy_adjoint_mulVec_unit`,
  `rawTwoSlotCopy_adjoint_mulVec_unit`:
  the exchanges and the adjoints of the raw copies keep the unit (all labels on all wires);
* `copyLastWireMatrix_adjoint_mulVec_last`: the adjoint of the COPY of the last wire carries a point of the new wire
  to the same point of the copied wire;
* `appendWireMatrix_adjoint_mulVec_last`, `withSpectators_adjoint_mulVec_spect`: an appended wire and the spectators
  keep their points, through a map whose adjoint keeps the unit;
* `rawSlotCopy_adjoint_mulVec_last`, `rawTwoSlotCopy_adjoint_mulVec_newFst`, `rawPairStep_adjoint_mulVec_newFst`,
  `rawPairStep_adjoint_mulVec_spect` (and the `Snd` forms): the new wires of a raw copy carry their points to the
  copied slots, the spectators to themselves;
* `rawPairMerges_adjoint_mulVec_newFst`, `rawPairMerges_adjoint_mulVec_newSnd`: **the adjoint of the raw merges of
  `p` pairs carries the point of a wire of the pair `j` to the same point of the old slot of that sort of the
  position pair of `j`**.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Equiv Matrix
open scoped Kronecker

variable {C : Type*} [Fintype C] [DecidableEq C]

/-- The unit (all labels) on the wires is the sum of the points of any one wire. -/
theorem unit_eq_sum_wirePoint {N : ℕ} (k : Fin N) :
    (fun _ : Fin N → C => (1 : ℂ)) = ∑ c : C, wirePoint k c := by
  funext x
  simp [wirePoint, Finset.sum_apply]

section Exchange

variable (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ) (square : R * R = 1) (braid : SatisfiesAdjacentBraid R)
  (flip : SatisfiesCopyUnitFlip R)

include square flip in
/-- **The exchanges keep the unit.** -/
theorem physicalExchangeRepresentation_mulVec_unit_of_flip {n : ℕ} (σ : Perm (Fin (n + 1))) :
    physicalExchangeRepresentation R square braid σ *ᵥ (fun _ : Fin (n + 1) → C => (1 : ℂ)) = fun _ => 1 := by
  conv_lhs => rw [unit_eq_sum_wirePoint (0 : Fin (n + 1)), Matrix.mulVec_sum]
  simp only [physicalExchangeRepresentation_mulVec_wirePoint R square braid flip]
  exact (unit_eq_sum_wirePoint (σ 0)).symm

end Exchange

/-- **The adjoint of the COPY of the last wire keeps the unit.** -/
theorem copyLastWireMatrix_adjoint_mulVec_unit {n : ℕ} :
    (copyLastWireMatrix (C := C) (K := ℂ) (n := n))ᴴ *ᵥ (fun _ => (1 : ℂ)) = fun _ => 1 := by
  funext x
  simp only [Matrix.mulVec, dotProduct, conjTranspose_apply, copyLastWireMatrix, mul_one]
  rw [Finset.sum_eq_single (appendLastCopy x)]
  · simp
  · intro y _ hy
    simp [Ne.symm hy]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **The adjoint of the COPY of the last wire carries a point of the new wire to the copied wire.** -/
alias copyLastWireMatrix_adjoint_mulVec_last := SymPlGH.CopyPartition.copyLastWireMatrix_adjoint_mulVec_wirePoint_last

/-- **An appended wire keeps its points** through a map whose adjoint keeps the unit. -/
theorem appendWireMatrix_adjoint_mulVec_last {a b : ℕ} (X : Matrix (Fin a → C) (Fin b → C) ℂ)
    (hX : Xᴴ *ᵥ (fun _ => (1 : ℂ)) = fun _ => 1) (c : C) :
    (appendWireMatrix X)ᴴ *ᵥ wirePoint (Fin.last a) c = wirePoint (Fin.last b) c := by
  funext y
  have hy := congrFun hX (Fin.init y)
  simp only [Matrix.mulVec, dotProduct, conjTranspose_apply, mul_one] at hy
  simp only [Matrix.mulVec, dotProduct, conjTranspose_apply, appendWireMatrix_apply]
  rw [← (Fin.snocEquiv (fun _ : Fin (a + 1) => C)).sum_comp, Fintype.sum_prod_type]
  have hs : ∀ (t : C) (x' : Fin a → C), (Fin.snocEquiv (fun _ : Fin (a + 1) => C)) (t, x') = Fin.snoc x' t :=
    fun _ _ => rfl
  simp only [hs, Fin.snoc_last, Fin.init_snoc]
  rw [Finset.sum_eq_single (y (Fin.last b))]
  · simp only [ite_true, wirePoint, Fin.snoc_last]
    by_cases h : y (Fin.last b) = c
    · simp only [h, ite_true, mul_one]
      exact hy
    · simp [h]
  · intro t _ ht
    simp [ht]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **An appended wire keeps the unit** through a map whose adjoint keeps the unit. -/
theorem appendWireMatrix_adjoint_mulVec_unit {a b : ℕ} (X : Matrix (Fin a → C) (Fin b → C) ℂ)
    (hX : Xᴴ *ᵥ (fun _ => (1 : ℂ)) = fun _ => 1) :
    (appendWireMatrix X)ᴴ *ᵥ (fun _ => (1 : ℂ)) = fun _ => 1 := by
  conv_lhs => rw [unit_eq_sum_wirePoint (Fin.last a), Matrix.mulVec_sum]
  simp only [appendWireMatrix_adjoint_mulVec_last X hX]
  exact (unit_eq_sum_wirePoint (Fin.last b)).symm

/-- **Spectators keep their points** beside a map whose adjoint keeps the unit. -/
theorem withSpectators_adjoint_mulVec_spect (w : ℕ) {a b N M : ℕ} (hN : a + w = N) (hM : b + w = M)
    (X : Matrix (Fin a → C) (Fin b → C) ℂ) (hX : Xᴴ *ᵥ (fun _ => (1 : ℂ)) = fun _ => 1)
    (v : (Fin w → C) → ℂ) :
    (withSpectators w hN hM X)ᴴ *ᵥ (fun x : Fin N → C => v (splitCable a w N hN x).2) =
      fun y : Fin M → C => v (splitCable b w M hM y).2 := by
  funext y
  have hy := congrFun hX (splitCable b w M hM y).1
  simp only [Matrix.mulVec, dotProduct, conjTranspose_apply, mul_one] at hy
  simp only [Matrix.mulVec, dotProduct, conjTranspose_apply, withSpectators, submatrix_apply, kroneckerMap_apply]
  rw [Fintype.sum_equiv (splitCable a w N hN) _
    (fun p => star (X p.1 (splitCable b w M hM y).1 * (1 : Matrix (Fin w → C) (Fin w → C) ℂ) p.2
      (splitCable b w M hM y).2) * v p.2) (fun _ => rfl), Fintype.sum_prod_type]
  have e : ∀ x' : Fin a → C, ∑ t : Fin w → C, star (X x' (splitCable b w M hM y).1 *
      (1 : Matrix (Fin w → C) (Fin w → C) ℂ) t (splitCable b w M hM y).2) * v t =
      star (X x' (splitCable b w M hM y).1) * v (splitCable b w M hM y).2 := by
    intro x'
    rw [Finset.sum_eq_single (splitCable b w M hM y).2]
    · simp
    · intro t _ ht
      simp [Matrix.one_apply_ne ht]
    · intro h
      exact absurd (Finset.mem_univ _) h
  simp only [e, ← Finset.sum_mul, hy, one_mul]

section Raw

variable {n : ℕ} (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ) (square : R * R = 1) (braid : SatisfiesAdjacentBraid R)
  (self : Rᴴ = R) (flip : SatisfiesCopyUnitFlip R)

include self flip in
/-- **The adjoint of the raw copy of a slot keeps the unit.** -/
alias rawSlotCopy_adjoint_mulVec_unit := SymPlGH.CopyPartition.rawSlotCopy_adjoint_mulVec_one

include self flip in
/-- **The adjoint of the raw copy of a slot carries a point of the new wire to the same point of the slot.** -/
alias rawSlotCopy_adjoint_mulVec_last := SymPlGH.CopyPartition.rawSlotCopy_adjoint_mulVec_wirePoint_last

include self flip in
/-- **The adjoint of the raw copy of two slots keeps the unit.** -/
alias rawTwoSlotCopy_adjoint_mulVec_unit := SymPlGH.CopyPartition.rawTwoSlotCopy_adjoint_mulVec_one

include self flip in
/-- **The adjoint of the raw copy of two slots carries the point of the first new wire `n + 2` to the slot `a`.** -/
alias rawTwoSlotCopy_adjoint_mulVec_newFst := SymPlGH.CopyPartition.rawTwoSlotCopy_adjoint_mulVec_first

include self flip in
/-- **The adjoint of the raw copy of two slots carries the point of the last new wire `n + 3` to the slot `b`.** -/
alias rawTwoSlotCopy_adjoint_mulVec_newSnd := SymPlGH.CopyPartition.rawTwoSlotCopy_adjoint_mulVec_second

include self flip in
/-- **The adjoint of a raw pair step carries the point of its first new wire `n + 2` to the slot `a`.** -/
theorem rawPairStep_adjoint_mulVec_newFst (w : ℕ) (a b : Fin (n + 2)) (c : C) :
    (rawPairStep (n := n) R square braid w a b)ᴴ *ᵥ wirePoint (⟨n + 2, by omega⟩ : Fin (n + w + 4)) c =
      wirePoint (⟨a.val, by omega⟩ : Fin (n + w + 2)) c := by
  unfold rawPairStep
  rw [wirePoint_mk_eq_split w (by omega : n + 4 + w = n + w + 4) (n + 2) (by omega),
    withSpectators_adjoint_mulVec_init]
  have e : wirePoint (⟨n + 2, by omega⟩ : Fin (n + 4)) c = wirePoint (Fin.last (n + 2)).castSucc c := rfl
  rw [e, rawTwoSlotCopy_adjoint_mulVec_newFst R square braid self flip]
  rfl

include self flip in
/-- **The adjoint of a raw pair step carries the point of its second new wire `n + 3` to the slot `b`.** -/
theorem rawPairStep_adjoint_mulVec_newSnd (w : ℕ) (a b : Fin (n + 2)) (c : C) :
    (rawPairStep (n := n) R square braid w a b)ᴴ *ᵥ wirePoint (⟨n + 3, by omega⟩ : Fin (n + w + 4)) c =
      wirePoint (⟨b.val, by omega⟩ : Fin (n + w + 2)) c := by
  unfold rawPairStep
  rw [wirePoint_mk_eq_split w (by omega : n + 4 + w = n + w + 4) (n + 3) (by omega),
    withSpectators_adjoint_mulVec_init]
  have e : wirePoint (⟨n + 3, by omega⟩ : Fin (n + 4)) c = wirePoint (Fin.last (n + 3)) c := rfl
  rw [e, rawTwoSlotCopy_adjoint_mulVec_newSnd R square braid self flip]
  rfl

include self flip in
/-- **The adjoint of a raw pair step carries the point of the spectator wire `n + 4 + m` to the wire `n + 2 + m`.** -/
theorem rawPairStep_adjoint_mulVec_spect (w : ℕ) (a b : Fin (n + 2)) (m : ℕ) (hm : m < w) (c : C) :
    (rawPairStep (n := n) R square braid w a b)ᴴ *ᵥ wirePoint (⟨n + 4 + m, by omega⟩ : Fin (n + w + 4)) c =
      wirePoint (⟨n + 2 + m, by omega⟩ : Fin (n + w + 2)) c := by
  unfold rawPairStep
  have e1 : wirePoint (⟨n + 4 + m, by omega⟩ : Fin (n + w + 4)) c = fun x : Fin (n + w + 4) → C =>
      wirePoint (⟨m, hm⟩ : Fin w) c (splitCable (n + 4) w (n + w + 4) (by omega) x).2 := rfl
  have e2 : wirePoint (⟨n + 2 + m, by omega⟩ : Fin (n + w + 2)) c = fun y : Fin (n + w + 2) → C =>
      wirePoint (⟨m, hm⟩ : Fin w) c (splitCable (n + 2) w (n + w + 2) (by omega) y).2 := rfl
  rw [e1, e2, withSpectators_adjoint_mulVec_spect w _ _ _ (rawTwoSlotCopy_adjoint_mulVec_unit R square braid self flip
    a b)]

include self flip in
/-- **The adjoint of the raw merges of `p` pairs carries the point of the wire of sort `false` of the pair `j`
(`n + 2 + 2 j`) to the same point of the first old slot of its position pair.** -/
theorem rawPairMerges_adjoint_mulVec_newFst : ∀ (p : ℕ) (cp : Fin p → Fin (n + 2) × Fin (n + 2)) (j : ℕ)
    (hj : j < p) (c : C),
    (rawPairMerges (n := n) R square braid p cp)ᴴ *ᵥ wirePoint (⟨n + 2 + 2 * j, by omega⟩ : Fin (n + 2 * p + 2)) c =
      wirePoint (cp ⟨j, hj⟩).1 c
  | 0, _, _, hj, _ => absurd hj (Nat.not_lt_zero _)
  | p + 1, cp, 0, _, c => by
    rw [rawPairMerges, conjTranspose_mul, ← Matrix.mulVec_mulVec]
    have e := rawPairStep_adjoint_mulVec_newFst (n := n) R square braid self flip (2 * p) (cp 0).1 (cp 0).2 c
    rw [e]
    exact rawPairMerges_adjoint_mulVec_wirePoint R square braid self flip p _ (cp 0).1.val (cp 0).1.isLt c
  | p + 1, cp, j + 1, hj, c => by
    rw [rawPairMerges, conjTranspose_mul, ← Matrix.mulVec_mulVec]
    have e := rawPairStep_adjoint_mulVec_spect (n := n) R square braid self flip (2 * p) (cp 0).1 (cp 0).2 (2 * j)
      (by omega) c
    have i1 : (⟨n + 2 + 2 * (j + 1), by omega⟩ : Fin (n + 2 * (p + 1) + 2)) = ⟨n + 4 + 2 * j, by omega⟩ :=
      Fin.ext (by simp only; omega)
    rw [i1, e]
    exact rawPairMerges_adjoint_mulVec_newFst p (fun j => cp j.succ) j (by omega) c

include self flip in
/-- **The adjoint of the raw merges of `p` pairs carries the point of the wire of sort `true` of the pair `j`
(`n + 3 + 2 j`) to the same point of the second old slot of its position pair.** -/
theorem rawPairMerges_adjoint_mulVec_newSnd : ∀ (p : ℕ) (cp : Fin p → Fin (n + 2) × Fin (n + 2)) (j : ℕ)
    (hj : j < p) (c : C),
    (rawPairMerges (n := n) R square braid p cp)ᴴ *ᵥ wirePoint (⟨n + 3 + 2 * j, by omega⟩ : Fin (n + 2 * p + 2)) c =
      wirePoint (cp ⟨j, hj⟩).2 c
  | 0, _, _, hj, _ => absurd hj (Nat.not_lt_zero _)
  | p + 1, cp, 0, _, c => by
    rw [rawPairMerges, conjTranspose_mul, ← Matrix.mulVec_mulVec]
    have e := rawPairStep_adjoint_mulVec_newSnd (n := n) R square braid self flip (2 * p) (cp 0).1 (cp 0).2 c
    rw [e]
    exact rawPairMerges_adjoint_mulVec_wirePoint R square braid self flip p _ (cp 0).2.val (cp 0).2.isLt c
  | p + 1, cp, j + 1, hj, c => by
    rw [rawPairMerges, conjTranspose_mul, ← Matrix.mulVec_mulVec]
    have e := rawPairStep_adjoint_mulVec_spect (n := n) R square braid self flip (2 * p) (cp 0).1 (cp 0).2
      (2 * j + 1) (by omega) c
    have i1 : (⟨n + 3 + 2 * (j + 1), by omega⟩ : Fin (n + 2 * (p + 1) + 2)) = ⟨n + 4 + (2 * j + 1), by omega⟩ :=
      Fin.ext (by simp only; omega)
    have i2 : (⟨n + 2 + (2 * j + 1), by omega⟩ : Fin (n + 2 * p + 2)) = ⟨n + 3 + 2 * j, by omega⟩ :=
      Fin.ext (by simp only; omega)
    rw [i1, e, i2]
    exact rawPairMerges_adjoint_mulVec_newSnd p (fun j => cp j.succ) j (by omega) c

end Raw

end SymPlGH.CopyPartition
