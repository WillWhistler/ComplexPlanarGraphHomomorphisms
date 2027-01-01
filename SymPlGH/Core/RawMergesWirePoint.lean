module

public import SymPlGH.Core.Physical.PhysicalRawMerges
public import SymPlGH.Core.CopyUnitPlacement

/-!
# The adjoints of the raw merges keep the points of one old wire (Sections 13 and 15)

Section 13 (opened points: the merges copy slots into new wires; the crossings are natural for
the COPY and flip the unit), Section 15 (the old slot maps into it by the relative unit).

`wirePoint k c` is the point `c` on the wire `k` with all labels on the other wires. For an exchange `R` that flips
the unit (`SatisfiesCopyUnitFlip`) and squares to the identity:

* `unitFlip_unit`, `unitFlip_zero`: `R` fixes the unit of two wires and moves a point of the first wire to the second;
* `placedExchange_mulVec_wirePoint`, `physicalExchangeRepresentation_mulVec_wirePoint`: **the exchanges move the
  points of one wire along the permutation**, `ρ(σ) e_k = e_(σ k)`;
* `copyLastWireMatrix_adjoint_mulVec_wirePoint`, `appendWireMatrix_adjoint_mulVec_init`,
  `withSpectators_adjoint_mulVec_init`: the adjoint of the COPY of the last wire keeps the points of the other wires;
  a wire appended to a map, or spectators beside it, keep its action on the points of the first wires;
* `rawSlotCopy_adjoint_mulVec_wirePoint`, `rawTwoSlotCopy_adjoint_mulVec_wirePoint`,
  `rawPairStep_adjoint_mulVec_wirePoint`, `rawPairMerges_adjoint_mulVec_wirePoint`: **the adjoints of the raw copies
  of slots and of the raw merges of pairs keep the points of each old wire**.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Equiv Matrix
open scoped Kronecker

variable {C : Type*} [Fintype C] [DecidableEq C]

/-- **The point `c` on the wire `k`**, with all labels on the other wires. -/
def wirePoint {N : ℕ} (k : Fin N) (c : C) : (Fin N → C) → ℂ := fun x => if x k = c then 1 else 0

section Exchange

variable (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ) (square : R * R = 1) (braid : SatisfiesAdjacentBraid R)
  (flip : SatisfiesCopyUnitFlip R)

include flip in
/-- An exchange flipping the unit fixes the unit of the two wires. -/
theorem unitFlip_unit : R *ᵥ (fun _ => 1) = fun _ => 1 := by
  have hs : (fun _ : Fin 2 → C => (1 : ℂ)) = ∑ c : C, fun x : Fin 2 → C => if x (1 : Fin 2) = c then 1 else 0 := by
    funext x
    simp [Finset.sum_apply]
  have hs' : (fun _ : Fin 2 → C => (1 : ℂ)) = ∑ c : C, fun x : Fin 2 → C => if x (0 : Fin 2) = c then 1 else 0 := by
    funext x
    simp [Finset.sum_apply]
  conv_lhs => rw [hs, Matrix.mulVec_sum]
  conv_rhs => rw [hs']
  exact Finset.sum_congr rfl fun c _ => flip c

include square flip in
/-- An exchange flipping the unit moves a point of the first wire to the second. -/
theorem unitFlip_zero (c : C) :
    R *ᵥ (fun x : Fin 2 → C => if x (0 : Fin 2) = c then 1 else 0) = fun x => if x (1 : Fin 2) = c then 1 else 0 := by
  rw [← flip c, Matrix.mulVec_mulVec, square, Matrix.one_mulVec]

include square flip in
/-- **An adjacent exchange moves the points of one wire along the transposition.** -/
theorem placedExchange_mulVec_wirePoint {n : ℕ} (i : Fin n) (k : Fin (n + 1)) (c : C) :
    placedExchange R i *ᵥ wirePoint k c = wirePoint (adjacentSwap i k) c := by
  have h0 : adjacentWirePorts i 0 = i.castSucc := Fin.ext rfl
  have h1 : adjacentWirePorts i 1 = i.succ := Fin.ext rfl
  have hrange : ∀ j : Fin (n + 1), j ∈ Set.range (adjacentWirePorts i) ↔ j = i.castSucc ∨ j = i.succ := by
    intro j
    constructor
    · rintro ⟨p, rfl⟩
      fin_cases p
      · exact Or.inl h0
      · exact Or.inr h1
    · rintro (rfl | rfl)
      · exact ⟨0, h0⟩
      · exact ⟨1, h1⟩
  funext a
  unfold placedExchange
  by_cases hk0 : k = i.castSucc
  · subst hk0
    have e : wirePoint i.castSucc c = fun b : Fin (n + 1) → C =>
        (fun y : Fin 2 → C => if y (0 : Fin 2) = c then (1 : ℂ) else 0) (b ∘ adjacentWirePorts i) *
          (fun _ : {j // j ∉ Set.range (adjacentWirePorts i)} → C => (1 : ℂ)) (fun j => b j.val) := by
      funext b
      simp [wirePoint, h0]
    rw [e]
    calc _ = (R *ᵥ fun y : Fin 2 → C => if y (0 : Fin 2) = c then (1 : ℂ) else 0) (a ∘ adjacentWirePorts i) *
          (fun _ : {j // j ∉ Set.range (adjacentWirePorts i)} → C => (1 : ℂ)) (fun j => a j.val) := by
          convert localizeMatrix_mulVec_factor (adjacentWirePorts i) R
            (fun y : Fin 2 → C => if y (0 : Fin 2) = c then (1 : ℂ) else 0) (fun _ => (1 : ℂ)) a
      _ = _ := by
          rw [unitFlip_zero R square flip c]
          simp [wirePoint, adjacentSwap, h1]
  by_cases hk1 : k = i.succ
  · subst hk1
    have e : wirePoint i.succ c = fun b : Fin (n + 1) → C =>
        (fun y : Fin 2 → C => if y (1 : Fin 2) = c then (1 : ℂ) else 0) (b ∘ adjacentWirePorts i) *
          (fun _ : {j // j ∉ Set.range (adjacentWirePorts i)} → C => (1 : ℂ)) (fun j => b j.val) := by
      funext b
      simp [wirePoint, h1]
    rw [e]
    calc _ = (R *ᵥ fun y : Fin 2 → C => if y (1 : Fin 2) = c then (1 : ℂ) else 0) (a ∘ adjacentWirePorts i) *
          (fun _ : {j // j ∉ Set.range (adjacentWirePorts i)} → C => (1 : ℂ)) (fun j => a j.val) := by
          convert localizeMatrix_mulVec_factor (adjacentWirePorts i) R
            (fun y : Fin 2 → C => if y (1 : Fin 2) = c then (1 : ℂ) else 0) (fun _ => (1 : ℂ)) a
      _ = _ := by
          rw [flip c]
          simp [wirePoint, adjacentSwap, h0]
  · have hk : k ∉ Set.range (adjacentWirePorts i) := by
      rw [hrange]
      exact fun h => h.elim hk0 hk1
    have e : wirePoint k c = fun b : Fin (n + 1) → C =>
        (fun _ : Fin 2 → C => (1 : ℂ)) (b ∘ adjacentWirePorts i) *
          (fun b' : {j // j ∉ Set.range (adjacentWirePorts i)} → C => if b' ⟨k, hk⟩ = c then (1 : ℂ) else 0)
            (fun j => b j.val) := by
      funext b
      simp [wirePoint]
    rw [e]
    calc _ = (R *ᵥ fun _ : Fin 2 → C => (1 : ℂ)) (a ∘ adjacentWirePorts i) *
          (fun b' : {j // j ∉ Set.range (adjacentWirePorts i)} → C => if b' ⟨k, hk⟩ = c then (1 : ℂ) else 0)
            (fun j => a j.val) := by
          convert localizeMatrix_mulVec_factor (adjacentWirePorts i) R (fun _ => (1 : ℂ))
            (fun b' : {j // j ∉ Set.range (adjacentWirePorts i)} → C => if b' ⟨k, hk⟩ = c then (1 : ℂ) else 0) a
      _ = _ := by
          rw [unitFlip_unit R flip]
          simp [wirePoint, adjacentSwap, swap_apply_of_ne_of_ne hk0 hk1]

include square flip in
/-- **The exchanges move the points of one wire along the permutation**: `ρ(σ) e_k = e_(σ k)`. -/
theorem physicalExchangeRepresentation_mulVec_wirePoint {n : ℕ} (σ : Perm (Fin (n + 1))) (k : Fin (n + 1))
    (c : C) :
    physicalExchangeRepresentation R square braid σ *ᵥ wirePoint k c = wirePoint (σ k) c := by
  let ρ : Perm (Fin (n + 1)) →* _ := physicalExchangeRepresentation R square braid
  let stable : Submonoid (Perm (Fin (n + 1))) := {
    carrier := {τ | ∀ k c, ρ τ *ᵥ wirePoint k c = wirePoint (τ k) c}
    one_mem' := by
      intro k c
      change ρ 1 *ᵥ wirePoint k c = wirePoint ((1 : Perm (Fin (n + 1))) k) c
      simp
    mul_mem' := by
      intro a b ha hb k c
      change ρ (a * b) *ᵥ wirePoint k c = wirePoint ((a * b) k) c
      rw [map_mul, ← Matrix.mulVec_mulVec, hb, ha, Perm.mul_apply] }
  have included : Submonoid.closure (Set.range (adjacentSwap (n := n))) ≤ stable := by
    apply Submonoid.closure_le.mpr
    rintro _ ⟨i, rfl⟩ k c
    change physicalExchangeRepresentation R square braid (adjacentSwap i) *ᵥ wirePoint k c = _
    rw [physicalExchangeRepresentation_swap]
    exact placedExchange_mulVec_wirePoint R square flip i k c
  rw [adjacentSwap_closure] at included
  exact included (Submonoid.mem_top σ) k c

end Exchange

/-! ### The COPY of the last wire, appended wires and spectators -/

/-- **The adjoint of the COPY of the last wire keeps the points of the other wires.** -/
theorem copyLastWireMatrix_adjoint_mulVec_wirePoint {n : ℕ} (k : Fin (n + 1)) (c : C) :
    (copyLastWireMatrix (C := C) (K := ℂ) (n := n))ᴴ *ᵥ wirePoint k.castSucc c = wirePoint k c := by
  funext x
  simp only [Matrix.mulVec, dotProduct, conjTranspose_apply, copyLastWireMatrix]
  rw [Finset.sum_eq_single (appendLastCopy x)]
  · simp [wirePoint, appendLastCopy]
  · intro y _ hy
    simp [Ne.symm hy]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **A wire appended to a map keeps its action on the points of the first wires.** -/
theorem appendWireMatrix_adjoint_mulVec_init {a b : ℕ} (X : Matrix (Fin a → C) (Fin b → C) ℂ)
    (v : (Fin a → C) → ℂ) :
    (appendWireMatrix X)ᴴ *ᵥ (fun x : Fin (a + 1) → C => v (Fin.init x)) =
      fun y : Fin (b + 1) → C => (Xᴴ *ᵥ v) (Fin.init y) := by
  funext y
  simp only [Matrix.mulVec, dotProduct, conjTranspose_apply, appendWireMatrix_apply]
  rw [← (Fin.snocEquiv (fun _ : Fin (a + 1) => C)).sum_comp, Fintype.sum_prod_type]
  have hs : ∀ (t : C) (x' : Fin a → C), (Fin.snocEquiv (fun _ : Fin (a + 1) => C)) (t, x') = Fin.snoc x' t :=
    fun _ _ => rfl
  simp only [hs, Fin.snoc_last, Fin.init_snoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [Finset.sum_eq_single (y (Fin.last b))]
  · simp
  · intro t _ ht
    simp [ht]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **Spectators beside a map keep its action on the points of the first wires.** -/
theorem withSpectators_adjoint_mulVec_init (w : ℕ) {a b N M : ℕ} (hN : a + w = N) (hM : b + w = M)
    (X : Matrix (Fin a → C) (Fin b → C) ℂ) (v : (Fin a → C) → ℂ) :
    (withSpectators w hN hM X)ᴴ *ᵥ (fun x : Fin N → C => v (splitCable a w N hN x).1) =
      fun y : Fin M → C => (Xᴴ *ᵥ v) (splitCable b w M hM y).1 := by
  funext y
  simp only [Matrix.mulVec, dotProduct, conjTranspose_apply, withSpectators, submatrix_apply, kroneckerMap_apply]
  rw [Fintype.sum_equiv (splitCable a w N hN) _
    (fun p => star (X p.1 (splitCable b w M hM y).1 * (1 : Matrix (Fin w → C) (Fin w → C) ℂ) p.2
      (splitCable b w M hM y).2) * v p.1) (fun _ => rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [Finset.sum_eq_single (splitCable b w M hM y).2]
  · simp
  · intro t _ ht
    simp [Matrix.one_apply_ne ht]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-! ### The raw copies and merges -/

section Raw

variable {n : ℕ} (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ) (square : R * R = 1) (braid : SatisfiesAdjacentBraid R)
  (self : Rᴴ = R) (flip : SatisfiesCopyUnitFlip R)

include self flip in
/-- **The adjoint of the raw copy of a slot keeps the points of the old wires.** -/
theorem rawSlotCopy_adjoint_mulVec_wirePoint (i k : Fin (n + 2)) (c : C) :
    (rawSlotCopy (n := n) R square braid i)ᴴ *ᵥ wirePoint k.castSucc c = wirePoint k c := by
  unfold rawSlotCopy
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    physicalExchangeRepresentation_conjTranspose _ _ _ self, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    physicalExchangeRepresentation_mulVec_wirePoint R square braid flip, ← map_inv, Perm.viaEmbeddingHom_apply]
  have e : (Perm.viaEmbedding (swap (Fin.last (n + 1)) i)⁻¹ (Fin.castSuccEmb : Fin (n + 2) ↪ Fin (n + 3)))
      k.castSucc = ((swap (Fin.last (n + 1)) i)⁻¹ k).castSucc :=
    Perm.viaEmbedding_apply _ Fin.castSuccEmb k
  rw [e, copyLastWireMatrix_adjoint_mulVec_wirePoint, physicalExchangeRepresentation_mulVec_wirePoint R square braid
    flip, Perm.inv_def, Equiv.apply_symm_apply]

omit [Fintype C] in
/-- The point of a wire of the first wires, read through the appended wire. -/
theorem wirePoint_castSucc_eq_init {a : ℕ} (k : Fin a) (c : C) :
    wirePoint k.castSucc c = fun x : Fin (a + 1) → C => wirePoint k c (Fin.init x) := rfl

include self flip in
/-- **The adjoint of the raw copy of two slots keeps the points of the old wires.** -/
theorem rawTwoSlotCopy_adjoint_mulVec_wirePoint (a b k : Fin (n + 2)) (c : C) :
    (rawTwoSlotCopy (n := n) R square braid a b)ᴴ *ᵥ wirePoint k.castSucc.castSucc c = wirePoint k c := by
  unfold rawTwoSlotCopy
  rw [conjTranspose_mul, ← Matrix.mulVec_mulVec, wirePoint_castSucc_eq_init, appendWireMatrix_adjoint_mulVec_init,
    rawSlotCopy_adjoint_mulVec_wirePoint R square braid self flip, ← wirePoint_castSucc_eq_init,
    rawSlotCopy_adjoint_mulVec_wirePoint R square braid self flip]

omit [Fintype C] in
/-- The point of a wire of the first wires, read through the spectators. -/
theorem wirePoint_mk_eq_split (w : ℕ) {a N : ℕ} (hN : a + w = N) (k : ℕ) (hk : k < a) (c : C) :
    wirePoint (⟨k, by omega⟩ : Fin N) c =
      fun x : Fin N → C => wirePoint (⟨k, hk⟩ : Fin a) c (splitCable a w N hN x).1 :=
  rfl

include self flip in
/-- **The adjoint of the raw copy of two slots beside spectators keeps the points of the old wires.** -/
theorem rawPairStep_adjoint_mulVec_wirePoint (w : ℕ) (a b : Fin (n + 2)) (k : ℕ) (hk : k < n + 2) (c : C) :
    (rawPairStep (n := n) R square braid w a b)ᴴ *ᵥ wirePoint (⟨k, by omega⟩ : Fin (n + w + 4)) c =
      wirePoint (⟨k, by omega⟩ : Fin (n + w + 2)) c := by
  unfold rawPairStep
  rw [wirePoint_mk_eq_split w (by omega : n + 4 + w = n + w + 4) k (by omega), withSpectators_adjoint_mulVec_init]
  have e : wirePoint (⟨k, by omega⟩ : Fin (n + 4)) c = wirePoint (⟨k, hk⟩ : Fin (n + 2)).castSucc.castSucc c := rfl
  rw [e, rawTwoSlotCopy_adjoint_mulVec_wirePoint R square braid self flip]
  rfl

include self flip in
/-- **The adjoints of the raw merges of pairs keep the points of the old wires.** -/
theorem rawPairMerges_adjoint_mulVec_wirePoint : ∀ (p : ℕ) (cp : Fin p → Fin (n + 2) × Fin (n + 2)) (k : ℕ)
    (hk : k < n + 2) (c : C),
    (rawPairMerges (n := n) R square braid p cp)ᴴ *ᵥ wirePoint (⟨k, by omega⟩ : Fin (n + 2 * p + 2)) c =
      wirePoint (⟨k, hk⟩ : Fin (n + 2)) c
  | 0, cp, k, hk, c => by
    rw [rawPairMerges, conjTranspose_one, Matrix.one_mulVec]
  | p + 1, cp, k, hk, c => by
    rw [rawPairMerges, conjTranspose_mul, ← Matrix.mulVec_mulVec]
    have e := rawPairStep_adjoint_mulVec_wirePoint (n := n) R square braid self flip (2 * p) (cp 0).1 (cp 0).2 k hk c
    rw [e]
    exact rawPairMerges_adjoint_mulVec_wirePoint p (fun j => cp j.succ) k hk c

end Raw

end SymPlGH.CopyPartition
