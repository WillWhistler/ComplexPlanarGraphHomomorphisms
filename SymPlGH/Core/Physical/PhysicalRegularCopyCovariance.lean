module

public import SymPlGH.Core.Physical.PhysicalRegularOpeningCopy

/-!
# Relabelling slots in the physical regular opening

Changing the permutation used to place a COPY does not change the
placement when it sends the copied port to the same slot. This
gives exact covariance for both one and two appended wires.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Equiv Matrix
open scoped Classical

variable {k : ℕ}

private theorem exists_prefix_perm_of_fixLast
    (σ : Perm (Fin (k + 1))) (fixed : σ (Fin.last k) = Fin.last k) :
    ∃ π : Perm (Fin k), Perm.viaEmbeddingHom Fin.castSuccEmb π = σ := by
  let f : Fin k ↪ Fin (k + 1) := Fin.castSuccEmb
  have mem (i : Fin (k + 1)) : i ∈ Set.range f ↔ i ≠ Fin.last k := by
    constructor
    · rintro ⟨j, rfl⟩
      exact Fin.castSucc_ne_last j
    · exact Fin.eq_castSucc_of_ne_last
  have stable (i : Fin (k + 1)) : σ i ∈ Set.range f ↔ i ∈ Set.range f := by
    have read : σ i = Fin.last k ↔ i = Fin.last k := by
      calc
        σ i = Fin.last k ↔ σ i = σ (Fin.last k) := by rw [fixed]
        _ ↔ _ := σ.injective.eq_iff
    simpa only [mem] using not_congr read
  let e := Equiv.ofInjective f f.injective
  let τ := e.trans ((σ.subtypePerm stable).trans e.symm)
  refine ⟨τ, ?_⟩
  apply Equiv.ext
  intro i
  rw [Perm.viaEmbeddingHom_apply]
  by_cases inside : i ∈ Set.range f
  · obtain ⟨a, rfl⟩ := inside
    rw [Perm.viaEmbedding_apply]
    change (e (τ a)).val = σ (f a)
    simp only [τ, Equiv.trans_apply, Equiv.apply_symm_apply, Perm.subtypePerm_apply]
    rfl
  · rw [Perm.viaEmbedding_apply_of_notMem _ _ _ inside]
    have h : i = Fin.last k := by
      by_contra different
      exact inside ((mem i).2 different)
    rw [h, fixed]

variable {C : Type*} [Fintype C] [DecidableEq C] {n : ℕ}
variable (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ)
  (square : R * R = 1) (braid : SatisfiesAdjacentBraid R) (self : Rᴴ = R)
  (fix : ∀ c x, R x (fun _ => c) = if x = (fun _ => c) then 1 else 0)
  (natural : SatisfiesCopyNaturality R)

local notation "O" => Subtype.val (physicalDistinctTupleProjection (n := n) R square braid self fix natural)
local notation "D" => copyLastWireMatrix (C := C) (K := ℂ) (n := n + 1)
local notation "L" => physicalRegularLastSlotCopy (n := n) R square braid self fix natural
local notation "U" => physicalRegularSlotCopy (n := n) R square braid self fix natural
local notation "V" => physicalRegularTwoSlotCopy (n := n) R square braid self fix natural
local notation "f₀" => (Fin.castSuccEmb : Fin (n + 1) ↪ Fin (n + 2))
local notation "f₁" => (Fin.castSuccEmb : Fin (n + 2) ↪ Fin (n + 3))
local notation "f₂" => (Fin.castSuccEmb : Fin (n + 3) ↪ Fin (n + 4))
local notation "ρ₀" => physicalExchangeRepresentation (n := n + 1) R square braid
local notation "ρ₁" => physicalExchangeRepresentation (n := n + 2) R square braid
local notation "ρ₂" => physicalExchangeRepresentation (n := n + 3) R square braid
local notation "lift₀" => Perm.viaEmbeddingHom f₀
local notation "lift₁" => Perm.viaEmbeddingHom f₁
local notation "lift₂" => Perm.viaEmbeddingHom f₂
local notation "last₀" => Fin.last (n + 1)

private theorem copyLast_intertwine_of_fixLast (σ : Perm (Fin (n + 2)))
    (fixed : σ last₀ = last₀) :
    ρ₁ (lift₁ σ) * D = D * ρ₀ σ := by
  obtain ⟨π, rfl⟩ := exists_prefix_perm_of_fixLast σ fixed
  rw [physicalExchangeRepresentation_viaEmbedding R square braid f₁ (by intro a; rfl),
    physicalExchangeRepresentation_viaEmbedding R square braid f₀ (by intro a; rfl),
    localizeMatrix_trans]
  apply copyLastWireMatrix_localize
  rintro ⟨a, ha⟩
  exact Fin.castSucc_ne_last a ha

private theorem regularLastSlot_intertwine_of_fixLast (σ : Perm (Fin (n + 2)))
    (fixed : σ last₀ = last₀) :
    ρ₁ (lift₁ σ) * L = L * ρ₀ σ := by
  change ρ₁ (lift₁ σ) * (D * O) = (D * O) * ρ₀ σ
  rw [← Matrix.mul_assoc (ρ₁ _) D, copyLast_intertwine_of_fixLast R square braid σ fixed,
    Matrix.mul_assoc, physicalDistinctTupleProjection_commute R square braid self fix natural,
    ← Matrix.mul_assoc]

/-- A permutation moving the last wire to a given slot gives the
same supported COPY as any other such permutation. -/
theorem physicalRegularSlotCopy_of_mover (σ : Perm (Fin (n + 2))) :
    U (σ last₀) = ρ₁ (lift₁ σ) * L * ρ₀ σ⁻¹ := by
  let s := swap last₀ (σ last₀)
  let π := s⁻¹ * σ
  have move : s last₀ = σ last₀ := swap_apply_left _ _
  have same : s * π = σ := by rw [show π = s⁻¹ * σ from rfl, ← mul_assoc, mul_inv_cancel, one_mul]
  have fixed : π last₀ = last₀ := by
    change s⁻¹ (σ last₀) = last₀
    rw [← move]
    exact s.symm_apply_apply _
  have read : ρ₁ (lift₁ π) * L = L * ρ₀ π :=
    regularLastSlot_intertwine_of_fixLast R square braid self fix natural π fixed
  calc
    U (σ last₀) = ρ₁ (lift₁ s) * L * ρ₀ s⁻¹ := by
      change ρ₁ (lift₁ s) * L * (ρ₀ s)ᴴ = _
      rw [physicalExchangeRepresentation_conjTranspose R square braid self]
    _ = ρ₁ (lift₁ (s * π)) * L * ρ₀ (s * π)⁻¹ := by
      rw [_root_.mul_inv_rev, map_mul lift₁, map_mul ρ₁, map_mul ρ₀]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (ρ₁ (lift₁ π)), read, Matrix.mul_assoc L,
        ← Matrix.mul_assoc (ρ₀ π), ← map_mul, mul_inv_cancel, map_one, Matrix.one_mul]
    _ = _ := by rw [same]

/-- Permuting the old ports moves the slot at which the extra wire
has been copied. -/
theorem physicalRegularSlotCopy_covariant (σ : Perm (Fin (n + 2))) (i : Fin (n + 2)) :
    ρ₁ (lift₁ σ) * U i = U (σ i) * ρ₀ σ := by
  let s := swap last₀ i
  have original : s last₀ = i := swap_apply_left _ _
  rw [← original, physicalRegularSlotCopy_of_mover R square braid self fix natural s]
  change ρ₁ (lift₁ σ) * (ρ₁ (lift₁ s) * L * ρ₀ s⁻¹) = U (σ (s last₀)) * ρ₀ σ
  change _ = U ((σ * s) last₀) * ρ₀ σ
  rw [physicalRegularSlotCopy_of_mover R square braid self fix natural (σ * s), map_mul lift₁,
    map_mul ρ₁, _root_.mul_inv_rev, map_mul ρ₀]
  simp only [Matrix.mul_assoc]
  rw [← map_mul, inv_mul_cancel, map_one, Matrix.mul_one]

/-- The two-slot placements are simultaneously covariant under a
permutation of the old ports. -/
theorem physicalRegularTwoSlotCopy_covariant (σ : Perm (Fin (n + 2))) (i j : Fin (n + 2)) :
    ρ₂ (lift₂ (lift₁ σ)) * V i j = V (σ i) (σ j) * ρ₀ σ := by
  have lift : ρ₂ (lift₂ (lift₁ σ)) = appendWireMatrix (ρ₁ (lift₁ σ)) := by
    rw [appendWireMatrix_eq_localize]
    exact physicalExchangeRepresentation_viaEmbedding R square braid f₂ (by intro a; rfl) _
  have liftOne : ρ₁ (lift₁ σ) = appendWireMatrix (ρ₀ σ) := by
    rw [appendWireMatrix_eq_localize]
    exact physicalExchangeRepresentation_viaEmbedding R square braid f₁ (by intro a; rfl) _
  rw [physicalRegularTwoSlotCopy, physicalRegularTwoSlotCopy, lift,
    ← Matrix.mul_assoc (appendWireMatrix _), ← appendWireMatrix_mul,
    physicalRegularSlotCopy_covariant R square braid self fix natural σ i,
    appendWireMatrix_mul, ← liftOne, Matrix.mul_assoc (appendWireMatrix (U (σ i))),
    physicalRegularSlotCopy_covariant R square braid self fix natural σ j,
    ← Matrix.mul_assoc]

end SymPlGH.CopyPartition
