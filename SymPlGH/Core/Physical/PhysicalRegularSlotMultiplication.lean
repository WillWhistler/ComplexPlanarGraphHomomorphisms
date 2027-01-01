module

public import SymPlGH.Core.Physical.PhysicalRegularLastSlotMultiplication
public import SymPlGH.Core.Physical.PhysicalCableCopyRelabel
public import SymPlGH.Core.Physical.PhysicalRegularCopyCovariance

/-!
# The regular slot multiplication in the physical opening

The product commutes with simultaneous relabelling of both copies.
Moving the selected slot to its place therefore transports the
last-slot calculation to every slot of the same opening.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix Equiv
open scoped Classical Kronecker

variable {C : Type*} [Fintype C] [DecidableEq C] {n : ℕ}
variable (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ) (square : R * R = 1)
  (braid : SatisfiesAdjacentBraid R) (self : Rᴴ = R)
  (fix : ∀ c x, R x (fun _ => c) = if x = (fun _ => c) then 1 else 0)
  (natural : SatisfiesCopyNaturality R) (flip : SatisfiesCopyUnitFlip R)

local notation "width" => (n + 2)
local notation "H" => (Fin (n + 2) → C)
local notation "W" => (Fin (n + 3) → C)
local notation "H₁" => (Fin 1 → C)
local notation "I" => (1 : Matrix H H ℂ)
local notation "I₁" => (1 : Matrix H₁ H₁ ℂ)
local notation "P" => Subtype.val (physicalDistinctTupleProjection (n := n) R square braid self fix natural)
local notation "m" => physicalRegularProduct (n := n) R square braid self fix natural
local notation "γ" => physicalRegularSlotMap (n := n) R square braid self fix natural
local notation "L" => physicalRegularLastSlotCopy (n := n) R square braid self fix natural
local notation "D" => physicalCableCopy (n := n) R square braid
local notation "β" => physicalRegularSlotMultiplication (n := n) R square braid self fix natural
local notation "T" => physicalRegularSlotCopy (n := n) R square braid self fix natural
local notation "last" => Fin.last (n + 1)
local notation "v" => (Fin.appendEquiv (n + 2) 1 : H × H₁ ≃ W)
local notation "ρ" => physicalExchangeRepresentation R square braid
local notation "lift" => Perm.viaEmbeddingHom (Fin.castSuccEmb : Fin (n + 2) ↪ Fin (n + 3))

/-- Physical product commutes with simultaneous permuting of its
two input cables. -/
theorem physicalRegularProduct_relabel (σ : Perm (Fin width)) :
    m * (ρ σ ⊗ₖ ρ σ) = ρ σ * m := by
  let U : Matrix H H ℂ := ρ σ
  let V : Matrix H H ℂ := ρ σ⁻¹
  have adj : Vᴴ = U := by
    change (ρ σ⁻¹)ᴴ = _
    rw [physicalExchangeRepresentation_conjTranspose R square braid self, inv_inv]
  have covariance : (V ⊗ₖ V) * D = D * V :=
    physicalCableCopy_relabel R square braid natural σ⁻¹
  have read : Dᴴ * (U ⊗ₖ U) = U * Dᴴ := by
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, adj] using
      congrArg Matrix.conjTranspose covariance
  have commute : U * P = P * U :=
    physicalDistinctTupleProjection_commute R square braid self fix natural σ
  change (P * Dᴴ) * (U ⊗ₖ U) = U * (P * Dᴴ)
  rw [Matrix.mul_assoc, read, ← Matrix.mul_assoc P, ← commute, Matrix.mul_assoc]

private theorem single_wire_extension (σ : Perm (Fin width)) :
    (ρ (lift σ)).submatrix v v = ρ σ ⊗ₖ I₁ := by
  let f : Fin width ↪ Fin (n + 3) := Fin.castSuccEmb
  let M : Matrix H H ℂ := ρ σ
  have place : ρ (lift σ) = localizeMatrix f M :=
    physicalExchangeRepresentation_viaEmbedding R square braid f (by intro i; rfl) σ
  rw [place]
  change (localizeMatrix (Fin.castAddEmb 1) M).submatrix v v = _
  exact localizeMatrix_castAdd_submatrix_append M

private theorem regularSlotMap_relabel (i : Fin width) :
    γ i = ρ (swap last i) * γ last := by
  let J := horizontalCableMatrix (cableUnitMatrix (C := C) (n + 1)) I₁
  let S := swap last i
  let U : Matrix H H ℂ := ρ S
  have terminal : γ last = P * J := by
    rw [physicalRegularSlotMap, swap_self]
    change P * (ρ (1 : Perm (Fin width)) * J) = _
    rw [map_one, Matrix.one_mul]
  have commute : U * P = P * U :=
    physicalDistinctTupleProjection_commute R square braid self fix natural S
  rw [terminal]
  change P * (U * J) = U * (P * J)
  rw [← Matrix.mul_assoc P, ← commute, Matrix.mul_assoc]

include flip in
/-- The product by any slot map equals the corresponding chart
component of supported COPY followed by adjoint. -/
theorem physicalRegularSlotMultiplication_eq_copy (i : Fin width) :
    β i = (T i)ᴴ := by
  let S := swap last i
  let U : Matrix H H ℂ := ρ S
  let V : Matrix H H ℂ := ρ S⁻¹
  let F : Matrix W W ℂ := ρ (lift S⁻¹)
  let G : Matrix W W ℂ := ρ (lift S)
  have act : γ i = U * γ last := regularSlotMap_relabel R square braid self fix natural i
  have inverse : U * V = I := by
    change ρ S * ρ S⁻¹ = I
    rw [← map_mul, mul_inv_cancel, map_one]
  have split : I ⊗ₖ γ i = (U ⊗ₖ U) * ((I ⊗ₖ γ last) * (V ⊗ₖ I₁)) := by
    rw [act, ← Matrix.mul_kronecker_mul, Matrix.mul_one, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, inverse]
  have prod : m * (U ⊗ₖ U) = U * m := physicalRegularProduct_relabel R square braid self fix natural S
  have move : m * (I ⊗ₖ γ i) = U * ((m * (I ⊗ₖ γ last)) * (V ⊗ₖ I₁)) := by
    rw [split, ← Matrix.mul_assoc m, prod]
    simp only [Matrix.mul_assoc]
  have final : F.submatrix v v = V ⊗ₖ I₁ :=
    single_wire_extension R square braid S⁻¹
  have reindex : (m * (I ⊗ₖ γ i)).submatrix id (Equiv.symm v) = U * (β last * F) := by
    rw [move, ← final]
    let M := m * (I ⊗ₖ γ last)
    let N := M.submatrix id (Equiv.symm v)
    have read : N.submatrix id v = M := by
      simp only [N, Matrix.submatrix_submatrix, Function.id_comp, Equiv.symm_comp_self, Matrix.submatrix_id_id]
    have comp := Matrix.submatrix_mul_equiv N F id v v
    rw [read] at comp
    have before : (M * (F.submatrix v v)).submatrix id (Equiv.symm v) = N * F := by
      rw [comp, Matrix.submatrix_submatrix, Function.id_comp, Equiv.self_comp_symm, Matrix.submatrix_id_id]
    change (U * (M * F.submatrix v v)).submatrix id (Equiv.symm v) = U * (β last * F)
    have compU := Matrix.submatrix_mul_equiv U (M * F.submatrix v v) id (Equiv.refl H) (Equiv.symm v)
    simpa only [Equiv.coe_refl, Matrix.submatrix_id_id, before, physicalRegularSlotMultiplication, N, M] using compU.symm
  have adjV : Vᴴ = U := by
    change (ρ S⁻¹)ᴴ = _
    rw [physicalExchangeRepresentation_conjTranspose R square braid self, inv_inv]
  have adjG : Gᴴ = F := by
    change (ρ (lift S))ᴴ = ρ (lift S⁻¹)
    rw [physicalExchangeRepresentation_conjTranspose R square braid self, map_inv lift]
  have copied : T i = G * L * V := by
    have moved := physicalRegularSlotCopy_of_mover R square braid self fix natural S
    rw [show S last = i from swap_apply_left _ _] at moved
    exact moved
  change (m * (I ⊗ₖ γ i)).submatrix id (Equiv.symm v) = (T i)ᴴ
  rw [reindex, physicalRegularSlotMultiplication_last R square braid self fix natural flip,
    copied, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, adjV, adjG]

end SymPlGH.CopyPartition
