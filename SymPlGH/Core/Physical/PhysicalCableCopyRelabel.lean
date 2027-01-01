module

public import SymPlGH.Core.CableGroupingRecursion
public import SymPlGH.Core.Physical.PhysicalCableCopyPermutation
public import SymPlGH.Core.RegularProductMatchingSupport

/-!
# Simultaneous relabelling of both copied blocks

Relabelling both grouped blocks is the doubled permutation in
interleaved coordinates. Thus the simultaneous physical relabelling
of the copied blocks acts as the same relabelling on the source.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Equiv Matrix
open scoped Classical Kronecker

variable {q : ℕ}

local notation "ι" => (Fin.castAddEmb q : Fin q ↪ Fin (q + q))
local notation "κ" => (Fin.natAddEmb q : Fin q ↪ Fin (q + q))
local notation "s" => Core.cableCopyOutputShuffle q

private theorem paired_block_relabel (σ : Perm (Fin q)) :
    s * (Perm.viaEmbeddingHom ι σ * Perm.viaEmbeddingHom κ σ) =
      doubledCablePermutation q σ * s := by
  have read₀ (j : Fin q) : s (ι j) = pairedCablePort j 0 := by
    apply Fin.ext
    rw [cableCopyOutputShuffle_val]
    have value : (ι j).val = j.val := rfl
    rw [value, ite_eq_left j.isLt]
    rfl
  have read₁ (j : Fin q) : s (κ j) = pairedCablePort j 1 := by
    apply Fin.ext
    rw [cableCopyOutputShuffle_val]
    change (if q + j.val < q then 2 * (q + j.val) else 2 * (q + j.val - q) + 1) = 2 * j.val + 1
    rw [ite_eq_right (by omega)]
    congr
    omega
  have outsideFirst (i : Fin q) : κ i ∉ Set.range ι := by
    rintro ⟨j, hi⟩
    have value : j.val = q + i.val := congrArg Fin.val hi
    have := j.isLt
    omega
  have outsideSecond (i : Fin q) : ι i ∉ Set.range κ := by
    rintro ⟨j, hi⟩
    have value : q + j.val = i.val := congrArg Fin.val hi
    have := i.isLt
    omega
  apply Equiv.ext
  intro j
  refine Fin.addCases (m := q) (n := q) (fun i => ?_) (fun i => ?_) j
  · change s ((σ.viaEmbedding ι) ((σ.viaEmbedding κ) (ι i))) = doubledCablePermutation q σ (s (ι i))
    rw [Perm.viaEmbedding_apply_of_notMem _ _ _ (outsideSecond i), Perm.viaEmbedding_apply,
      read₀, read₀, doubledCablePermutation_apply, copiedPortSlot_pairedCablePort, copiedPortLeg_pairedCablePort]
  · change s ((σ.viaEmbedding ι) ((σ.viaEmbedding κ) (κ i))) = doubledCablePermutation q σ (s (κ i))
    rw [Perm.viaEmbedding_apply, Perm.viaEmbedding_apply_of_notMem _ _ _ (outsideFirst (σ i)),
      read₁, read₁, doubledCablePermutation_apply, copiedPortSlot_pairedCablePort, copiedPortLeg_pairedCablePort]

variable {C : Type*} [Fintype C] [DecidableEq C] {n : ℕ}
variable (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ) (square : R * R = 1)
  (braid : SatisfiesAdjacentBraid R) (natural : SatisfiesCopyNaturality R)

local notation "width" => (n + 2)
local notation "H" => (Fin (n + 2) → C)
local notation "W" => (Fin ((n + 2) + (n + 2)) → C)
local notation "leftPort" => (Fin.castAddEmb width : Fin width ↪ Fin (width + width))
local notation "rightPort" => (Fin.natAddEmb width : Fin width ↪ Fin (width + width))
local notation "ρ" => physicalExchangeRepresentation R square braid
local notation "D" => physicalCableCopy (n := n) R square braid
local notation "G" => groupedPhysicalCableCopy (n := n) R square braid

include natural in
/-- Simultaneous physical permutation of the two cable blocks
intertwines the physical coproduct. -/
theorem physicalCableCopy_relabel (σ : Perm (Fin width)) :
    (ρ σ ⊗ₖ ρ σ) * D = D * ρ σ := by
  let U : Matrix H H ℂ := ρ σ
  let action : Perm (Fin (width + width)) →* Matrix W W ℂ := ρ
  let shuffle := Core.cableCopyOutputShuffle width
  let l := Perm.viaEmbeddingHom leftPort σ
  let r := Perm.viaEmbeddingHom rightPort σ
  let e : H × H ≃ W := Fin.appendEquiv width width
  let C₀ : Matrix W H ℂ := interleavedCableCopy width
  let I : Matrix H H ℂ := 1
  have commute : shuffle * (l * r) = doubledCablePermutation width σ * shuffle := paired_block_relabel σ
  have through : (l * r) * shuffle⁻¹ = shuffle⁻¹ * doubledCablePermutation width σ := calc
    _ = shuffle⁻¹ * (shuffle * (l * r)) * shuffle⁻¹ := by
      rw [← mul_assoc shuffle⁻¹, inv_mul_cancel, one_mul]
    _ = _ := by
      rw [commute, mul_assoc shuffle⁻¹ (doubledCablePermutation width σ * shuffle) shuffle⁻¹,
        mul_assoc _ shuffle shuffle⁻¹, mul_inv_cancel, mul_one]
  have same : action (l * r) * G = G * U := by
    change action (l * r) * (action shuffle⁻¹ * C₀) = (action shuffle⁻¹ * C₀) * U
    rw [← Matrix.mul_assoc (action (l * r)), ← map_mul, through, map_mul, Matrix.mul_assoc,
      interleavedCableCopy_permutation R square braid natural, ← Matrix.mul_assoc]
  have L : (action l).submatrix e e = U ⊗ₖ I := by
    rw [show action l = localizeMatrix leftPort U from
      physicalExchangeRepresentation_viaEmbedding R square braid leftPort (by intro i; rfl) σ]
    exact localizeMatrix_castAdd_submatrix_append U
  have B : (action r).submatrix e e = I ⊗ₖ U := by
    rw [show action r = localizeMatrix rightPort U from
      physicalExchangeRepresentation_viaEmbedding R square braid rightPort (by intro i; rfl) σ]
    exact localizeMatrix_natAdd_submatrix_append U
  have both : (action (l * r)).submatrix e e = U ⊗ₖ U := by
    rw [map_mul, ← Matrix.submatrix_mul_equiv _ _ e e e, L, B,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  change (U ⊗ₖ U) * Matrix.submatrix G e id = Matrix.submatrix G e id * U
  rw [← both, Matrix.submatrix_mul_equiv]
  have perm := congrArg (fun M : Matrix W H ℂ => M.submatrix e id) same
  rw [perm]
  have comp := Matrix.submatrix_mul_equiv G U e (Equiv.refl H) id
  simpa only [Equiv.coe_refl, Matrix.submatrix_id_id] using comp.symm

end SymPlGH.CopyPartition
