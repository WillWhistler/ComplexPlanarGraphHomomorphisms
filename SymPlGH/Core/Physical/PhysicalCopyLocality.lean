module

public import SymPlGH.Core.Physical.PhysicalExchangeLocality
public import SymPlGH.Core.Physical.PhysicalCopyPairRelations

/-!
# Localizing physical COPY tests to an interval

The first-pair test is coordinate COPY on its two ports. The
coherent exchange carries every conjugate of that test along a
consecutive embedding.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Equiv Matrix
open scoped Classical

variable {C : Type*} [Fintype C] [DecidableEq C]

/-- Moving a whole interval to a larger cable moves each physical
equality test to the corresponding pair in that cable. -/
theorem physicalCopyPairTest_localize {m n : ℕ}
    (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ) (square : R * R = 1)
    (braid : SatisfiesAdjacentBraid R) (self : Rᴴ = R)
    (fix : ∀ c x, R x (fun _ => c) = if x = (fun _ => c) then 1 else 0)
    (natural : SatisfiesCopyNaturality R)
    (f : Fin (m + 2) ↪ Fin (n + 2)) (consecutive : PreservesConsecutivePorts f)
    (i j : Fin (m + 2)) :
    localizeMatrix f (physicalCopyPairTest R square braid i j) =
      physicalCopyPairTest R square braid (f i) (f j) := by
  by_cases same : i = j
  · subst j
    simp
  let a := firstOfPair m
  let b := secondOfPair m
  have read : (f a).val + 1 = (f b).val := consecutive (⟨0, by omega⟩ : Fin (m + 1))
  have base : localizeMatrix f (physicalCopyPairTest R square braid a b) =
      physicalCopyPairTest R square braid (f a) (f b) := by
    simp only [a, b, physicalCopyPairTest_first R square braid self fix,
      localizeMatrix_coordinateEqualityProjection]
    exact (physicalCopyPairTest_consecutive R square braid self fix natural read).symm
  let x : Fin 2 → Fin (m + 2) := ![i, j]
  have injective : x.Injective := by
    intro u v h
    fin_cases u <;> fin_cases v <;> simp_all [x]
  let origin := adjacentWirePorts (⟨0, by omega⟩ : Fin (m + 1))
  obtain ⟨σ, hσ⟩ := Perm.exists_extending_pair origin x origin.injective injective
  have hi : σ a = i := hσ 0
  have hj : σ b = j := hσ 1
  let τ := Perm.viaEmbeddingHom f σ
  have hia : τ (f a) = f i := by
    change (σ.viaEmbedding f) (f a) = f i
    rw [Perm.viaEmbedding_apply, hi]
  have hjb : τ (f b) = f j := by
    change (σ.viaEmbedding f) (f b) = f j
    rw [Perm.viaEmbedding_apply, hj]
  have inside := physicalCopyPairTest_covariant R square braid self fix σ a b
  rw [hi, hj] at inside
  have outside := physicalCopyPairTest_covariant R square braid self fix τ (f a) (f b)
  rw [hia, hjb] at outside
  rw [← inside, ← outside, ← base]
  unfold conjugateByPermutation
  rw [map_mul, map_mul, ← physicalExchangeRepresentation_viaEmbedding R square braid f consecutive,
    ← physicalExchangeRepresentation_viaEmbedding R square braid f consecutive, map_inv]

end SymPlGH.CopyPartition
