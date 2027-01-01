module

public import SymPlGH.Core.FirstPairStabilizer
public import SymPlGH.Core.Physical.PhysicalExchangeRepresentation
public import Mathlib.Tactic.FinCases

/-!
# Localizing coherent exchange to an interval

An embedding preserving consecutive positions carries each adjacent
exchange to the same box on the larger cable. The generators
determine the permutation action, so the whole action restricts
to that interval.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Equiv Matrix
open scoped Classical

/-- Every two consecutive ports are still consecutive under the
embedding, in the same order. -/
def PreservesConsecutivePorts {m n : ℕ} (f : Fin (m + 1) ↪ Fin (n + 1)) : Prop :=
  ∀ i : Fin m, (f i.castSucc).val + 1 = (f i.succ).val

private theorem place_adjacentSwap {m n : ℕ} (f : Fin (m + 1) ↪ Fin (n + 1))
    (consecutive : PreservesConsecutivePorts f) (i : Fin m) :
    ∃ j : Fin n,
      Perm.viaEmbeddingHom f (adjacentSwap i) = adjacentSwap j ∧
      (adjacentWirePorts i).trans f = adjacentWirePorts j := by
  have h := consecutive i
  let j : Fin n := ⟨(f i.castSucc).val, by have := (f i.succ).isLt; omega⟩
  have hleft : j.castSucc = f i.castSucc := Fin.ext rfl
  have hright : j.succ = f i.succ := Fin.ext h
  refine ⟨j, ?_, ?_⟩
  · simp only [adjacentSwap, viaEmbeddingHom_swap, hleft, hright]
  · apply Function.Embedding.ext
    intro q
    fin_cases q
    · exact hleft.symm
    · exact hright.symm

variable {C K : Type*} [Fintype C] [DecidableEq C] [CommSemiring K]

/-- Extending a permutation by the identity off a consecutive
interval localizes its physical exchange operator to that interval. -/
theorem physicalExchangeRepresentation_viaEmbedding {m n : ℕ}
    (R : Matrix (Fin 2 → C) (Fin 2 → C) K)
    (square : R * R = 1) (braid : SatisfiesAdjacentBraid R)
    (f : Fin (m + 1) ↪ Fin (n + 1)) (consecutive : PreservesConsecutivePorts f)
    (σ : Perm (Fin (m + 1))) :
    physicalExchangeRepresentation R square braid (Perm.viaEmbeddingHom f σ) =
      localizeMatrix f (physicalExchangeRepresentation R square braid σ) := by
  let extended := (physicalExchangeRepresentation R square braid).comp (Perm.viaEmbeddingHom f)
  let placed := (localizeMatrix (C := C) (K := K) f).toMonoidHom.comp
    (physicalExchangeRepresentation R square braid)
  have same : extended = placed := by
    apply adjacentExchangeRepresentation_unique
    intro i
    change physicalExchangeRepresentation R square braid (Perm.viaEmbeddingHom f (adjacentSwap i)) =
      localizeMatrix f (physicalExchangeRepresentation R square braid (adjacentSwap i))
    obtain ⟨j, read, layout⟩ := place_adjacentSwap f consecutive i
    rw [read, physicalExchangeRepresentation_swap, physicalExchangeRepresentation_swap,
      placedExchange, placedExchange, localizeMatrix_trans, layout]
  exact DFunLike.congr_fun same σ

end SymPlGH.CopyPartition
