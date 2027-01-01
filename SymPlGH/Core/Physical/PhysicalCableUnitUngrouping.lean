module

public import SymPlGH.Core.CableUnitEmbeddingRecursion
public import SymPlGH.Core.Physical.PhysicalExchangeLocality

/-!
# Ungrouping cables padded by units

The physical ungrouping equals the index ungrouping on a cable
with just one live block. A second live port at the far end is
also allowed, since the recursive slide never crosses it.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix Equiv

variable {C : Type*} [Fintype C] [DecidableEq C]

variable (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ) (square : R * R = 1)
  (braid : SatisfiesAdjacentBraid R) (flip : SatisfiesCopyUnitFlip R)

local notation "ρ" => physicalExchangeRepresentation R square braid
local notation "σ" => Core.cableCopyOutputShuffle

private theorem one_cable_ungrouping : σ 1 = 1 := by
  apply Equiv.ext
  intro i
  fin_cases i <;> rfl

include flip in
private theorem physicalCableUngrouping_pad_step {q a b : ℕ}
    (f : Fin (a + b) ↪ Fin ((q + 2) + (q + 2)))
    (g : Fin a ↪ Fin ((q + 1) + (q + 1))) (h : Fin b ↪ Fin 2)
    (contacts : ∀ t, t < q + 1 →
      (CopyPadOccupies f (q + 1) ∧ ¬ CopyPadOccupies f (q + 1 + t + 1)) ∨
      (¬ CopyPadOccupies f (q + 1) ∧ CopyPadOccupies f (q + 1 + t + 1)))
    (layout : f.trans (adjacentSlideRight (q + 1) (q + 1)
        (by omega : (q + 1) + (q + 1) < (q + 2) + (q + 2))).toEmbedding =
      (appendPadEmbedding g h).trans (finCongr (by omega :
        ((q + 1) + (q + 1)) + 2 = (q + 2) + (q + 2))).toEmbedding)
    (prefixPad : ρ (σ (q + 1)) * copyUnitPad g =
      copyUnitPad (g.trans (σ (q + 1)).toEmbedding)) :
    ρ (σ (q + 2)) * copyUnitPad f =
      copyUnitPad (f.trans (σ (q + 2)).toEmbedding) := by
  let e := copiedCablePrefix (q + 1)
  let s := adjacentSlideRight (q + 1) (q + 1) (by omega : (q + 1) + (q + 1) < (q + 2) + (q + 2))
  let w : ((q + 1) + (q + 1)) + 2 = (q + 2) + (q + 2) := by omega
  let t := Perm.viaEmbeddingHom e (σ (q + 1))
  let g' := g.trans (σ (q + 1)).toEmbedding
  have perm : σ (q + 2) = t * s := cableCopyOutputShuffle_succ (q + 1)
  have embed : (Fin.castAddEmb 2).trans (finCongr w).toEmbedding = e := by
    apply Function.Embedding.ext
    intro i
    exact Fin.ext rfl
  have placed : ρ t = localizeMatrix e (ρ (σ (q + 1))) :=
    physicalExchangeRepresentation_viaEmbedding R square braid e (by intro i; rfl) _
  have slide : ρ s * copyUnitPad (C := C) f =
      copyUnitPad ((appendPadEmbedding g h).trans (finCongr w).toEmbedding) :=
    (physicalAdjacentSlideRight_copyUnitPad R square braid flip _ f contacts).trans (congrArg copyUnitPad layout)
  have reach : f.trans (σ (q + 2)).toEmbedding =
      (appendPadEmbedding g' h).trans (finCongr w).toEmbedding := by
    rw [perm]
    change (f.trans s.toEmbedding).trans t.toEmbedding = _
    rw [layout]
    exact appendPadEmbedding_prefixPermutation w g h (σ (q + 1))
  have act := localizeMatrix_copyUnitPad_append w (ρ (σ (q + 1))) h prefixPad
  rw [embed] at act
  calc
    ρ (σ (q + 2)) * copyUnitPad f = ρ t * (ρ s * copyUnitPad f) := by
      rw [perm, map_mul]
      exact Matrix.mul_assoc (ρ t) (ρ s) (copyUnitPad f)
    _ = localizeMatrix e (ρ (σ (q + 1))) *
        copyUnitPad ((appendPadEmbedding g h).trans (finCongr w).toEmbedding) :=
      congrArg₂ (fun (A : Matrix (Fin ((q + 2) + (q + 2)) → C) (Fin ((q + 2) + (q + 2)) → C) ℂ)
        (B : Matrix (Fin ((q + 2) + (q + 2)) → C) (Fin (a + b) → C) ℂ) => A * B) placed slide
    _ = copyUnitPad ((appendPadEmbedding g' h).trans (finCongr w).toEmbedding) := act
    _ = _ := congrArg copyUnitPad reach.symm

include flip in
/-- Physical ungrouping transports the live ports of either block
when all ports of the other block hold units. -/
theorem physicalCableUngrouping_singleBlockPad (n : ℕ) (right : Bool) :
    ρ (σ (n + 1)) * copyUnitPad (C := C) (groupedCableBlockEmbedding (n + 1) right) =
      copyUnitPad ((groupedCableBlockEmbedding (n + 1) right).trans (σ (n + 1)).toEmbedding) := by
  induction n with
  | zero =>
    rw [one_cable_ungrouping, map_one, Matrix.one_mul]
    rfl
  | succ n ih =>
    exact physicalCableUngrouping_pad_step R square braid flip _ _ _
      (groupedCableBlockEmbedding_slide_contacts (n + 1) right)
      (groupedCableBlockEmbedding_slide (n + 1) right (by omega)) ih

include flip in
/-- Physical ungrouping also transports the first block and the
last port of the second block when all intermediate ports hold units. -/
theorem physicalCableUngrouping_firstAndLastPad (n : ℕ) :
    ρ (σ (n + 1)) * copyUnitPad (C := C) (groupedCableFirstAndLastEmbedding n) =
      copyUnitPad ((groupedCableFirstAndLastEmbedding n).trans (σ (n + 1)).toEmbedding) := by
  cases n with
  | zero =>
    rw [one_cable_ungrouping, map_one, Matrix.one_mul]
    rfl
  | succ n =>
    exact physicalCableUngrouping_pad_step R square braid flip (q := n) (a := n + 1) (b := 2)
      (groupedCableFirstAndLastEmbedding (n + 1)) (groupedCableBlockEmbedding (n + 1) false)
      (Function.Embedding.refl (Fin 2)) (groupedCableFirstAndLastEmbedding_slide_contacts (n + 1))
      (groupedCableFirstAndLastEmbedding_slide (n + 1) (by omega))
      (physicalCableUngrouping_singleBlockPad R square braid flip n false)

end SymPlGH.CopyPartition
