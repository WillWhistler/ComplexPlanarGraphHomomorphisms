module

public import SymPlGH.Core.Finite.FiniteCopyCablePermutation
public import SymPlGH.Core.AdjacentSlideRight
public import Mathlib.GroupTheory.Perm.ViaEmbedding

/-!
# Recursive ungrouping of the two cable blocks

Move the last port of the first block right past the old second
block, then ungroup the prefix. The resulting permutation is the
direct grouping-index permutation.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Equiv

/-- Place the old double cable in the prefix of the new double cable. -/
def copiedCablePrefix (q : ℕ) : Fin (q + q) ↪ Fin ((q + 1) + (q + 1)) :=
  Fin.castLEEmb (by omega)

/-- The output shuffle of a cable copy sends `j < q` to `2 j` and `j ≥ q` to `2 (j - q) + 1`. -/
theorem cableCopyOutputShuffle_val (q : ℕ) (j : Fin (q + q)) :
    (Core.cableCopyOutputShuffle q j).val =
      if j.val < q then 2 * j.val else 2 * (j.val - q) + 1 := by
  change (Core.groupedToInterleavedIndex q j).val = _
  unfold Core.groupedToInterleavedIndex
  split_ifs <;> rfl

/-- The forward permutation of the two grouped blocks is obtained
by the consecutive slide and the old-prefix permutation. -/
theorem cableCopyOutputShuffle_succ (q : ℕ) :
    Core.cableCopyOutputShuffle (q + 1) =
      Perm.viaEmbeddingHom (copiedCablePrefix q) (Core.cableCopyOutputShuffle q) *
        adjacentSlideRight q q (by omega : q + q < (q + 1) + (q + 1)) := by
  let s := adjacentSlideRight q q (by omega : q + q < (q + 1) + (q + 1))
  let f := copiedCablePrefix q
  apply Equiv.ext
  intro j
  rw [Perm.mul_apply, Perm.viaEmbeddingHom_apply]
  change Core.cableCopyOutputShuffle (q + 1) j = (Core.cableCopyOutputShuffle q).viaEmbedding f (s j)
  have move := adjacentSlideRight_val (start := q) (length := q) (by omega : q + q < (q + 1) + (q + 1)) j
  change (s j).val = _ at move
  by_cases inPrefix : (s j).val < q + q
  · let k : Fin (q + q) := ⟨(s j).val, inPrefix⟩
    have located : f k = s j := Fin.ext rfl
    rw [← located, Perm.viaEmbedding_apply]
    apply Fin.ext
    change (Core.cableCopyOutputShuffle (q + 1) j).val = (Core.cableCopyOutputShuffle q k).val
    rw [cableCopyOutputShuffle_val, cableCopyOutputShuffle_val]
    have val : k.val = (s j).val := rfl
    rw [val, move]
    split_ifs at * <;> omega
  · have outside : s j ∉ Set.range f := by
      rintro ⟨k, loc⟩
      have val : k.val = (s j).val := congrArg Fin.val loc
      exact inPrefix (by rw [← val]; exact k.isLt)
    rw [Perm.viaEmbedding_apply_of_notMem _ _ _ outside]
    apply Fin.ext
    rw [cableCopyOutputShuffle_val, move]
    split_ifs at * <;> omega

end SymPlGH.CopyPartition
