module

public import SymPlGH.Evaluation.Frames.ResolutionTests
public import SymPlGH.Evaluation.Frames.SlotReadersResolution
public import SymPlGH.Evaluation.Frames.SlotPointReadouts

/-!
# The compressed pair tests as sums of a right and a left point merge (Lemma 13.27 rule 3)

See Lemma 13.27 (`d_i = (I_E ⊗ β_i) χ^{-1}` takes a leg on the first side
to the second reference and merges it there; the product over all slots is zero for an impossible
list and the single projection for the specified permutation otherwise) and Lemma 13.19.

For a slot resolution `R` of a full code family with `ιV = J ι` (the coordinates of the regular
range in the fused frame), write `T̂(j, i)` for the compression by `ιV ⊗ ιV` of the physical pair
test between slot `j` of the first frame and slot `i` of the second.

* `SlotResolution.slotLeft c i`: the compressed LEFT multiplication by the image of the point `c`
  at slot `i` (the merge of a point into slot `i` from the left).
* `fTest_dbl_readouts`: on the doubled cable, the test `T(j, i)` is the conjugate by `ρ_a ⊗ ρ_b`
  (`a(last) = j`, `b 0 = i`) of the literal equality test of the two adjacent wires, the last wire
  of the first frame and the first wire of the second frame, that is
  `∑_c ρ_a S_last(c) ρ_a⁻¹ ⊗ ρ_b S_0(c) ρ_b⁻¹`.
* `SlotResolution.compressed_pairTest` (`R′`): `T̂(j, i) = ∑_c slotRight(c, j) ⊗ slotLeft(c, i)`,
  by the right and left readouts of the slot points (`RegularMoves.rightMul_slotPoint`,
  `RegularMoves.leftMul_slotPoint`).
* `SlotResolution.pi_gram_readers`: `π_gᴴ π_g = ∏_i ∑_c slotRight(c, g i) ⊗ slotLeft(c, i)`
  (ordered product over the slots), from `SlotResolution.pi_gram_tests` and the commutation of
  the tests with the regular sector projection `E ⊗ E`.

In the plane: a code line carrying the point `c` meets the first frame on its right side
(merged into slot `j` by a right merge) and the second frame on its left side (merged into slot `i`
by a left merge). The two frames are adjacent, so the line runs in the region between them and
crosses no other line; the slots are reached by crossings of code lines inside each frame.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames.CodeFamily

open Matrix SymPlGH.CopyPartition Equiv Finset
open scoped Matrix Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k)

/-- **The merge of a point into a slot from the left**, read on the regular range: the left
multiplication by the compressed image of the point at the slot. -/
def SlotResolution.slotLeft (c : F.Pt) (i : Fin (n + 2)) : Matrix (Fin k) (Fin k) ℂ :=
  F.compMulOf sort R.ι * insertLeftUnit (F.compSlotImage sort R c i)

/-- Compression by `ιV` sees only the regular range. -/
theorem SlotResolution.sector_adj_regular :
    (F.sectorMat sort * R.ι)ᴴ * F.fQ n = (F.sectorMat sort * R.ι)ᴴ := by
  rw [conjTranspose_mul]
  exact R.adj_sectorAdj_regular

end SymPlGH.Evaluation.Frames.CodeFamily
