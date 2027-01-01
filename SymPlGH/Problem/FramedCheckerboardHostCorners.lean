module

public import SymPlGH.Problem.Cyclic.CyclicFramedOpenedHostLeaf
public import SymPlGH.Core.Checkerboard.CheckerboardHostCorners

/-!
# The native checkerboard corners in the Hadamard basis

The opened physical leaves have the row and column projections
used in the compiler. The complementary bundle gives the adjoint
entry in the original embedding and retains the original class pin.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FramedCyclicPresentation

open SymPlGH.Record SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.CopyPartition
open scoped Matrix

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
    {D : FramedProductData P R} {entry : ℕ} (C : FramedCyclicPresentation D entry)

local notation "K" => D.presentation.field.K
local notation "read" => D.presentation.field.complexEmbedding

local notation "H" =>
  (Matrix.of (fun a b => read (D.presentation.block a b)) : Matrix (Fin q) (Fin q) ℂ)

private theorem complement_read (positive : 0 < q) (a b : Fin q) :
    read (D.presentation.block a b ^ (C.tagPeriod-1)) = star (H a b) := by
  have unit : H a b * star (H a b) = 1 :=
    Unitary.mul_star_self_of_mem ((C.local_isHadamard positive).apply_mem a b)
  have live : H a b ≠ 0 := left_ne_zero_of_mul_eq_one unit
  rw [map_pow]
  change H a b ^ (C.tagPeriod - 1) = star (H a b)
  apply mul_left_cancel₀ live
  rw [unit, ← pow_succ', Nat.sub_add_cancel (Nat.one_le_of_lt C.tag_period_positive)]
  simpa only [map_pow, map_one, Matrix.of_apply] using congrArg read (C.tagPeriod_block_pow a b)

/-- Both normalized host corners are read at the same original
source colours as the physical leaf stamps. -/
theorem hostMatrix_map_corner (positive : 0 < q) (side : Bool) (x : Fin q) :
    (C.hostMatrix side x).map read =
      if side then checkerboardColumnProjection H x else checkerboardRowProjection x := by
  ext a b
  cases side
  · change read (if a = x ∧ b = x then (1 : K) else 0) = checkerboardRowProjection x a b
    rw [checkerboardRowProjection_apply]
    split_ifs <;> simp
  · change read ((q : K)⁻¹ * (D.presentation.block a x *
        D.presentation.block b x ^ (C.tagPeriod-1))) = checkerboardColumnProjection H x a b
    rw [map_mul, map_mul, map_inv₀, map_natCast, C.complement_read positive,
      checkerboardColumnProjection_apply, Fintype.card_fin]
    simp only [Matrix.of_apply]

end SymPlGH.TwoSorted.FramedCyclicPresentation
