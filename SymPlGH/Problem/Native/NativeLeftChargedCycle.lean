module

public import SymPlGH.Problem.Native.NativeChargedFourCyclePassage
public import SymPlGH.Problem.Native.NativeLeftPowerGram
public import SymPlGH.Problem.Numbered.NumberedCarrierPassage

/-!
# The charged four-cycle on its original left and right charts

The two original power labels set the signed current of the
right carrier. Keeping both complete shore numberings identifies
each block with its rank-one vector of row ratios.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FieldReaderCycle

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator Matrix
open scoped Matrix Classical

variable {l r period : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  (embed : P.field.K →+* ℂ) (a b : Fin period)

local notation "leftPins" => leftColourEmbedding l r
local notation "rightPins" => controlEmbedding l r
local notation "H" => physicalPinChart leftPins
local notation "K" => physicalPinChart rightPins

/-- The rank-one row vector at the left input and output label. -/
def leftChargedCycleVector (input output : Fin l) (y : Fin r) : ℂ :=
  star (embed (P.block input y ^ a.val)) * embed (P.block output y ^ b.val)

/-- The unnormalized four-cycle table in the original order. -/
def leftChargedCycleMatrix : Matrix (Fin r × Fin l) (Fin l × Fin r) ℂ :=
  Matrix.of fun y x => leftChargedCycleVector embed a b x.1 y.2 y.1 *
    star (leftChargedCycleVector embed a b x.1 y.2 x.2)

/-- The block `(output, input)` of the left charged cycle matrix is the rank-one matrix `v v*`,
    with `v` the left charged cycle vector at `(input, output)`. -/
theorem leftChargedCycleMatrix_block (input output : Fin l) :
    passageBlock (leftChargedCycleMatrix embed a b) output input =
      Matrix.vecMulVec (leftChargedCycleVector embed a b input output)
        (star (leftChargedCycleVector embed a b input output)) := rfl

private theorem conjugate_complement
    (torsion : ∀ x y, P.block x y ^ period = 1)
    (unit : ∀ x y, star (embed (P.block x y)) * embed (P.block x y) = 1)
    (n : Fin period) (x : Fin l) (y : Fin r) :
    embed (P.block x y ^ (period-n.val)) = star (embed (P.block x y ^ n.val)) := by
  have live : embed (P.block x y) ≠ 0 := by
    intro zero
    simpa [zero] using unit x y
  apply mul_right_cancel₀ (pow_ne_zero n.val live)
  calc
    embed (P.block x y ^ (period-n.val)) * (embed (P.block x y))^n.val = 1 := by
      rw [← map_pow, ← map_mul, ← pow_add, Nat.sub_add_cancel n.isLt.le, torsion, map_one]
    _ = star (embed (P.block x y ^ n.val)) * (embed (P.block x y))^n.val := by
      rw [map_pow, star_pow, ← mul_pow, unit, one_pow]

/-- The placed cycle has the full rank-one table at precisely the
specified charged port, with no field scale removed. -/
theorem table_map_leftChargedCycle
    (leftDivides : R.leftOrder ∣ period) (rightDivides : R.rightOrder ∣ period)
    {d : R.PortCurrent} (grade : d.2 = (b.val : ZMod R.rightOrder) - (a.val : ZMod R.rightOrder))
    (torsion : ∀ x y, P.block x y ^ period = 1)
    (unit : ∀ x y, star (embed (P.block x y)) * embed (P.block x y) = 1) :
    (AllBoundaryFourCycle.chargedPassage R a b leftDivides rightDivides grade).table.map embed =
      orderedProductChart K H * leftChargedCycleMatrix embed a b * (orderedProductChart H K)ᴴ := by
  let G := AllBoundaryFourCycle.chargedPassage R a b leftDivides rightDivides grade
  let U := leftChargedCycleMatrix embed a b
  have byNumber : (G.table.submatrix (returnAppendPins rightPins leftPins)
      (returnAppendPins leftPins rightPins)).map embed = U := by
    ext ⟨v,z⟩ ⟨x,y⟩
    change embed (G.table (Fin.append (fun _ => .inr v) (fun _ => .inl z))
      (Fin.append (fun _ => .inl x) (fun _ => .inr y))) = _
    rw [AllBoundaryFourCycle.chargedPassage_table]
    simp only [map_mul, pow_add, torsion, one_mul, conjugate_complement embed torsion unit, U,
      leftChargedCycleMatrix, Matrix.of_apply, leftChargedCycleVector, star_mul, star_star]
    ring
  simpa only [map_one, one_smul, Matrix.mul_one, transportCodePassage, Matrix.one_kronecker_one,
    Matrix.one_mul, Matrix.conjTranspose_one] using
    G.table_map_numberedCarrierPassage leftPins rightPins leftColourEmbedding_complete controlEmbedding_complete
      embed (1 : Matrix (Fin r) (Fin r) ℂ) U (1 : P.field.K)
      (by simpa only [map_one, one_smul, transportCodePassage, Matrix.one_kronecker_one,
        Matrix.one_mul, Matrix.mul_one, Matrix.conjTranspose_one] using byNumber)

end SymPlGH.TwoSorted.FieldReaderCycle
