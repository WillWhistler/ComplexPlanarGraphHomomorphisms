module

public import SymPlGH.Problem.Native.NativeLeftChargedCycle
public import SymPlGH.Core.Checkerboard.CheckerboardCompleteEncoder
public import Mathlib.Tactic.FieldSimp

/-!
# The marked source crossing at a single power

At equal power labels the signed currents of the charged
four-cycle vanish. Its genuine adjoint has the required
right-left input and left-right output, in the original
colour coordinates. Its field scale is the old colour count.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FieldReaderCycle

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Classical

variable {q period : ℕ} {P : Presentation q q} {R : ResiduePalette P}

local notation "site[" s "]" => (fun _ : Fin 1 => s)
local notation "cur" => Fin.append (0 : Fin 1 → R.PortCurrent) (0 : Fin 1 → R.PortCurrent)
local notation "leftPins" => physicalPinChart (leftColourEmbedding q q)
local notation "rightPins" => physicalPinChart (controlEmbedding q q)

/-- Turn the original zero-current four-cycle into the source
crossing without changing the positions of its four ports. -/
def placedPoweredSourceCrossing (a : Fin period)
    (leftDivides : R.leftOrder ∣ period) (rightDivides : R.rightOrder ∣ period)
    (mirror : MarkedMirrorPlacement R) :
    MarkedRectangularOperator R (Fin.append site[true] site[false]) (Fin.append site[false] site[true]) cur cur :=
  (AllBoundaryFourCycle.chargedPassage R a a leftDivides rightDivides (current := 0) (by simp)).adjoint mirror

private theorem chargedCycle_samePower_adjoint (embed : P.field.K →+* ℂ)
    (a : Fin period) (positive : 0 < q) :
    (leftChargedCycleMatrix embed a a)ᴴ = (q : ℂ) •
      checkerboardSourceCrossing (Matrix.of fun i j => embed (P.block i j ^ a.val)) := by
  have live : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr positive.ne'
  ext ⟨f,c⟩ ⟨w,z⟩
  simp only [Matrix.conjTranspose_apply,leftChargedCycleMatrix,leftChargedCycleVector,
    checkerboardSourceCrossing,checkerboardEncoderPhase_apply,Matrix.of_apply,
    Matrix.smul_apply,smul_eq_mul,Fintype.card_fin,star_mul,star_star]
  field_simp [live]

/-- The full literal table of the marked crossing is the normalized
source crossing in the complete left and right charts, paid by the
original colour count. -/
theorem table_map_placedPoweredSourceCrossing (embed : P.field.K →+* ℂ)
    (a : Fin period) (positive : 0 < q)
    (leftDivides : R.leftOrder ∣ period) (rightDivides : R.rightOrder ∣ period)
    (mirror : MarkedMirrorPlacement R)
    (edge : ∀ i j, embed (P.block i j ^ (mirror.period-1)) = star (embed (P.block i j)))
    (left : ∀ m i, embed (P.leftFields.get (mirror.leftLabel m) i) = star (embed (P.leftFields.get m i)))
    (right : ∀ m j, embed (P.rightFields.get (mirror.rightLabel m) j) = star (embed (P.rightFields.get m j)))
    (torsion : ∀ x y, P.block x y ^ period = 1)
    (unit : ∀ x y, star (embed (P.block x y)) * embed (P.block x y) = 1) :
    (placedPoweredSourceCrossing a leftDivides rightDivides mirror).table.map embed =
      embed (q : P.field.K) • (orderedProductChart leftPins rightPins *
        checkerboardSourceCrossing (Matrix.of fun i j => embed (P.block i j ^ a.val)) *
        (orderedProductChart rightPins leftPins)ᴴ) := by
  have neutral : (0 : R.PortCurrent).2 = (a.val : ZMod R.rightOrder) - (a.val : ZMod R.rightOrder) := by simp
  unfold placedPoweredSourceCrossing
  rw [table_map_adjoint _ mirror embed edge left right,
    table_map_leftChargedCycle embed a a leftDivides rightDivides neutral torsion unit,
    Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    chargedCycle_samePower_adjoint embed a positive, Matrix.smul_mul, Matrix.mul_smul, map_natCast,
    Matrix.mul_assoc]

end SymPlGH.TwoSorted.FieldReaderCycle
