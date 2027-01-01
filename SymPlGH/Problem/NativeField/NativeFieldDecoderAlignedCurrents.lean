module

public import SymPlGH.Problem.NativeField.NativeFieldDecoderPacketSquare
public import SymPlGH.Problem.NativeRight.NativeRightPacketCurrent
public import SymPlGH.Problem.Native.NativeLeftChargedCycle
public import SymPlGH.Problem.EvenChargeFieldClasses

/-!
# The decoder of two opposite original right currents

The marked carry and field cut need only agree in their tested
right residues. Their paid decoder uses the original two projection
tables and its opposite square at the selected source unit.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FieldReaderCycle

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator Matrix
open scoped Matrix Kronecker

variable {q period : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {embed : P.field.K →+* ℂ} {U X Y : Type}
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {p t : Fin 1 → R.PortCurrent}

local notation "LC" => (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
local notation "RC" => (Function.Embedding.mk Sum.inr Sum.inr_injective : Fin q ↪ Fin q ⊕ Fin q)
local notation "H" => physicalPinChart (controlEmbedding q q)
local notation "I₀" => (1 : Matrix (Fin q) (Fin q) ℂ)
local notation "Source" => PlacedCheckerboardSource R false true LC RC embed

/-- The prescribed mixed source pair has the positive right
current complementary to the original negative carry. -/
theorem fieldReaderCurrent_cancels_rightCarry (a b : Fin period) (charge : ℕ)
    (rightDivides : R.rightOrder ∣ period) (difference : a.val + charge ≡ b.val [MOD period]) :
    ∀ i : Fin 1, ((-(inputCurrent R a b)) i).2 =
      ((-(fun _ : Fin 1 => -((charge : ℕ) : R.PortCurrent))) i).2 := by
  intro i
  change -(-(controlDegree a b : ZMod R.rightOrder)) = -(-(charge : ZMod R.rightOrder))
  exact congrArg (fun z : ZMod R.rightOrder => -(-z))
    ((ZMod.natCast_eq_natCast_iff _ _ _).mpr ((controlDegree_modEq a b difference).of_dvd rightDivides))

end SymPlGH.TwoSorted.FieldReaderCycle
