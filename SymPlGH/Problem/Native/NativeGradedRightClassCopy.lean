module

public import SymPlGH.Problem.Native.NativeGradedRightSourceSegment
public import SymPlGH.Problem.Native.NativeClassCopyPayment
public import SymPlGH.Problem.Native.NativeFundamentalSourceSegment

/-!
# Graded COPY on the original right carry packets

All powers use the same fine class labels. Their phases multiply
on the original fine colour, and all three occupied lengths use
the same fine class width. The sum cut retains its literal graph
when its current is written as the sum of the two input currents.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativePacketCut

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {X : Type} [Fintype X] [DecidableEq X]
  {u : Fin n → Bool} {p q : Fin n → R.PortCurrent}

/-- Rewrite the exact current row of the same physical occupied cut. -/
def retypeCurrents (A : NativePacketCut R embed u p X) (currents : p = q) :
    NativePacketCut R embed u q X := currents ▸ A

/-- Retyping the currents keeps the chart. -/
@[simp] theorem retypeCurrents_chart (A : NativePacketCut R embed u p X) (currents : p = q) :
    (A.retypeCurrents currents).chart = A.chart := by
  cases currents
  rfl

/-- Retyping the currents keeps the gauge. -/
@[simp] theorem retypeCurrents_gauge (A : NativePacketCut R embed u p X) (currents : p = q) :
    (A.retypeCurrents currents).gauge = A.gauge := by
  cases currents
  rfl

/-- Retyping currents keeps the marked input. -/
@[simp] theorem retypeCurrents_markedInput (A : NativePacketCut R embed u p X) (currents : p = q) :
    (A.retypeCurrents currents).projector.gadget.input = A.projector.gadget.input := by
  cases currents
  rfl

end SymPlGH.TwoSorted.NativePacketCut

namespace SymPlGH.TwoSorted.FramedProductData

open SymPlGH.CopyPartition SymPlGH.Envelope SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} (D : FramedProductData P R)

local notation "pal" => D.residuePalette
local notation "read" => D.presentation.field.complexEmbedding

variable (rightControl : CheckerboardEncoderControl (P := D.presentation) D.residuePalette true
    (rightCarryColour q q) D.presentation.field.complexEmbedding)

local notation "conj" => rightControl.conjugate
local notation "fineRows" => rightPowerConjugateRows (P := D.presentation) conj 2
local notation "Fine" => FieldReaderClass fineRows
local notation "rows[" k "]" => rightPowerConjugateRows (P := D.presentation) conj (2*k)
local notation "phase" => fieldReaderPhase conj fineRows q
local notation "rightColour" => rightCarryColour q q
local notation "H" => physicalPinChart (singleHostNumbering rightColour)

/-- The same original fine chart is used for every power. -/
theorem gradedRightPacketCut_chart
    (positive : 0 < q) (hadamard : D.presentation.complexMatrix.IsHadamard)
    (fine : FieldReaderClassChart conj fineRows q) [fineFinite : Fintype Fine]
    (k : ℕ) (coarse : FieldReaderClassChart conj rows[k] q)
    [coarseFinite : Fintype (FieldReaderClass rows[k])] :
    (@gradedRightPacketCut q k P R D rightControl positive hadamard fine coarse fineFinite coarseFinite).chart =
      H * phasedClassChart (fieldReaderClass fineRows) fine.width
        (fun x => (read (phase x)) ^ k) :=
  congrArg (fun f : Fin q → ℂ => H * phasedClassChart (fieldReaderClass fineRows) fine.width f)
    (funext fun x => map_pow read (phase x) k)

end SymPlGH.TwoSorted.FramedProductData
