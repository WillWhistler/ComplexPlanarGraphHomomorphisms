module

public import SymPlGH.Problem.NativeRight.NativeRightEntranceCarriers
public import SymPlGH.Problem.NativeSource.NativeSourceOneProjectedCup

/-!
# The original right graded COPY coupons at finite labels

At an adjacent pair of original source paths the two input
phases multiply at the bounded parent residue. The actual
marked macro uses the two named input projectors and its
literal fine chart on the parent.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Envelope SymPlGH.TwoSorted.FieldReaderCycle
open scoped Matrix

variable {q period phasePeriod : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : FramedProductData P R}
  {rightControl : CheckerboardEncoderControl (P := D.presentation) D.residuePalette true
    (rightCarryColour q q) D.presentation.field.complexEmbedding}
  (C : D.RightEntranceCarriers rightControl period phasePeriod)

local notation "pal" => D.residuePalette
local notation "read" => D.presentation.field.complexEmbedding
local notation "conj" => rightControl.conjugate
local notation "fineRows" => rightPowerConjugateRows (P := D.presentation) conj 2
local notation "Fine" => FieldReaderClass fineRows
local notation "H" => physicalPinChart (singleHostNumbering (rightCarryColour q q))
local notation "phase" => fieldReaderPhase conj fineRows q
local notation "Δ" => coordinateCopy (C := Fine)

include C in
/-- The original finite phase in the field embedding has
period dividing the fixed modulus of the entrance. -/
theorem finePhase_pow_period (x : Fin q) :
    (read (phase x))^period = 1 := by
  rw [← map_pow,D.rightFinePhase_pow_period C.fine C.positive C.torsion,map_one]

/-- The finite catalogue reads the original fine phase at its
assigned residue and retains the original fine chart length. -/
theorem cut_chart (k : Fin period) :
    (C.cut k).chart = H * phasedClassChart (fieldReaderClass fineRows) C.fine.width
      (fun x => (read (phase x)) ^ k.val) :=
  @gradedRightPacketCut_chart q P R D rightControl C.positive C.hadamard C.fine inferInstance
    k.val (C.coarse k) inferInstance

/-- The grade of the first label of an adjacent pair. -/
abbrev entranceClassFirstGrade (s : RightCarryLabel.Adjacent period phasePeriod) := s.val.1.power
/-- The grade of the last label of an adjacent pair. -/
abbrev entranceClassLastGrade (s : RightCarryLabel.Adjacent period phasePeriod) := s.val.2.power

variable (s : RightCarryLabel.Adjacent period phasePeriod)

local notation "A" => C.cut (entranceClassFirstGrade s)
local notation "B" => C.cut (entranceClassLastGrade s)
local notation "p" => (-((2*Fin.val (entranceClassFirstGrade s) : ℕ) : D.residuePalette.PortCurrent))
local notation "g" => (-((2*Fin.val (entranceClassLastGrade s) : ℕ) : D.residuePalette.PortCurrent))

/-- The parent is the original named residue cut, written at
the sum current of the two ordered adjacent original inputs. -/
def joinedCut :
    @NativePacketCut q q 1 D.presentation D.residuePalette read (fun _ => true) (fun _ => p+g)
      Fine inferInstance (inferInstance : DecidableEq Fine) :=
  @NativePacketCut.retypeCurrents q q 1 D.presentation D.residuePalette read Fine inferInstance
    (inferInstance : DecidableEq Fine) (fun _ => true)
    (fun _ => -((2*(RightCarryLabel.joined s).power.val : ℕ) : D.residuePalette.PortCurrent))
    (fun _ => p+g) (C.cut (RightCarryLabel.joined s).power)
    (funext fun _ => RightCarryLabel.joined_current C.leftDivides C.rightDivides s)

/-- The three literal original cuts support the shared graded
COPY at the bounded parent residue. -/
theorem joined_charts :
    @NativePacketCut.CommonClassProductCharts q q D.presentation D.residuePalette read (Fin q) Fine
      inferInstance inferInstance (inferInstance : DecidableEq Fine) true (rightCarryColour q q) p g
      A B (C.joinedCut s) (fieldReaderClass fineRows) C.fine.width
        (fun x => (read (phase x)) ^ s.val.1.power.val)
        (fun x => (read (phase x)) ^ s.val.2.power.val) := by
  refine ⟨C.cut_chart _,C.cut_chart _,?_,rfl,rfl,?_,C.fine.width_pos⟩
  · change (NativePacketCut.retypeCurrents (C.cut (RightCarryLabel.joined s).power) _).chart = _
    rw [NativePacketCut.retypeCurrents_chart,C.cut_chart]
    exact congrArg (fun z : Fin q → ℂ => H * phasedClassChart (fieldReaderClass fineRows) C.fine.width z)
      (funext fun x => RightCarryLabel.joined_phase (read (phase x)) (C.finePhase_pow_period x) s)
  · change (↑(NativePacketCut.retypeCurrents (C.cut (RightCarryLabel.joined s).power) _).gauge : ℂ) = _
    rw [NativePacketCut.retypeCurrents_gauge]
    rfl

/-- The literal paid old merge at the original adjacent
labels and the original parent grade. -/
def joinedMerge :=
  NativePacketCut.paidClassMerge (C.joined_charts s) (rightCarryColour_complete q q)

/-- The original pre-encoding split table on the same three
typed current cuts. -/
def joinedSplit :=
  NativePacketCut.paidClassSplit (C.joined_charts s) (rightCarryColour_complete q q)

end SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers
