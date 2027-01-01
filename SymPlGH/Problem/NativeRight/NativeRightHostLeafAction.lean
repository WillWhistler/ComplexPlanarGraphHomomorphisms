module

public import SymPlGH.Problem.NativeRight.NativeRightEntranceHostLeaf
public import SymPlGH.Problem.NativeRight.NativeRightFineSplitPayment
public import SymPlGH.Problem.Marked.MarkedCutAction

/-!
# The signed right host leaf on its original fine chart

The two exposed host rails have the original rank-one column.
The nonzero field unit is the actual host wire payment times the
colour count. Incorrectly typed physical assignments are zero.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers

open SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.CopyPartition
open scoped Classical Matrix Kronecker

variable {q period phasePeriod : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : FramedProductData P R}
  {control : CheckerboardEncoderControl (P := D.presentation) D.residuePalette true
    (rightCarryColour q q) D.presentation.field.complexEmbedding}
  (C : D.RightEntranceCarriers control period phasePeriod)

local notation "K" => D.presentation.field.K
local notation "embed" => D.presentation.field.complexEmbedding
local notation "Colour" => Fin q ⊕ Fin q

/-- The field unit of the actual paid signed host leaf. -/
def rightEntranceHostLeafUnit : Kˣ :=
  Units.mk0 ((control.wireScale : K)*(q : K)) C.rightEntranceHostLeafScale_ne_zero

/-- The normalized rank-one host column at the two literal
output rails, including zero on every wrong-shore assignment. -/
def rightEntranceHostLeafChart :
    Matrix (Fin (1+1) → Colour) (Fin q) ℂ :=
  Matrix.of fun pin i => match pin 0,pin 1 with
    | .inl a,.inl b => embed ((q : K)⁻¹ * (D.presentation.block a i * D.presentation.block b i^(period-1)))
    | _,_ => 0

/-- The embedded right entrance host leaf table times the host packet chart is the host leaf unit
    times the right entrance host leaf chart. -/
theorem rightEntranceHostLeafChart_read :
    (C.rightEntranceHostLeaf).table.map embed * control.hostPacketCut.chart =
      embed (C.rightEntranceHostLeafUnit : K) • (rightEntranceHostLeafChart (D := D) (period := period)) := by
  ext pin i
  let E := (C.rightEntranceHostLeaf).table.map embed
  let h := singleHostNumbering (rightCarryColour q q)
  have input : control.hostPacketCut.chart.col i = Pi.single (h i) 1 := by
    funext a
    change (if a = h i then (1 : ℂ) else 0) = _
    simp [Pi.single_apply]
  change (E *ᵥ control.hostPacketCut.chart.col i) pin = _
  rw [input,Matrix.mulVec_single_one]
  obtain ⟨⟨f,g⟩,rfl⟩ := (Fin.appendEquiv 1 1).surjective pin
  have names (v : Fin 1 → Colour) : v = fun _ => v 0 := by funext j; rw [Fin.eq_zero j]
  rw [names f,names g]
  rcases f 0 with a | a <;> rcases g 0 with b | b
  · change embed ((C.rightEntranceHostLeaf).table
      (Fin.append (fun _ => Sum.inl a) (fun _ => Sum.inl b)) (fun _ => Sum.inr i)) =
      embed (C.rightEntranceHostLeafUnit : K) *
        embed ((q : K)⁻¹ * (D.presentation.block a i * D.presentation.block b i^(period-1)))
    rw [C.rightEntranceHostLeaf_normalized,map_mul]
    rfl
  · change embed ((C.rightEntranceHostLeaf).table
      (Fin.append (fun _ => Sum.inl a) (fun _ => Sum.inr b)) (fun _ => Sum.inr i)) =
      embed (C.rightEntranceHostLeafUnit : K) * 0
    rw [C.rightEntranceHostLeaf.table_eq_zero_of_wrong_output, map_zero, mul_zero]
    intro typed
    exact Bool.false_ne_true (typed (Fin.natAdd 1 0)).symm
  · change embed ((C.rightEntranceHostLeaf).table
      (Fin.append (fun _ => Sum.inr a) (fun _ => Sum.inl b)) (fun _ => Sum.inr i)) =
      embed (C.rightEntranceHostLeafUnit : K) * 0
    rw [C.rightEntranceHostLeaf.table_eq_zero_of_wrong_output, map_zero, mul_zero]
    intro typed
    exact Bool.false_ne_true (typed (Fin.castAdd 1 0)).symm
  · change embed ((C.rightEntranceHostLeaf).table
      (Fin.append (fun _ => Sum.inr a) (fun _ => Sum.inr b)) (fun _ => Sum.inr i)) =
      embed (C.rightEntranceHostLeafUnit : K) * 0
    rw [C.rightEntranceHostLeaf.table_eq_zero_of_wrong_output, map_zero, mul_zero]
    intro typed
    exact Bool.false_ne_true (typed (Fin.castAdd 1 0)).symm

end SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers
