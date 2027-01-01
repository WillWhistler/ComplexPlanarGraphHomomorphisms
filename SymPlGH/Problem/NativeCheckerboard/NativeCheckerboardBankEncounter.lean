module

public import SymPlGH.Core.Checkerboard.CheckerboardEncoderSeams
public import SymPlGH.Problem.Marked.MarkedPrivateFingerCap
public import SymPlGH.Problem.Marked.MarkedCheckerboardEncounterTerminal
public import SymPlGH.Problem.Marked.MarkedCheckerboardEncounterSeam
public import SymPlGH.Problem.Marked.MarkedEncoderBankContext
public import SymPlGH.Problem.Marked.MarkedEncoderWholeComparison
public import SymPlGH.Problem.Marked.MarkedCheckerboardWrapper
public import SymPlGH.Problem.Numbered.NumberedCarrierPassage

/-!
# Place the encounter of a complete encoder bank

The original bank and wrapped encoder give the comparison
from their marked adjoint and series seam. The terminal
encounter uses that actual comparison at the turned cut.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedCheckerboardWrapper

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.TwoSorted.MarkedCheckerboardEncoder
open scoped Classical Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}
  {I : Type} [Fintype I] [DecidableEq I] {colour : I ↪ (Fin l ⊕ Fin r)}
  {embed : P.field.K →+* ℂ} {H : Matrix I I ℂ}
  (W : MarkedCheckerboardWrapper R side colour embed H H)
  (A : MarkedCheckerboardEncoder R side colour embed H)

local notation "Colour" => Fin l ⊕ Fin r
local notation "pin" => singleHostNumbering colour
local notation "chart" => (physicalPinChart W.pins * W.chart)
local notation "hostChart" => physicalPinChart pin
local notation "Iₕ" => (1 : Matrix I I ℂ)

private theorem dualChart :
    physicalPinChart W.dualPins * W.chart.map (starRingEnd ℂ) = reverseDualProbeChart chart := by
  ext p i
  have numbering (j : W.Pins) : p = W.dualPins j ↔ p ∘ Fin.rev = W.pins j := by
    constructor
    · intro h
      rw [h]
      funext k
      change W.pins j k.rev.rev = W.pins j k
      rw [Fin.rev_rev]
    · intro h
      funext k
      change p k = W.pins j k.rev
      simpa only [Function.comp_apply, Fin.rev_rev] using congrFun h k.rev
  simp only [Matrix.mul_apply, Matrix.map_apply, starRingEnd_apply, reverseDualProbeChart,
    Matrix.of_apply, star_sum, star_mul, physicalPinChart]
  apply Finset.sum_congr rfl
  intro j _
  by_cases same : p = W.dualPins j
  · rw [ite_eq_left same, ite_eq_left ((numbering j).mp same), star_one, one_mul, mul_one]
  · rw [ite_eq_right same, ite_eq_right (fun h => same ((numbering j).mpr h)), star_zero, zero_mul, mul_zero]

omit [Fintype I] in
private theorem control_readNumbered
    (control : CheckerboardEncoderControl R side colour embed) :
    (control.wire.table.submatrix pin pin).map embed = embed (control.wireScale : P.field.K) • Iₕ := by
  ext i j
  rw [Matrix.map_apply, Matrix.submatrix_apply, control.readWire, Matrix.smul_apply, Matrix.one_apply]
  by_cases same : i = j <;> simp [same]

/-- The neutral control wire reads the identity on the complete shore. -/
theorem table_map_encoderControlWire
    (control : CheckerboardEncoderControl R side colour embed) :
    control.wire.table.map embed = embed (control.wireScale : P.field.K) • (hostChart * hostChartᴴ) := by
  have read := control_readNumbered control
  have numbered := singleHostNumbering_complete colour control.complete
  simpa only [Matrix.mul_one, Matrix.conjTranspose_one] using
    control.wire.table_map_numberedCode pin pin numbered numbered embed Iₕ Iₕ Iₕ control.wireScale
      (by simpa only [Matrix.mul_one, Matrix.conjTranspose_one] using read)

private def seamScale (control : CheckerboardEncoderControl R side colour embed)
    (B : MarkedCheckerboardEncoder R side colour embed H) : P.field.Kˣ :=
  (control.wireScale * B.scale) * Units.map control.conjugate.toMonoidHom (control.wireScale ^ 2)

end SymPlGH.TwoSorted.MarkedCheckerboardWrapper
