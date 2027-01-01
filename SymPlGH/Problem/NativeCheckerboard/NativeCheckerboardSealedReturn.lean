module

public import SymPlGH.Problem.Marked.MarkedCheckerboardLeafReturn
public import SymPlGH.Problem.Marked.MarkedCheckerboardWrapper
public import SymPlGH.Problem.Marked.MarkedLeafStateInsertion
public import SymPlGH.Problem.NativeCheckerboard.NativeCheckerboardBankEncounter
public import SymPlGH.Problem.Numbered.NumberedCarrierPassage

/-!
# The native leaf diagonal return

The neutral wire supplies both COPY maps. The old state
is placed between them and crossed by the original
passage. All six local scales stay in the palette field.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedCheckerboardWrapper

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.TwoSorted.UniformNeutralMarkedOperator
open scoped Classical Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}
  {I : Type} [Fintype I] [DecidableEq I] {colour : I ↪ (Fin l ⊕ Fin r)}
  {embed : P.field.K →+* ℂ} {H : Matrix I I ℂ}
  (W : MarkedCheckerboardWrapper R side colour embed H H)

local notation "site" => (fun _ : Fin 1 => side)
local notation "hostPair" => Fin.append site site
local notation "host_currents" => Fin.append (0 : Fin 1 → R.PortCurrent) (0 : Fin 1 → R.PortCurrent)
local notation "pin" => singleHostNumbering colour
local notation "hostChart" => physicalPinChart pin
local notation "chart" => (physicalPinChart W.pins * W.chart)
local notation "Δ" => (coordinateCopy : Matrix (I × I) I ℂ)

/-- COPY on the original neutral control with its two cuts in
the order of the individual control words. -/
def checkerboardControlCopy (control : CheckerboardEncoderControl R side colour embed) :
    MarkedRectangularOperator R site hostPair 0 host_currents :=
  (wireCopyCoproduct control.wire control.mirror).castWordsAndCurrents
    rfl (by funext i; fin_cases i <;> rfl) rfl (by funext i; fin_cases i <;> rfl)

/-- Its scale is the conjugate of the product of the two wire scales. -/
theorem table_map_checkerboardControlCopy (control : CheckerboardEncoderControl R side colour embed) :
    (checkerboardControlCopy control).table.map embed =
      embed (control.conjugate ((control.wireScale : P.field.K)^2)) •
        (orderedProductChart hostChart hostChart * Δ * hostChartᴴ) := by
  have numbered := singleHostNumbering_complete colour control.complete
  have pins_eq : returnAppendPins pin pin = physicalChannelNumbering colour := by
    ext x j
    fin_cases j <;> rfl
  have entry :
      ((checkerboardControlCopy control).table.submatrix (returnAppendPins pin pin) pin).map embed =
        embed (control.conjugate ((control.wireScale : P.field.K)^2)) • Δ := by
    rw [checkerboardControlCopy, table_castWordsAndCurrents, pins_eq]
    exact table_map_wireCopyCoproduct control.wire control.mirror colour embed control.wireScale
      control.readWire control.conjugate control.compatible control.edge control.left control.right
  have full := (checkerboardControlCopy control).table_map_numberedCode pin (returnAppendPins pin pin) numbered
    (returnAppendPins_complete pin pin numbered numbered) embed
    (1 : Matrix I I ℂ) (1 : Matrix (I×I) (I×I) ℂ) Δ
    (control.conjugate ((control.wireScale : P.field.K)^2))
    (by simpa only [Matrix.one_mul, Matrix.mul_one, Matrix.conjTranspose_one] using entry)
  simpa only [Matrix.mul_one, physicalPinChart_returnAppendPins] using full

end SymPlGH.TwoSorted.MarkedCheckerboardWrapper
