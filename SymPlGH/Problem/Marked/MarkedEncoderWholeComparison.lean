module

public import SymPlGH.Problem.Checkerboard.CheckerboardEncoderBank
public import SymPlGH.Problem.Marked.MarkedChartSupport

/-!
# The whole marked table of an encoder bank comparison

The genuine adjoint of the bank encoder is followed by the
target encoder. Its normalization is read from the nonzero
Gram in the original field.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedCheckerboardEncoder

open SymPlGH SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical Matrix ComplexOrder

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}
  {I : Type} [Fintype I] [DecidableEq I] {colour : I ↪ (Fin l ⊕ Fin r)}
  {embed : P.field.K →+* ℂ} {H : Matrix I I ℂ}

local notation "Encoder" => MarkedCheckerboardEncoder R side colour embed H
local notation "pin" => singleHostNumbering colour

/-- Include the encoder's occupied chart into the whole output word. -/
def physicalChart (A : Encoder) : Matrix (Fin A.arity → Fin l ⊕ Fin r) A.States ℂ :=
  physicalPinChart A.pins * A.chart

/-- The physical chart of an encoder is an isometry. -/
theorem physicalChart_isometry (A : Encoder) : A.physicalChartᴴ * A.physicalChart = 1 := by
  rw [physicalChart, Matrix.conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (physicalPinChart A.pins)ᴴ, physicalPinChart_isometry,
    Matrix.one_mul, A.isometry]

/-- The embedded table of an encoder is supported on its chart. -/
theorem table_map_supported (control : CheckerboardEncoderControl R side colour embed) (A : Encoder) :
    A.placed.table.map embed = embed (A.scale : P.field.K) • (A.physicalChart * A.map * (physicalPinChart pin)ᴴ) := by
  simpa only [Matrix.mul_one, physicalChart] using
    A.placed.table_map_numberedCode pin A.pins (singleHostNumbering_complete colour control.complete)
      A.completePins embed (1 : Matrix I I ℂ) A.chart A.map A.scale
      (by simpa only [Matrix.conjTranspose_one, Matrix.mul_one] using A.read)

end SymPlGH.TwoSorted.MarkedCheckerboardEncoder
