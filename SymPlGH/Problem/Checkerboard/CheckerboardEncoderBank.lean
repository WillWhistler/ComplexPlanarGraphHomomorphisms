module

public import SymPlGH.Problem.Marked.MarkedCheckerboardEncoder
public import SymPlGH.Problem.Finite.FiniteMarkedCutIdempotents
public import SymPlGH.Problem.Marked.MarkedEncoderComparison
public import Mathlib.Data.Finset.Order

/-!
# The finite bank of marked checkerboard encoders

The admissible family supplies its actual encoders and is closed
under their ordered COPY product. Finiteness is tested on the
shared input word. Combining two uniform supports enlarges both,
so one actual encoder has support containing all uniform ones.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedCheckerboardEncoder

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Classical

variable {l r : ℕ} {P : Presentation l r} {I : Type} [Fintype I] [DecidableEq I]
    {R : ResiduePalette P} {side : Bool} {colour : I ↪ (Fin l ⊕ Fin r)}
    {embed : P.field.K →+* ℂ} {H : Matrix I I ℂ}

local notation "Encoder" => MarkedCheckerboardEncoder R side colour embed H
local notation "pin" => singleHostNumbering colour
local notation "site" => (fun _ : Fin 1 => side)
local notation "eta" => (Matrix.of (fun (_ : I) (_ : Unit) => (1 : ℂ)))

/-- All support projections realized by the admissible family, at one fixed cut. -/
def supportFamily (admitted : Set Encoder) (mirror : MarkedMirrorPlacement R) : Set (Matrix I I ℂ) :=
  {Q | ∃ A ∈ admitted, ∃ G : Gram A mirror, G.projection = Q}

/-- Recovery on the product's marked control gives a comparison in the original field. -/
theorem Gram.factorTable (control : CheckerboardEncoderControl R side colour embed)
    {A B : Encoder} (source : Gram A control.mirror) (target : Gram B control.mirror)
    (contains : target.projection * source.projection = target.projection) :
    (A.placed.series ((A.placed.adjoint control.mirror).series B.placed)).table.submatrix B.pins pin =
      (source.scale : P.field.K) • B.placed.table.submatrix B.pins pin :=
  table_series_encoderComparison A.placed B.placed pin A.pins B.pins control.mirror embed
    (singleHostNumbering_complete colour control.complete) A.completePins
    source.projection target.projection target.idempotent contains _ source.read
    B.chart B.map _ _ B.read target.support

end SymPlGH.TwoSorted.MarkedCheckerboardEncoder
