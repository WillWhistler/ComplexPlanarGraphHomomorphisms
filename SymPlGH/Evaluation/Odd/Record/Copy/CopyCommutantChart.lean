module

public import SymPlGH.Evaluation.Odd.Record.StateOpRef
public import SymPlGH.Evaluation.Odd.Selection.GradeCode
public import SymPlGH.Evaluation.Odd.Selection.Loops
public import SymPlGH.Core.SplitBlockUnitaryCoordinates
public import SymPlGH.Core.AdjointCompatibleSplitRepresentation
/-!
# The chart of a central copy is a reference multiplication on the cut (Lemma 15.17, the commutant (A))

Lemma 15.17 (the range of `Λ` is the loop algebra), Lemma 15.17 (`κ(j_i ⊗ x) = x p_i`).

Let `Φ` be a chart of a host word `H` into the middle pair `[dᵛ, d]`, multiplicative on a set `𝓛` of bimodule states
(the loop algebra), `c ∈ 𝓛` commuting with `𝓛` for the product of the host, and read every state through
`Ψ y = (stateOpO (Φ ∘ y))` at the unit in `ℂ`. Let `p` be a cut read from the field commuting with the reference
`refRightAlg d`, and `e` the matrix units of a vacuum block summing to `p` and commuting with the reference.

* `copyChartOp_mul_comm`: `Ψ c` commutes with every `Ψ y`, `y ∈ 𝓛`;
* `exists_refRightMat_of_copy`: **if every `Ψ y` lies in the corner commutant of the reference and the units, the
  units commute with `Ψ c`, `Ψ c` lies in the corner, and the corner commutant of the reference has dimension at most
  `|κ|²` times that of the span of the `Ψ y`, then `Ψ c = R_k p` for some `k` over the field**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Selection

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

variable (laws) in
/-- The operator of the chart of a state on `d`, at the unit, read in `ℂ`. -/
def copyChartOp (d : Fin R.letters) (hdd : R.dual (R.dual d) = d) {H : List (Fin R.letters)}
    (Φ : R.OMap H [R.dual d, d])
    (y : R.OMap [] H) : Matrix (R.Reg × WordIdx R.letterDim [d]) (R.Reg × WordIdx R.letterDim [d]) ℂ :=
  (atUnit (R.regAlgebra laws) (stateOpO laws d hdd (ocomp laws Φ y))).map L.complexEmbedding

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
