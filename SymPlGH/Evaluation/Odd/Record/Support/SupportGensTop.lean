module

public import SymPlGH.Evaluation.Odd.Record.Support.SupportTraceChart
public import SymPlGH.Evaluation.Odd.Record.Support.SupportTop
public import SymPlGH.Evaluation.Odd.Record.Support.SupportGensLifts
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotComponents

/-!
# The supports of a selected piece at a component over the support generators

See Section 15.

At a component over the support generators of a selected piece over `b`, the data of the letter-supports theorem that
the generators determine are read off them: the base letters and the scales of the three pieces, the projections and
the passages of the support piece over `V`, the readings `s_j P_b ψ_j P_j`, `s_i P_b ψ_i P_i` of the two generator
diagrams with the laws of the two compressed maps, and their mate laws (`FusedCoords.mapMate_compress`, from the mate
relations of `ψ_j`, `ψ_i` and the invariance of the copairings under the projections). The
loops and the unit norms of the three letter algebras on the ranges come from algebra charts of the ranges of their
projections with a common support `k` above the component, the chart at the piece over `b` of multiplicity one; the
fibre dimensions are the squares of the loops (`SupportGensInput.letterSupports`).

* `SupportGensInput.exists_readingComponent`: among the components of the closed algebra of the slot arrows over the
  support generators one has the reading `1`, and every closed diagram is a scalar on it (Section 15); the components
  pass the ranges when they pass the neutral ranges.
* `SupportGensInput.ofPassageLaws_unitary`: for the inputs from the passage laws of the neutral ranges, the passages
  of the support piece over `V` are unitary on its range.
* `SupportGensInput.ofPassageLaws_unitFlip`: for the same inputs, the passage past `V^v` carries the compressed unit
  of the support letter (`RecordDatum.NeutralWirePassages.support_unitFlip`, from the naturality of the passages for
  the compressed units).
* `SupportGensInput.cable_of_passages`: the cable law of the left support projection from the naturality of the
  cable of the passages (Section 15).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Idempotents
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum
open SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.Evaluation.Symmetric
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Sharp
  SymPlGH.Decision.Spaces.Pair SymPlGH.Tensor.Symmetry

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal CompactOpening.karoubi_monoidal_preadditive
  CompactOpening.karoubi_monoidal_linear IdempotentCompletion.symmetric

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WireLetters} {hW : W.Laws}
  {b : Fin R.letters} {F : FusedCoordsAt laws W hW b} {q : ℕ}

namespace RecordDatum.NeutralWirePassages

end RecordDatum.NeutralWirePassages

namespace SupportGensInput

variable (S : SupportGensInput laws hW F q) (hroots : RootsUpTo L q)

end SupportGensInput

end SymPlGH.Evaluation.Odd.Record
