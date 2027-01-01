module

public import SymPlGH.Evaluation.Odd.Record.Support.SupportRanges
public import SymPlGH.Evaluation.Odd.Record.Support.SupportPsiCrossLetters
public import SymPlGH.Evaluation.Odd.Record.VerSymm

/-!
# The middle crossing relation on the ranges

See Section 15.

At a verification component over the wire datum, with the symmetry diagram of the right support piece past the left
one reading as the cable of the passages (`hsymm`) and the support diagrams reading as `s_j ψ_j` and `s_i ψ_i Q_i`, the
left map cut by the left support (both sides carry `s_j s_i`), the lifts of `ψ_j`, `ψ_i` satisfy the hypothesis `hcomm` of
`letterSupports_of_maps`: `(ψ_j ⊗ ψ_i) μ_b = β_{T_j, T_i} (ψ_i ⊗ ψ_j) μ_b` (`psi_ranges_comm`), the symmetry of the
ranges being the lift of the symmetry diagram (`lift_sym`).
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

namespace VWord

variable {D : VComponent (adjoinWire_laws laws hW)}

variable (H : CrossingLaws D)

end VWord

end SymPlGH.Evaluation.Odd.Record
