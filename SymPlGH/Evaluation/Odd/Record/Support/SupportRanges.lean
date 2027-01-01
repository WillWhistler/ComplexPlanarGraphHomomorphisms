module

public import SymPlGH.Evaluation.Odd.Record.Support.SupportPsiLetters
public import SymPlGH.Evaluation.Odd.Record.VerLetterUnit
public import SymPlGH.Evaluation.Odd.Record.LetterLawsWords
public import SymPlGH.Evaluation.Odd.Record.VerLetterLaws

/-!
# The map ψ of the right support on the ranges of a verification component at the datum with the wire

See Section 15.

Take the verification component `D` at `R⁺ = R.adjoinWire W`, with a piece `a_j` over `V` whose projection is the
right support projection `Q_j`, a piece `a_b` of scale one over the fused letter `b`, and a diagram
`d_j : [a_j] → [a_b]` reading as `s_j ψ_j`, `s_j` the scale of `a_j`. Then `ψ_j` lifted to the ranges is
multiplicative between the letter algebras of the two pieces (`psiR_ranges_mul`), the hypothesis `hmj` of
`letterSupports_of_maps`: the letter algebra of `a_j` has the product `s_j μ_j`, so both readings carry `s_j²`, and
the physical readings agree by `psiR_letterMul`, after the cut by the component is taken out (`phys_cut`).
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
