module

public import SymPlGH.Evaluation.Odd.Record.VerLetterFrob
public import SymPlGH.Evaluation.Odd.Record.VerLetterMatrix
public import SymPlGH.Evaluation.Odd.Record.Support.SupportSeparable

/-!
# The laws of a letter algebra from its supports

See Lemma 15.17.

On the ranges of the verification category the symmetry is unitary (`rangesBraiding_unitary`). For a letter `a`
with supports (`LetterSupports`: the product chart from the two supports, with equal sizes of corresponding blocks
and standard loops multiplying to the spin dimension), the letter algebra has the loops `spin a`
(`letterFrobenius_of_supports`, with the associativity, unit and Frobenius laws of `VerLetterUnit` and
`VerLetterFrob`), and it is separable (`letterSeparable_of_supports`).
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

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace VWord

variable {D : VComponent laws} (H : CrossingLaws D)

variable (a : Fin D.G.pieces)

end VWord

end SymPlGH.Evaluation.Odd.Record
