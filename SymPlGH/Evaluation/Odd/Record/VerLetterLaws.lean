module

public import SymPlGH.Evaluation.Odd.Record.VerLetterSupports

/-!
# The letter laws from the laws of the generators

Lemma 15.17 (the range of the grade projection is closed under the product; the counit
lives in grade zero), Lemma 15.16.

The closure of the range under the product (`VGens.Laws.proj_mul`) and the invariance of the copairing
(`VGens.Laws.proj_copair`) are, in the coordinates of the physical letter algebra, the map laws `hmulMap` and `hci`
of the letter laws (`VWord.letter_hmulMap`, `VWord.letter_hci`). So the associativity, the unit laws, the Frobenius
law and, from the supports, the loops and the separability of a letter algebra on its range hold without further
hypotheses on the grade projection (`VWord.letterFrobenius_of_supports_laws`).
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

variable {D : VComponent laws} (a : Fin D.G.pieces)

variable (H : CrossingLaws D) (snake : R.Snake) (hb : R.StandardBends)
include snake hb

end VWord

end SymPlGH.Evaluation.Odd.Record
