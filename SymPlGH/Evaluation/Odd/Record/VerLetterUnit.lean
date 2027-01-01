module

public import SymPlGH.Evaluation.Odd.Record.VerSymm
public import SymPlGH.Evaluation.Odd.Record.VerFrobenius
public import SymPlGH.Evaluation.Odd.Record.LetterLawsWords
public import SymPlGH.Evaluation.Odd.Record.VerificationInvariants
public import SymPlGH.Evaluation.Odd.Record.ProjWord

/-!
# The unit laws of a letter algebra on its range

See Section 15.

The product and unit of the letter algebra on the range `X [a]` are `letterMul H a = cT ≫ lift (mul a)` and
`letterUnit H a = lift (unit a)`. The diagram equations `phys_letter_unitL`, `phys_letter_unitR` give the equations
`(unit a ⊗ 𝟙) ≫ mul a = 𝟙` and `(𝟙 ⊗ unit a) ≫ mul a = 𝟙` in the verification category (`ofDiag_unitL`,
`ofDiag_unitR`), and the lift carries them to the ranges as for every letter algebra of a realization of the lists
of letters (`Pair.ListRealization.rangeUnit_left`, `Pair.ListRealization.rangeUnit_right`: the tensor product of
lifts is the lift of the tensor product between the identifications `cT`, and `cT [] [a]`, `cT [a] []` are the
unitors). So the unit laws of `LetterFrobenius` hold (`letterFrobenius_unitL`, `letterFrobenius_unitR`), and
associativity likewise (`letterFrobenius_assoc`, from `Pair.ListRealization.rangeMul_assoc`).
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

variable {D : VComponent laws} (H : CrossingLaws D) (a : Fin D.G.pieces)
  (snake : R.Snake) (hb : R.StandardBends)
  (hmulMap : ocomp laws (D.G.proj a) (ocomp laws (physMul laws (D.G.base a))
      (otensor laws (D.G.proj a) (D.G.proj a))) =
    ocomp laws (physMul laws (D.G.base a)) (otensor laws (D.G.proj a) (D.G.proj a)))
  (hci : ocomp laws (otensor laws (D.G.proj a) (oid laws [D.G.base a, R.dual (D.G.base a)]))
      (physCopair laws (D.G.base a)) =
    ocomp laws (otensor laws (oid laws [D.G.base a, R.dual (D.G.base a)]) (D.G.proj a)) (physCopair laws (D.G.base a)))
include snake hb hmulMap hci

end VWord

end SymPlGH.Evaluation.Odd.Record
