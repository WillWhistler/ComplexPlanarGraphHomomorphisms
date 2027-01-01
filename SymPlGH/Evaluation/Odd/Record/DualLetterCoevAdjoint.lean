module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellTurnBlockMirrorSame
public import SymPlGH.Evaluation.Odd.Record.PassageRange

/-!
# The adjoint of the cup of the dual of a letter (Lemma 15.16)

Lemma 15.16.

For pivotal bends, the adjoint of the coevaluation of the pairing of the dual of a letter with the letter is the
evaluation of the pairing of the letter with its dual (`RecordDatum.OPairing.dualLetter_coevaluation_adjoint`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes PhysicalFrame
open RecordDatum RecordDatum.WholeLifts
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum.OPairing

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **The adjoint of the cup of the dual of a letter is the cap of the letter**, for pivotal bends. -/
theorem dualLetter_coevaluation_adjoint (hp : R.PivotalBends') (snake : R.Snake) (d : Fin R.letters)
    (hdd : R.dual (R.dual d) = d) :
    (wordDagger laws).adjoint (dualLetter laws snake d hdd).P.coevaluation' =
      (ofLetter laws snake d).P.evaluation' := by
  have e : oadj laws (dualLetter laws snake d hdd).cup = (ofLetter laws snake d).cap :=
    eq_of_heq ((heq_oadj rfl (by rw [hdd]) (heq_ocast rfl _ _)).trans
      (oadj_ocup_heq_ocap (laws := laws) hp (R.dual d) d hdd.symm))
  rw [(dualLetter laws snake d hdd).hcup, ← wordRd_oadj laws (dualLetter laws snake d hdd).obimod_cup, e]
  rfl

end RecordDatum.OPairing

end SymPlGH.Evaluation.Odd.Record
