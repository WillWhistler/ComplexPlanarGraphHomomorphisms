module

public import SymPlGH.Evaluation.Odd.Record.OTensorOidChart
public import SymPlGH.Evaluation.Odd.Record.RightTurnedPassed
public import SymPlGH.Evaluation.Odd.Record.PassageWord
public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedCopyOpExt

/-!
# The total right fix of the cut units from the total left fix (Lemma 15.17)

Lemma 15.17.

Both totals insert the right multiplication of the cut in the same gap, so the left total extended beside the second
letter equals the right total carried through the first (`RecordDatum.gap_total_eq`); a family whose sum equals a
family fixing a reader at one member and killed elsewhere sums to a fix (`gap_total_fix`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Matrix
open scoped Kronecker
open PlanarCounting.Statement (ExactFieldPresentation)
namespace SymPlGH.Evaluation.Odd.Record

namespace RecordDatum
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- The left extension of the unit value of `a ⊗ x` is the right cut of the unit value of `x ⊗ u` through the passage
of `a`, when the latter is a bimodule map. -/
theorem gap_total_eq (a : Fin R.letters) (u : List (Fin R.letters))
    (x : R.OMap [] []) (s : L.K)
    (hr : R.OBimod laws (s • otensor laws x (oid laws u))) :
    leftExtOp (WordIdx R.letterDim u)
        (R.unitValC laws (s • otensor laws (oid laws [a]) x)) =
      rightCutOp (R.wordPassC laws [a])
        (R.unitValC laws (s • otensor laws x (oid laws u))) := by
  have ea : otensor laws (otensor laws (oid laws [a]) x) (oid laws u) =
      otensor laws (oid laws [a]) (otensor laws x (oid laws u)) :=
    eq_of_heq (heq_otensor_assoc (laws := laws) (oid laws [a]) x (oid laws u))
  rw [rightCutOp_unitValC [a] hr, otensor_smul_right, ← ea,
    ← otensor_smul_left (laws := laws) s (otensor laws (oid laws [a]) x) (oid laws u),
    unitValC_otensor_oid]
  ext ⟨p,y,z⟩ ⟨q,y',z'⟩
  simp [leftExtOp, openedSplitIdx, Matrix.kroneckerMap_apply, Matrix.one_apply]

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
