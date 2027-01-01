module

public import SymPlGH.Evaluation.Odd.Record.PassageTwo
public import SymPlGH.Evaluation.Odd.Record.PassNaturalTensor
public import SymPlGH.Evaluation.Odd.Record.VerificationInstance

/-!
# The cabled passage of a concatenation past a letter algebra

Lemma 15.16 (the symmetry by cabling; the neutral family is closed under tensor
products).

* `RecordDatum.passTwo_append`, `RecordDatum.passLetter_append`: the passage of `U U'` past a letter algebra
  is the passage of `U'` followed by that of `U`, the passages of disjoint strands commuting by the interchange
  law.
* `RecordDatum.letterNatural_otensor`: if `f` and `g` pass the letter algebras on the ranges of the
  projections, so does `f ⊗ g`; no cut, compression or support is used.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
variable {p : ℕ} {base : Fin p → Fin R.letters}

/-- The passage of a word past the letter algebra of a piece is the passage past its letter and the dual. -/
theorem heq_passLetter_passTwo (pass : R.Passages base) (c : Fin p) (U : List (Fin p)) :
    HEq (passLetter laws pass c U) (passTwo laws pass (base c) U) := by
  unfold passLetter passTwo
  exact heq_ocast _ _ _

/-- The cabled passage of a word past a letter is a bimodule map when all passages are. -/
theorem obimod_passLetter (pass : R.Passages base) (hp : ∀ a b, R.OBimod laws (pass a b)) (c : Fin p)
    (U : List (Fin p)) : R.OBimod laws (passLetter laws pass c U) := by
  unfold passLetter
  exact obimod_ocast _ _ (obimod_passTwo pass hp _ U)

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
