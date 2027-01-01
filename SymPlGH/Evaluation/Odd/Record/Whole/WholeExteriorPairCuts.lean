module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeExteriorPairs
public import SymPlGH.Evaluation.Odd.Record.Lift.LiftPieceCut
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreCopyControl
public import SymPlGH.Evaluation.Odd.Record.Whole.Notation

/-!
# The laws on the pair words from their components at a partition of the unit

Lemma 15.17.

For central elements `z_c` of the reference summing to the unit, the actions `κ_c` of their central units on an opened
word sum to the identity (`RecordVacua.sum_unitLeft_wordCentral`), so two maps out of an opened word agree as soon as
they agree after every `κ_c` (`RecordVacua.eq_of_unitLeft_cuts`). The laws of the actions on the pair words
(`ExteriorActions.PairLaws`) thus follow from their components at the `z_c` (`ExteriorActions.PairLaws.of_cuts`): the
equations of the two actions hold after the action of each `z_c` on their sources.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace RecordVacua

variable {ι : Type} [Fintype ι] {z : ι → R.Reg → L.K} (hz : ∀ c, R.IsCentral (z c)) (hsum : ∑ c, z c = R.unit)
include hz hsum

namespace ExteriorActions

variable {X : RecordVacua laws} {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base}
  {ty : Fin p → X.WT} {x y : Fin p → Fin R.letters} {φ : ∀ a, R.OMap [base a] [x a, y a]}
  {μL : ∀ a, R.OMap (X.host (ty a).1 ++ [x a, y a]) [x a, y a]}
  {μR : ∀ a, R.OMap ([x a, y a] ++ X.host (ty a).1) [x a, y a]}

open scoped Notation.Ho Notation.Po Notation.bo_Φ_etc Notation.Θ_ML_etc Notation.Pc Notation.Wc

set_option hygiene false in
local notation "κc" c:max => Chains.unitLeft (wordCentral laws (hz c)) _

end ExteriorActions

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
