module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeVacuaSplit
public import SymPlGH.Evaluation.Odd.Structure.StateMulCut
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotTwistCorners

/-!
# The copy cut of an opened host: the multiplication by an opened state (Lemma 15.17)

Lemma 15.17 (the lifted vacuum is cut in the opening by multiplication with its own lifted block unit
`p̂_i`; `j_i` is the inclusion of the coefficient unit at copy `i` into `B`, scaled to give the block unit `p_i`).

For an opened product `mul` on a word `w` and an opened state `c : F([]) → F(w)`, the copy cut `copyCutO mul c` is the
multiplication by `c`, `mul (c ⊗ 1)`. It is a bimodule map when `mul` and `c` are (`obimod_copyCutO`), and its reading
on the opened words is the multiplication by the reading of `c` (`wordRd_copyCutO`), so that the laws of the block cuts
of a vacuum follow from those of the state (`Structure.mulByState_supp`, `mulByState_idem`, `mulByState_adj`,
`mulByState_mul_left`, `mulByState_mul_right`, `mulByState_self_left`, `mulByState_self_right`, `lact_mulByState`,
`unit_mulByState_adjoint`). The slot twists carry the copy cut to the copy cut of the twisted product and state
(`otwist_copyCutO`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Structure (mulByState)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **The copy cut of an opened host** (Lemma 15.17): the multiplication by an opened state `c`, `mul (c ⊗ 1)`. -/
def copyCutO {w : List (Fin R.letters)} (mul : R.OMap (w ++ w) w) (c : R.OMap [] w) : R.OMap w w :=
  ocomp laws mul (otensor laws c (oid laws w))

variable {laws}

/-- **The copy cut is a bimodule map** when the product and the state are. -/
theorem obimod_copyCutO {w : List (Fin R.letters)} {mul : R.OMap (w ++ w) w} {c : R.OMap [] w}
    (hmul : R.OBimod laws mul) (hc : R.OBimod laws c) : R.OBimod laws (copyCutO laws mul c) :=
  obimod_ocomp hmul (obimod_otensor hc (obimod_oid laws w))

/-- **The reading of the copy cut is the multiplication by the reading of the state.** -/
theorem wordRd_copyCutO {w : List (Fin R.letters)} {mul : R.OMap (w ++ w) w} {c : R.OMap [] w}
    (hmul : R.OBimod laws mul) (hc : R.OBimod laws c) :
    wordRd laws (copyCutO laws mul c) =
      mulByState (H := (⟨w⟩ : WordCat laws)) (wordRd laws mul) (wordRd laws c) := by
  unfold copyCutO mulByState
  rw [wordRd_ocomp laws (obimod_otensor hc (obimod_oid laws w)) hmul, wordRd_otensor laws hc (obimod_oid laws w),
    wordRd_oid, MonoidalCategory.tensorHom_id]
  exact (leftUnitor_inv_comp_word laws w _).symm

/-- **The slot twist of the copy cut** is the copy cut of the twisted product and the twisted state. -/
theorem otwist_copyCutO (g : R.Perms) {w : List (Fin R.letters)} {mul : R.OMap (w ++ w) w} {c : R.OMap [] w}
    (hmul : R.LeftLinear mul) :
    otwist laws g (copyCutO laws mul c) = copyCutO laws (otwist laws g mul) (otwist laws g c) := by
  unfold copyCutO
  rw [otwist_ocomp laws g hmul, otwist_otensor, otwist_oid]

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
