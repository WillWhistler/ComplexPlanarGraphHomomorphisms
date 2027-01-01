module

public import SymPlGH.Evaluation.Odd.Record.PhysicalActionUnit
public import SymPlGH.Evaluation.Odd.Record.ProjWord

/-!
# The unit state of a word of letter algebras

Lemma 15.24 (the unit of the product of neutral algebras `H_T = T T^v`),
Lemma 15.17 (the cut by `e` passes the ranges of the letter algebras).

* `VerificationData.unitState_val`: the unit state of a word, as an actual neutral map, is the tensor
  product of the compressed letter units cut by `e` (`RecordDatum.unitState`, cut by `e`): the cut by `e`
  passes the empty source of a letter unit, and `e` is idempotent.
* `VerificationData.act_unitState`: the unit state acts as the action of the uncut unit state, cut by `e`
  (the readers of the pieces are applied separately, `pieceProj`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

/-- A letter unit tensored with a state cut by `e` is the compressed letter unit tensored with the
state, cut by `e`. -/
theorem unit_otensor_ocut (a : Fin V.pieces) {u : List (Fin R.letters)} (B : R.OMap [] u) :
    otensor laws (NMor.unit V a).1 (ocut R V.comp B) =
      ocut R V.comp (otensor laws (compress laws V.proj (U := []) (V := [a]) (letterUnit laws a)) B) := by
  have h := otensor_ocut_right laws V.comp_central
    (V.comp_passes_nil : Passes _ (wordPassage (R.refPassage laws) (R.jflat V.base []))) (NMor.unit V a).1 B
    (V.obimod_actual (NMor.unit V a).2).2.1
  refine h.trans ?_
  show ocut R V.comp (otensor laws (ocut R V.comp _) B) = _
  exact (congrArg (ocut R V.comp) (otensor_ocut_left laws V.comp_central _ B)).trans (V.ocut_comp_comp _)

/-- **The unit state of a word is the tensor product of the compressed letter units, cut by `e`.** -/
theorem unitState_val : ∀ U : List (Fin V.pieces),
    (V.unitState U).1 = ocut R V.comp (RecordDatum.unitState laws V.proj U)
  | [] => rfl
  | a :: U => by
    apply eq_of_heq
    refine (V.unitState_cons_heq a U).trans ?_
    rw [unitState_val U]
    refine (heq_of_eq (V.unit_otensor_ocut a _)).trans ?_
    refine heq_ocut _ (by simp [jflat]) (by simp [jflat]) ?_
    exact (heq_ocast _ _ _).symm

/-- **The action of a state cut by a central `z` is the cut action.** -/
theorem act_ocut {z : R.Reg → L.K} (hz : R.IsCentral z) (U : List (Fin V.pieces))
    (y : R.OMap [] (R.jflat V.base U)) :
    RecordDatum.act laws V.pass U (ocut R z y) = ocut R z (RecordDatum.act laws V.pass U y) := by
  have hN := obimod_nest laws V.pass V.obimod_pass U
  have hC := obimod_otensor (obimod_oid laws (U.map V.base)) (obimod_capWord laws (U.map V.base))
  unfold RecordDatum.act
  rw [ocomp_ocut_right laws hz _ _ hN.1 hN.2.1, otensor_ocut_left laws hz, ← ocut_ocast,
    ocomp_ocut_right laws hz _ _ hC.1 hC.2.1, ← ocut_ocast]

/-- **The unit state acts as the uncut unit state, cut by `e`** (Section 15). -/
theorem act_unitState (U : List (Fin V.pieces)) :
    RecordDatum.act laws V.pass U (V.unitState U).1 =
      ocut R V.comp (RecordDatum.act laws V.pass U (RecordDatum.unitState laws V.proj U)) := by
  rw [V.unitState_val U, V.act_ocut V.comp_central]

end VerificationData

end SymPlGH.Evaluation.Odd.Record
