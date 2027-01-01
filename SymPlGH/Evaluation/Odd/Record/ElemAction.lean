module

public import SymPlGH.Evaluation.Odd.Record.NeutralActMul
public import SymPlGH.Evaluation.Odd.Record.PhysicalFaithful
public import SymPlGH.Evaluation.Odd.Record.Corner.CornerNode
public import SymPlGH.Evaluation.Odd.Record.RightLinVectors

@[expose] public section

attribute [local simp] Function.swap

/-!
# Faithfulness of the action on open-end elements

Lemma 15.24 (a state is recovered from its action through the nested cap; the elements at a cut; `DAD` is
determined by its action on the range of `D`, and the action chart is faithful).

* `act_faithful_right`: **a right-linear state fixed by the neutral projection whose action vanishes at the unit is
  zero** (unbending and the isometry of the crossing on the neutral range).
* `corner_faith_right`: **an open-end element `y` with `D y D = y` for an actual state `D` idempotent at the
  unit, whose action kills every right-linear vector fixed by `D`, is zero**; `corner_faith_classAverage` takes for
  `D` a state with the class average as its fibre operator.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Statement
open RecordDatum

namespace VerificationData
open VerShared (classAverageOp opCoords)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

/-- **Faithfulness of the action on right-linear states** (Section 15): a right-linear state fixed by the neutral
projection whose action vanishes at the unit is zero. -/
theorem act_faithful_right (snake : R.Snake) {μ : List (Fin V.pieces)} (z : R.OMap [] (R.jflat V.base μ))
    (hz : R.OLin laws z) (hp : ocomp laws (projWord laws V.proj μ) z = z)
    (h0 : atUnit (R.regAlgebra laws) (RecordDatum.act laws V.pass μ z) = 0) :
    z = 0 := by
  have hact : RecordDatum.act laws V.pass μ z = 0 := by
    have hl : R.LeftLinear (RecordDatum.act laws V.pass μ z) :=
      leftLinear_ocast _ _ (R.leftLinear_compNode laws (leftLinear_otensor laws _ _) _)
    rw [R.eq_leftExtend_atUnit laws hl, h0]
    ext p q
    simp [leftExtend]
  have hN := obimod_nest laws V.pass V.obimod_pass μ
  have hn := And.intro (R.leftLinear_compNode laws hN.1 z) (olin_ocomp hN.2.2 hz)
  have hb : ocomp laws (otensor laws (oid laws (μ.map V.base)) (capWord laws (μ.map V.base)))
      (ocast R rfl (List.append_assoc (μ.map V.base) (R.revDual (μ.map V.base)) (μ.map V.base))
        (otensor laws (ocomp laws (nest laws V.pass μ) z :
          R.OMap [] (μ.map V.base ++ R.revDual (μ.map V.base))) (oid laws (μ.map V.base)))) = 0 :=
    eq_of_heq ((act_heq V.pass μ z).symm.trans
      ((heq_of_eq hact).trans (heq_zero rfl (List.append_nil _).symm)))
  have hB := unbend_bend_right laws snake (μ.map V.base) (ocomp laws (nest laws V.pass μ) z) hn
  rw [hb, otensor_zero_left, ocomp_zero_left] at hB
  have hn0 : ocomp laws (nest laws V.pass μ) z = 0 :=
    eq_of_heq (hB.symm.trans (heq_zero rfl (by simp [nflat])))
  calc z = ocomp laws (projWord laws V.proj μ) z := hp.symm
    _ = ocomp laws (ocomp laws (oadj laws (nest laws V.pass μ))
          (ocomp laws (nest laws V.pass μ) (projWord laws V.proj μ))) z := by rw [V.nest_isom_uncut μ]
    _ = ocomp laws (oadj laws (nest laws V.pass μ)) (ocomp laws (nest laws V.pass μ) z) := by
        rw [← ocomp_assoc, ← ocomp_assoc, hp]
    _ = 0 := by rw [hn0, ocomp_zero_right]

end VerificationData

end SymPlGH.Evaluation.Odd.Record
