module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeCables
public import SymPlGH.Evaluation.Odd.Record.NestCorner
public import SymPlGH.Evaluation.Odd.Record.SameTransportInput
public import SymPlGH.Evaluation.Odd.Record.PassCompress
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeLiftsFinite

@[expose] public section

attribute [local simp] Function.swap

/-!
# The action of the whole letters on a path of pieces

Lemma 15.24 (the endomorphism algebra of a word is the ordered product of the
transported letter algebras), Lemma 15.17 (the projection rule; the transported algebra is the cut
of the bundled vacuum factors at the starting support), Lemmas 15.17 and 15.24.

For a word of pieces the whole letters of all the pieces are taken at the start of the word; each passes the preceding
physical letters before its own chart acts on its reader. The chart of the path (`WholeLifts.pathChart`) is the chart of
the first piece, the inverse passage of the whole word of the rest back through the dual letter of the first piece,
then the chart of the rest. The action of a neutral state on the path is its chart bent by the nested cap
(`WholeLifts.act`), and the bend of a physical endomorphism is the adjoint chart of its unbending (`WholeLifts.bend`).

* The cabled passages of the whole words through a physical letter (`WholeLifts.passWord`) are fixed by the range
  projections on both sides, unitary between the ranges, carry the units of the whole words, and commute with the
  maps of the passed letter that every whole type passes.
* The chart of a path is a bimodule map absorbing the range projection of its neutral word; its final projection is
  the physical reader corner of the path (`WholeLifts.pathChart_coisom`), it carries the unit of the neutral word to the
  bent readers (`WholeLifts.pathChart_unit`), and the readers on its physical legs absorb it.
* At an atom from which the path is live the chart is isometric on the neutral range (`WholeLifts.pathChart_isom`); at
  an atom from which it fails the chart vanishes (`WholeLifts.pathChart_dead`).
* `act (bend B)` is the reader sandwich of `B` (`WholeLifts.act_bend`), so every bimodule endomorphism of the reader
  range is an action under each central cut (`WholeLifts.act_bend_ocut`); `bend (act x)` is the adjoint chart on the
  chart of `x` (`WholeLifts.bend_act`), which is `x` at a live atom and zero at a dead one, so the action is injective
  at a live atom (`WholeLifts.act_inj`).
* At a live atom the bend trace of an action is the pairing of the unit with the state (`WholeLifts.bendTrace_act`),
  and the bend trace of a product of two actions is the pairing of the two states (`WholeLifts.bendTrace_act_adj`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open Matrix

namespace RecordDatum

namespace WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (W : R.WholeLifts laws)

/-- The passage of the empty word past `c` is the identity of `[c]`. -/
theorem heq_passWord_nil (c : Fin R.letters) : HEq (W.passWord c []) (oid laws [c]) := heq_ocast _ _ _

variable {W}

/-! ### The passages of the whole words through a physical letter -/

section PassWord

variable (hW : W.Laws) (c : Fin R.letters)
include hW

omit hW in
/-- The word projection of `t :: U` tensored with the identity of `[c]` regroups as `proj t ⊗
(projWord U ⊗ id)`. -/
theorem otensor_projWord_cons_oid (t : W.T) (U : List W.T) :
    HEq (otensor laws (W.projWord (t :: U)) (oid laws [c]))
      (otensor laws (W.proj t) (otensor laws (W.projWord U) (oid laws [c]))) :=
  (heq_otensor (W.wword_cons t U) (W.wword_cons t U) rfl rfl (W.heq_projWord_cons t U) HEq.rfl).trans
    (heq_otensor_assoc _ _ _)

omit hW in
/-- The identity of `[c]` tensored with the word projection of `t :: U` regroups as `(id ⊗ proj t) ⊗
projWord U`. -/
theorem oid_otensor_projWord_cons (t : W.T) (U : List W.T) :
    HEq (otensor laws (oid laws [c]) (W.projWord (t :: U)))
      (otensor laws (otensor laws (oid laws [c]) (W.proj t)) (W.projWord U)) :=
  (heq_otensor rfl rfl (W.wword_cons t U) (W.wword_cons t U) HEq.rfl (W.heq_projWord_cons t U)).trans
    (heq_otensor_assoc _ _ _).symm

/-- **The passage of a whole word absorbs the range projection on its source.** -/
theorem passWord_in : ∀ U : List W.T,
    ocomp laws (W.passWord c U) (otensor laws (W.projWord U) (oid laws [c])) = W.passWord c U
  | [] => by
    apply eq_of_heq
    refine (heq_ocomp (by simp [wword]) (by simp [wword]) (by simp [wword]) (W.heq_passWord_nil c) ?_).trans
      ((heq_of_eq (ocomp_oid_right laws (oid laws [c]))).trans (W.heq_passWord_nil c).symm)
    exact (heq_of_eq (otensor_oid_oid laws [] [c])).trans (heq_oid (by simp))
  | t :: U => by
    have key := passStep_in (W.pass t c) (W.passWord c U) (W.proj t) (W.projWord U)
      (obimod_passWord hW c U) (hW.obimod_proj t) (hW.pass_proj t c) (passWord_in U)
    apply eq_of_heq
    refine (heq_ocomp (by simp [wword]) (by simp [wword]) (by simp [wword]) (W.heq_passWord_cons c t U)
      (otensor_projWord_cons_oid c t U)).trans ((heq_of_eq key).trans (W.heq_passWord_cons c t U).symm)

/-- **The passage of a whole word lands in the range of the projection.** -/
theorem passWord_out : ∀ U : List W.T,
    ocomp laws (otensor laws (oid laws [c]) (W.projWord U)) (W.passWord c U) = W.passWord c U
  | [] => by
    apply eq_of_heq
    refine (heq_ocomp (by simp [wword]) (by simp [wword]) (by simp [wword]) ?_ (W.heq_passWord_nil c)).trans
      ((heq_of_eq (ocomp_oid_right laws (oid laws [c]))).trans (W.heq_passWord_nil c).symm)
    exact (heq_of_eq (otensor_oid_oid laws [c] [])).trans (heq_oid (by simp))
  | t :: U => by
    have hpr : ocomp laws (otensor laws (oid laws [c]) (W.proj t)) (W.pass t c) = W.pass t c := by
      rw [← (hW.pass_unitary t c).2, ← ocomp_assoc, (hW.pass_unitary t c).1, hW.pass_proj t c]
    have key := passStep_out (W.pass t c) (W.passWord c U) (W.proj t) (W.projWord U)
      (hW.obimod_pass t c) (obimod_projWord hW U) hpr (passWord_out U)
    apply eq_of_heq
    refine (heq_ocomp (by simp [wword]) (by simp [wword]) (by simp [wword])
      (oid_otensor_projWord_cons c t U) (W.heq_passWord_cons c t U)).trans
      ((heq_of_eq key).trans (W.heq_passWord_cons c t U).symm)

/-- **The passage of a whole word is isometric on the range of its projection**: `r^† r = ⊗P_U ⊗ 1`. -/
theorem passWord_isom : ∀ U : List W.T,
    ocomp laws (oadj laws (W.passWord c U)) (W.passWord c U) = otensor laws (W.projWord U) (oid laws [c])
  | [] => by
    apply eq_of_heq
    refine (heq_ocomp (by simp [wword]) (by simp [wword]) (by simp [wword])
      (heq_oadj (by simp [wword]) (by simp [wword]) (W.heq_passWord_nil c)) (W.heq_passWord_nil c)).trans ?_
    rw [oadj_oid, ocomp_oid_right]
    exact (heq_oid (by simp)).trans (heq_of_eq (otensor_oid_oid laws [] [c])).symm
  | t :: U => by
    have hq := obimod_passWord hW c U
    have hP := obimod_projWord hW U
    have hpp := (hW.pass_unitary t c).1
    have hidem : ocomp laws (ocomp laws (oadj laws (W.pass t c)) (W.pass t c))
        (ocomp laws (oadj laws (W.pass t c)) (W.pass t c)) = ocomp laws (oadj laws (W.pass t c)) (W.pass t c) := by
      rw [hpp, otensor_ocomp_obimod laws _ _ _ _ (hW.obimod_proj t) (obimod_oid laws _), hW.proj_idem t,
        ocomp_oid_right]
    have hnat : ocomp laws (W.passWord c U) (otensor laws (W.projWord U) (oid laws [c])) =
        ocomp laws (otensor laws (oid laws [c]) (W.projWord U)) (W.passWord c U) := by
      rw [passWord_in hW c U, passWord_out hW c U]
    have hIH : ocomp laws (oadj laws (W.passWord c U))
        (ocomp laws (W.passWord c U) (otensor laws (W.projWord U) (oid laws [c]))) =
        otensor laws (W.projWord U) (oid laws [c]) := by
      rw [passWord_in hW c U]
      exact passWord_isom U
    have key := isom_step (W.pass t c) (W.passWord c U) (W.projWord U) (W.proj t) (hW.obimod_pass t c) hq hP
      (hW.obimod_proj t) hpp hidem hnat hIH
    rw [passStep_in (W.pass t c) (W.passWord c U) (W.proj t) (W.projWord U) hq (hW.obimod_proj t)
      (hW.pass_proj t c) (passWord_in hW c U)] at key
    apply eq_of_heq
    refine (heq_ocomp (by simp [wword]) (by simp [wword]) (by simp [wword])
      (heq_oadj (by simp [wword]) (by simp [wword]) (W.heq_passWord_cons c t U)) (W.heq_passWord_cons c t U)).trans
      ((heq_of_eq key).trans (otensor_projWord_cons_oid c t U).symm)

/-- **The passage of a whole word is coisometric onto the range of the projection**: `r r^† = 1 ⊗ ⊗P_U`. -/
theorem passWord_coisom : ∀ U : List W.T,
    ocomp laws (W.passWord c U) (oadj laws (W.passWord c U)) = otensor laws (oid laws [c]) (W.projWord U)
  | [] => by
    apply eq_of_heq
    refine (heq_ocomp (by simp [wword]) (by simp [wword]) (by simp [wword]) (W.heq_passWord_nil c)
      (heq_oadj (by simp [wword]) (by simp [wword]) (W.heq_passWord_nil c))).trans ?_
    rw [oadj_oid, ocomp_oid_right]
    exact (heq_oid (by simp)).trans (heq_of_eq (otensor_oid_oid laws [c] [])).symm
  | t :: U => by
    have hpa := hW.obimod_pass t c
    have hq := obimod_passWord hW c U
    have hP := obimod_projWord hW U
    have hppp : ocomp laws (W.pass t c) (ocomp laws (oadj laws (W.pass t c)) (W.pass t c)) = W.pass t c := by
      rw [(hW.pass_unitary t c).1, hW.pass_proj t c]
    have hF : ocomp laws (oadj laws (W.pass t c)) (ocomp laws (W.pass t c) (oadj laws (W.pass t c))) =
        ocut R R.unit (oadj laws (W.pass t c)) := by
      have h := congrArg (oadj laws) hppp
      rw [oadj_ocomp, oadj_ocomp, oadj_oadj laws _ hpa.1, ← ocomp_assoc] at h
      rw [ocut_unit laws]
      exact h
    have hE : ocut R R.unit (ocomp laws (W.pass t c) (oadj laws (W.pass t c))) =
        ocomp laws (W.pass t c) (oadj laws (W.pass t c)) := ocut_unit laws _
    have hIH : ocomp laws (W.passWord c U)
        (ocomp laws (oadj laws (W.passWord c U)) (otensor laws (oid laws [c]) (W.projWord U))) =
        otensor laws (oid laws [c]) (W.projWord U) := by
      have hout := congrArg (oadj laws) (passWord_out hW c U)
      rw [oadj_ocomp, oadj_otensor laws _ _ (olin_oid _) hP.2.1, oadj_oid, oadj_projWord hW] at hout
      rw [hout]
      exact passWord_coisom U
    have key := coisom_step (R.isCentral_unit laws) (W.pass t c) (W.passWord c U) (W.projWord U) hpa hq hP hF hE hIH
    have hS := W.heq_passWord_cons c t U
    have hX : HEq (otensor laws (oid laws [c]) (W.projWord (t :: U)))
        (otensor laws (ocomp laws (W.pass t c) (oadj laws (W.pass t c))) (W.projWord U)) := by
      rw [(hW.pass_unitary t c).2]
      exact oid_otensor_projWord_cons c t U
    have hout' : ocomp laws (oadj laws (passStep laws (W.pass t c) (W.passWord c U)))
        (otensor laws (ocomp laws (W.pass t c) (oadj laws (W.pass t c))) (W.projWord U)) =
        oadj laws (passStep laws (W.pass t c) (W.passWord c U)) := by
      have hpQ : ocomp laws (otensor laws (oid laws [c]) (W.proj t)) (W.pass t c) = W.pass t c := by
        rw [← (hW.pass_unitary t c).2, ← ocomp_assoc, (hW.pass_unitary t c).1, hW.pass_proj t c]
      have k := passStep_out (W.pass t c) (W.passWord c U) (W.proj t) (W.projWord U) hpa hP hpQ
        (passWord_out hW c U)
      have k' := congrArg (oadj laws) k
      rw [oadj_ocomp, oadj_otensor laws _ _ (olin_otensor (olin_oid _) (hW.obimod_proj t).2.2) hP.2.1,
        oadj_otensor laws _ _ (olin_oid _) (hW.obimod_proj t).2.1, oadj_oid, hW.proj_adj t, oadj_projWord hW U] at k'
      rw [(hW.pass_unitary t c).2]
      exact k'
    rw [hout'] at key
    apply eq_of_heq
    exact (heq_ocomp (by simp [wword]) (by simp [wword]) (by simp [wword]) hS
      (heq_oadj (by simp [wword]) (by simp [wword]) hS)).trans ((heq_of_eq key).trans hX.symm)

/-- **A map of the passed letter that every whole type passes passes every whole word**: from
`(r ⊗ 1) r_t = r_t (1 ⊗ r)` for the types, by cabling. -/
theorem passWord_phys (r : R.OMap [c] [c]) (hr : R.OBimod laws r)
    (h1 : ∀ t, ocomp laws (otensor laws r (oid laws (W.word t))) (W.pass t c) =
      ocomp laws (W.pass t c) (otensor laws (oid laws (W.word t)) r)) :
    ∀ U : List W.T, ocomp laws (otensor laws r (oid laws (W.wword U))) (W.passWord c U) =
      ocomp laws (W.passWord c U) (otensor laws (oid laws (W.wword U)) r)
  | [] => by
    have e1 : HEq (otensor laws r (oid laws (W.wword []))) r :=
      (heq_of_eq (otensor_oid_nil laws r hr.1)).trans (heq_ocast _ _ _)
    have e2 : HEq (otensor laws (oid laws (W.wword [])) r) r := heq_of_eq (oid_nil_otensor laws r hr.1)
    apply eq_of_heq
    refine (heq_ocomp (by simp [wword]) (by simp [wword]) (by simp [wword]) e1 (W.heq_passWord_nil c)).trans ?_
    refine (heq_of_eq (ocomp_oid_right laws r)).trans ?_
    refine HEq.trans ?_ (heq_ocomp (by simp [wword]) (by simp [wword]) (by simp [wword])
      (W.heq_passWord_nil c) e2).symm
    exact (heq_of_eq (ocomp_oid_left laws r hr.1)).symm
  | t :: U => by
    have key := passStep_phys (W.pass t c) (W.passWord c U) r (hW.obimod_pass t c) (obimod_passWord hW c U) hr
      (h1 t) (passWord_phys r hr h1 U)
    have hA : HEq (otensor laws r (oid laws (W.wword (t :: U))))
        (otensor laws (otensor laws r (oid laws (W.word t))) (oid laws (W.wword U))) := by
      refine (heq_otensor rfl rfl (W.wword_cons t U) (W.wword_cons t U) HEq.rfl (heq_oid (W.wword_cons t U))).trans ?_
      rw [← otensor_oid_oid laws (W.word t) (W.wword U)]
      exact (heq_otensor_assoc _ _ _).symm
    have hB : HEq (otensor laws (oid laws (W.wword (t :: U))) r)
        (otensor laws (oid laws (W.word t)) (otensor laws (oid laws (W.wword U)) r)) := by
      refine (heq_otensor (W.wword_cons t U) (W.wword_cons t U) rfl rfl (heq_oid (W.wword_cons t U)) HEq.rfl).trans ?_
      rw [← otensor_oid_oid laws (W.word t) (W.wword U)]
      exact heq_otensor_assoc _ _ _
    apply eq_of_heq
    refine (heq_ocomp (by simp [wword]) (by simp [wword]) (by simp [wword]) hA (W.heq_passWord_cons c t U)).trans ?_
    refine (heq_of_eq key).trans ?_
    exact heq_ocomp (by simp [wword]) (by simp [wword]) (by simp [wword]) (W.heq_passWord_cons c t U).symm hB.symm

/-- **The unit of a whole word passes the letter**: `r (u_U ⊗ 1) = 1 ⊗ u_U`. -/
theorem passWord_unit : ∀ U : List W.T,
    ocomp laws (W.passWord c U) (otensor laws (W.unitWord U) (oid laws [c])) =
      ocast R (by simp) rfl (otensor laws (oid laws [c]) (W.unitWord U))
  | [] => by
    apply eq_of_heq
    refine (heq_ocomp (by simp) (by simp [wword]) (by simp [wword]) (W.heq_passWord_nil c)
      (heq_of_eq (otensor_oid_oid laws [] [c]))).trans ?_
    refine (heq_of_eq (ocomp_oid_right laws (oid laws [c]))).trans ?_
    refine HEq.trans ?_ (heq_ocast _ _ _).symm
    exact (heq_of_eq (otensor_oid_oid laws [c] [])).symm
  | t :: U => by
    have hs := hW.obimod_unit t
    have hs' := obimod_unitWord hW U
    have hq := obimod_passWord hW c U
    have ih := passWord_unit U
    -- `(1_H ⊗ q)(s ⊗ (s' ⊗ 1)) = s ⊗ (1 ⊗ s')`
    have e1 : ocomp laws (otensor laws (oid laws (W.word t)) (W.passWord c U))
        (otensor laws (W.unit t) (otensor laws (W.unitWord U) (oid laws [c]))) =
        otensor laws (W.unit t) (ocast R (by simp) rfl (otensor laws (oid laws [c]) (W.unitWord U))) := by
      rw [otensor_ocomp_obimod laws _ _ _ _ hs hq, ocomp_oid_left laws _ hs.1, ih]
    -- `(p ⊗ 1_J)((s ⊗ 1_b) ⊗ s') = (1 ⊗ s) ⊗ s'`
    have e2 : ocomp laws (otensor laws (W.pass t c) (oid laws (W.wword U)))
        (otensor laws (otensor laws (W.unit t) (oid laws [c])) (W.unitWord U)) =
        otensor laws (ocast R (by simp) rfl (otensor laws (oid laws [c]) (W.unit t))) (W.unitWord U) := by
      rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_otensor hs (obimod_oid laws _)) (obimod_oid laws _),
        hW.pass_unit t c, ocomp_oid_left laws _ hs'.1]
    have hL : HEq (otensor laws (W.unitWord (t :: U)) (oid laws [c]))
        (otensor laws (W.unit t) (otensor laws (W.unitWord U) (oid laws [c]))) :=
      (heq_otensor rfl (W.wword_cons t U) rfl rfl (W.heq_unitWord_cons t U) HEq.rfl).trans (heq_otensor_assoc _ _ _)
    apply eq_of_heq
    refine (heq_ocomp (by simp) (by simp [wword]) (by simp [wword]) (W.heq_passWord_cons c t U) hL).trans ?_
    rw [← ocomp_assoc]
    have inner : HEq (ocomp laws (ocast R rfl (List.append_assoc (W.word t) [c] (W.wword U)).symm
          (otensor laws (oid laws (W.word t)) (W.passWord c U)))
          (otensor laws (W.unit t) (otensor laws (W.unitWord U) (oid laws [c]))))
        (otensor laws (otensor laws (W.unit t) (oid laws [c])) (W.unitWord U)) := by
      refine (heq_ocomp rfl rfl (List.append_assoc _ _ _) (heq_ocast _ _ _) HEq.rfl).trans ?_
      rw [e1]
      refine (heq_otensor rfl rfl (by simp) rfl HEq.rfl (heq_ocast _ _ _)).trans ?_
      exact (heq_otensor_assoc _ _ _).symm
    refine (heq_ocomp (by simp) rfl rfl HEq.rfl inner).trans ?_
    rw [e2]
    refine (heq_otensor (by simp) rfl rfl rfl (heq_ocast _ _ _) HEq.rfl).trans ?_
    refine (heq_otensor_assoc _ _ _).trans ?_
    refine HEq.trans ?_ (heq_ocast _ _ _).symm
    exact heq_otensor rfl rfl rfl (W.wword_cons t U).symm HEq.rfl (W.heq_unitWord_cons t U).symm

/-- The passage of a whole type lands in the range of its projection. -/
theorem pass_out (t : W.T) : ocomp laws (otensor laws (oid laws [c]) (W.proj t)) (W.pass t c) = W.pass t c := by
  rw [← (hW.pass_unitary t c).2, ← ocomp_assoc, (hW.pass_unitary t c).1, hW.pass_proj t c]

/-- **A map of a letter passing every whole type in the projected form passes it in the plain form.** -/
theorem pass_phys_of_proj (r : R.OMap [c] [c]) (hr : R.OBimod laws r) (t : W.T)
    (h : ocomp laws (W.pass t c) (otensor laws (W.proj t) r) = ocomp laws (otensor laws r (W.proj t)) (W.pass t c)) :
    ocomp laws (otensor laws r (oid laws (W.word t))) (W.pass t c) =
      ocomp laws (W.pass t c) (otensor laws (oid laws (W.word t)) r) := by
  have e1 : ocomp laws (otensor laws r (oid laws (W.word t))) (otensor laws (oid laws [c]) (W.proj t)) =
      otensor laws r (W.proj t) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _), ocomp_oid_right,
      ocomp_oid_left laws _ (hW.obimod_proj t).1]
  have e2 : ocomp laws (otensor laws (W.proj t) (oid laws [c])) (otensor laws (oid laws (W.word t)) r) =
      otensor laws (W.proj t) r := by
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _), ocomp_oid_right,
      ocomp_oid_left laws _ hr.1]
  conv_lhs => rw [← pass_out hW c t]
  rw [ocomp_assoc, e1, ← h, ← e2, ocomp_assoc, hW.pass_proj t c]

omit c in
/-- **The unit of a whole word lies in its range.** -/
theorem projWord_unitWord : ∀ U : List W.T, ocomp laws (W.projWord U) (W.unitWord U) = W.unitWord U
  | [] => ocomp_oid_right laws _
  | t :: U => by
    show ocomp laws (ocast R (W.wword_cons t U).symm (W.wword_cons t U).symm (otensor laws (W.proj t) (W.projWord U)))
        (ocast R rfl (W.wword_cons t U).symm (otensor laws (W.unit t) (W.unitWord U))) =
      ocast R rfl (W.wword_cons t U).symm (otensor laws (W.unit t) (W.unitWord U))
    rw [← ocast_ocomp, otensor_ocomp_obimod laws _ _ _ _ (hW.obimod_unit t) (obimod_projWord hW U),
      hW.proj_unit t, projWord_unitWord U]

/-- **The inverse passage carries the unit back**: `r^† (1 ⊗ u_U) = u_U ⊗ 1`. -/
theorem oadj_passWord_unit (U : List W.T) :
    ocomp laws (oadj laws (W.passWord c U)) (otensor laws (oid laws [c]) (W.unitWord U)) =
      otensor laws (W.unitWord U) (oid laws [c]) := by
  have h := passWord_unit hW c U
  have hu := obimod_unitWord hW U
  apply eq_of_heq
  have e : HEq (otensor laws (oid laws [c]) (W.unitWord U))
      (ocomp laws (W.passWord c U) (otensor laws (W.unitWord U) (oid laws [c]))) := by
    rw [h]
    exact (heq_ocast _ _ _).symm
  refine (heq_ocomp (by simp) rfl rfl HEq.rfl e).trans ?_
  apply heq_of_eq
  rw [ocomp_assoc, passWord_isom hW c U, otensor_ocomp_obimod laws _ _ _ _ hu (obimod_oid laws _),
    projWord_unitWord hW U, ocomp_oid_right]

end PassWord

/-! ### The chart of a path, the action and the bend -/

section Path

variable {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base}

variable (W) in
/-- **The chart of a path**: `P_{a U} = (1 ⊗ (P_U ⊗ 1) r_{A_U, a^v}^†) (P_a ⊗ 1)`, from the
neutral word of the path to its nested physical word. -/
def pathChart (Ch : W.LocalCharts rd) : ∀ U : List (Fin p), R.OMap (W.wword (U.map Ch.ty)) (R.nflat base U)
  | [] => oid laws []
  | a :: U => ocast R (W.wword_cons (Ch.ty a) (U.map Ch.ty)).symm (by simp [nflat_cons])
      (ocomp laws (otensor laws (oid laws [base a])
          (ocomp laws (otensor laws (pathChart Ch U) (oid laws [R.dual (base a)]))
            (oadj laws (W.passWord (R.dual (base a)) (U.map Ch.ty)))))
        (ocast R rfl (List.append_assoc [base a] [R.dual (base a)] _)
          (otensor laws (Ch.chart a) (oid laws (W.wword (U.map Ch.ty))))))

variable (W) in
/-- **The action of a neutral state on its path** (`act_U`): the chart of the state, bent by the
nested cap. -/
def act (Ch : W.LocalCharts rd) (U : List (Fin p)) (x : R.OMap [] (W.wword (U.map Ch.ty))) :
    R.OMap (U.map base) (U.map base) :=
  ocast R rfl (by simp)
    (ocomp laws (otensor laws (oid laws (U.map base)) (capWord laws (U.map base)))
      (ocast R rfl (by simp [nflat]) (otensor laws (ocomp laws (W.pathChart Ch U) x) (oid laws (U.map base)))))

variable (W) in
/-- **The bend of a physical endomorphism of a path** (`bend_U`): `P_U^† (B ⊗ 1) cup`. -/
def bend (Ch : W.LocalCharts rd) (U : List (Fin p)) (B : R.OMap (U.map base) (U.map base)) :
    R.OMap [] (W.wword (U.map Ch.ty)) :=
  ocomp laws (oadj laws (W.pathChart Ch U)) (ocast R rfl (nflat_map base U) (unbendMap laws (U.map base) B))

variable (Ch : W.LocalCharts rd)

/-- The middle of the chart of a path: the inverse passage of the rest back through the dual letter, then the chart
of the rest. -/
abbrev pathTail (a : Fin p) (U : List (Fin p)) :
    R.OMap ([R.dual (base a)] ++ W.wword (U.map Ch.ty)) (R.nflat base U ++ [R.dual (base a)]) :=
  ocomp laws (otensor laws (W.pathChart Ch U) (oid laws [R.dual (base a)]))
    (oadj laws (W.passWord (R.dual (base a)) (U.map Ch.ty)))

/-- The path chart of `a :: U` is the chart of `a` beside the identity, followed by the path tail
    of `a` and `U` beside the identity of the base letter of `a`. -/
theorem heq_pathChart_cons (a : Fin p) (U : List (Fin p)) :
    HEq (W.pathChart Ch (a :: U))
      (ocomp laws (otensor laws (oid laws [base a]) (pathTail Ch a U))
        (ocast R rfl (List.append_assoc [base a] [R.dual (base a)] _)
          (otensor laws (Ch.chart a) (oid laws (W.wword (U.map Ch.ty)))))) :=
  heq_ocast _ _ _

variable {Ch} (hW : W.Laws) (hC : Ch.Laws)
include hW hC

/-- The path chart of every word is a bimodule map. -/
theorem obimod_pathChart : ∀ U : List (Fin p), R.OBimod laws (W.pathChart Ch U)
  | [] => obimod_oid laws []
  | a :: U => obimod_ocast _ _ (obimod_ocomp (obimod_otensor (obimod_oid laws _)
      (obimod_ocomp (obimod_otensor (obimod_pathChart U) (obimod_oid laws _))
        (obimod_oadj laws (obimod_passWord hW _ _))))
      (obimod_ocast _ _ (obimod_otensor (hC.obimod_chart a) (obimod_oid laws _))))

/-- The path tail of a piece and a word is a bimodule map. -/
theorem obimod_pathTail (a : Fin p) (U : List (Fin p)) : R.OBimod laws (pathTail Ch a U) :=
  obimod_ocomp (obimod_otensor (obimod_pathChart hW hC U) (obimod_oid laws _))
    (obimod_oadj laws (obimod_passWord hW _ _))

omit hC in
/-- The inverse passage back through a letter is fixed by the range projection of the whole word. -/
theorem oadj_passWord_proj (c : Fin R.letters) (U : List W.T) :
    ocomp laws (oadj laws (W.passWord c U)) (otensor laws (oid laws [c]) (W.projWord U)) =
      oadj laws (W.passWord c U) := by
  have h := congrArg (oadj laws) (passWord_out hW c U)
  rw [oadj_ocomp, oadj_otensor laws _ _ (olin_oid _) (obimod_projWord hW U).2.1, oadj_oid, oadj_projWord hW U] at h
  exact h

/-- The range projection of the rest passes the chart of the first piece. -/
theorem chartTensor_proj (a : Fin p) (U : List (Fin p)) :
    ocomp laws
        (otensor laws (oid laws [base a]) (otensor laws (oid laws [R.dual (base a)]) (W.projWord (U.map Ch.ty))))
        (ocast R rfl (List.append_assoc [base a] [R.dual (base a)] (W.wword (U.map Ch.ty)))
          (otensor laws (Ch.chart a) (oid laws (W.wword (U.map Ch.ty))))) =
      ocomp laws (ocast R rfl (List.append_assoc [base a] [R.dual (base a)] (W.wword (U.map Ch.ty)))
          (otensor laws (Ch.chart a) (oid laws (W.wword (U.map Ch.ty)))))
        (otensor laws (W.proj (Ch.ty a)) (W.projWord (U.map Ch.ty))) := by
  have hP := obimod_projWord hW (U.map Ch.ty)
  have e1 : ocomp laws (otensor laws (Ch.chart a) (oid laws (W.wword (U.map Ch.ty))))
      (otensor laws (W.proj (Ch.ty a)) (W.projWord (U.map Ch.ty))) =
      ocomp laws (otensor laws (oid laws [base a, R.dual (base a)]) (W.projWord (U.map Ch.ty)))
        (otensor laws (Ch.chart a) (oid laws (W.wword (U.map Ch.ty)))) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ (hW.obimod_proj _) (obimod_oid laws _), hC.chart_proj a,
      ocomp_oid_left laws _ hP.1, otensor_ocomp_obimod laws _ _ _ _ (hC.obimod_chart a) hP,
      ocomp_oid_left laws _ (hC.obimod_chart a).1, ocomp_oid_right]
  have e2 : ocast R (List.append_assoc [base a] [R.dual (base a)] _) (List.append_assoc [base a] [R.dual (base a)] _)
      (otensor laws (oid laws [base a, R.dual (base a)]) (W.projWord (U.map Ch.ty))) =
      otensor laws (oid laws [base a]) (otensor laws (oid laws [R.dual (base a)]) (W.projWord (U.map Ch.ty))) := by
    apply eq_of_heq
    refine (heq_ocast _ _ _).trans ?_
    exact (heq_otensor rfl rfl rfl rfl (heq_of_eq (otensor_oid_oid laws [base a] [R.dual (base a)])).symm
      HEq.rfl).trans (heq_otensor_assoc _ _ _)
  rw [← e2, ← ocast_ocomp laws rfl (List.append_assoc [base a] [R.dual (base a)] (W.wword (U.map Ch.ty)))
    (List.append_assoc [base a] [R.dual (base a)] (W.wword (U.map Ch.ty))), ← e1, ocomp_ocast_rfl_left]

/-- **The chart of a path absorbs the range projection of its neutral word.** -/
theorem pathChart_proj : ∀ U : List (Fin p),
    ocomp laws (W.pathChart Ch U) (W.projWord (U.map Ch.ty)) = W.pathChart Ch U
  | [] => ocomp_oid_right laws _
  | a :: U => by
    -- the tail absorbs the projection of the rest
    have hTP : ocomp laws (pathTail Ch a U) (otensor laws (oid laws [R.dual (base a)]) (W.projWord (U.map Ch.ty))) =
        pathTail Ch a U := by
      unfold pathTail
      rw [← ocomp_assoc, oadj_passWord_proj hW _ _]
    apply eq_of_heq
    refine (heq_ocomp (by simp [wword]) (by simp [wword]) (by simp [nflat_cons]) (heq_pathChart_cons Ch a U)
      (W.heq_projWord_cons _ _)).trans ?_
    refine HEq.trans ?_ (heq_pathChart_cons Ch a U).symm
    apply heq_of_eq
    rw [← ocomp_assoc, ← chartTensor_proj hW hC a U, ocomp_assoc,
      otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_pathTail hW hC a U), ocomp_oid_right, hTP]

omit hC in
/-- The tail of the chart of a path on the unit of the rest: `T (1 ⊗ u_U) = P_U u_U ⊗ 1`. -/
theorem pathTail_unit (a : Fin p) (U : List (Fin p)) :
    ocomp laws (pathTail Ch a U) (otensor laws (oid laws [R.dual (base a)]) (W.unitWord (U.map Ch.ty))) =
      otensor laws (ocomp laws (W.pathChart Ch U) (W.unitWord (U.map Ch.ty))) (oid laws [R.dual (base a)]) := by
  unfold pathTail
  rw [← ocomp_assoc, oadj_passWord_unit hW _ _, otensor_ocomp_obimod laws _ _ _ _ (obimod_unitWord hW _)
    (obimod_oid laws _), ocomp_oid_right]

variable (hRd : W.ReaderLaws rd) (hrb : ∀ a, R.OBimod laws (rd a)) (snake : R.Snake)

include hRd hrb snake in
/-- **The final projection of the chart of a path is the physical reader corner of the path**: `P_U P_U^† =`
the readers on the word with their mates on its dual. -/
theorem pathChart_coisom : ∀ U : List (Fin p),
    ocomp laws (W.pathChart Ch U) (oadj laws (W.pathChart Ch U)) = nestCorner laws rd U
  | [] => by
    show ocomp laws (oid laws []) (oadj laws (oid laws [])) = otensor laws (oid laws []) (oid laws [])
    rw [oadj_oid, ocomp_oid_right, otensor_oid_oid]
    rfl
  | a :: U => by
    have hT := obimod_pathTail hW hC a U
    have hPU := obimod_pathChart hW hC U
    have hm : R.OBimod laws (mateLetter laws (base a) (rd a)) := obimod_mateLetter (hrb a)
    have hr := obimod_passWord hW (R.dual (base a)) (U.map Ch.ty)
    have hPw := obimod_projWord hW (U.map Ch.ty)
    -- the mate of the reader passes the whole word of the rest
    have hmp := passWord_phys hW (R.dual (base a)) (mateLetter laws (base a) (rd a)) hm
      (fun t => pass_phys_of_proj hW _ _ hm t (hRd.pass_mateReader t a)) (U.map Ch.ty)
    have e3 : ocomp laws (oadj laws (W.passWord (R.dual (base a)) (U.map Ch.ty)))
        (ocomp laws (otensor laws (mateLetter laws (base a) (rd a)) (oid laws (W.wword (U.map Ch.ty))))
          (W.passWord (R.dual (base a)) (U.map Ch.ty))) =
        otensor laws (W.projWord (U.map Ch.ty)) (mateLetter laws (base a) (rd a)) := by
      rw [hmp, ocomp_assoc, passWord_isom hW, otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _)
        (obimod_oid laws _), ocomp_oid_right, ocomp_oid_left laws _ hm.1]
    -- the tail sandwich
    have e4 : ocomp laws (pathTail Ch a U)
        (ocomp laws (otensor laws (mateLetter laws (base a) (rd a)) (oid laws (W.wword (U.map Ch.ty))))
          (oadj laws (pathTail Ch a U))) =
        otensor laws (nestCorner laws rd U) (mateLetter laws (base a) (rd a)) := by
      unfold pathTail
      rw [oadj_ocomp, oadj_oadj laws _ hr.1, oadj_otensor laws _ _ hPU.2.2 (leftComm_oid laws _), oadj_oid]
      calc _ = ocomp laws (otensor laws (W.pathChart Ch U) (oid laws [R.dual (base a)]))
            (ocomp laws (ocomp laws (oadj laws (W.passWord (R.dual (base a)) (U.map Ch.ty)))
              (ocomp laws (otensor laws (mateLetter laws (base a) (rd a)) (oid laws (W.wword (U.map Ch.ty))))
                (W.passWord (R.dual (base a)) (U.map Ch.ty))))
              (otensor laws (oadj laws (W.pathChart Ch U)) (oid laws [R.dual (base a)]))) := by
            simp only [ocomp_assoc]
        _ = _ := by
            rw [e3, ocomp_assoc, otensor_ocomp_obimod laws _ _ _ _ hPw (obimod_oid laws _),
              pathChart_proj hW hC U, ocomp_oid_left laws _ hm.1,
              otensor_ocomp_obimod laws _ _ _ _ (obimod_oadj laws hPU) hm, ocomp_oid_right,
              pathChart_coisom U]
    -- the chart of the first piece with its adjoint: the reader with its mate
    have e5 : ocomp laws (ocast R rfl (List.append_assoc [base a] [R.dual (base a)] (W.wword (U.map Ch.ty)))
          (otensor laws (Ch.chart a) (oid laws (W.wword (U.map Ch.ty)))))
        (oadj laws (ocast R rfl (List.append_assoc [base a] [R.dual (base a)] (W.wword (U.map Ch.ty)))
          (otensor laws (Ch.chart a) (oid laws (W.wword (U.map Ch.ty)))))) =
        otensor laws (rd a) (otensor laws (mateLetter laws (base a) (rd a)) (oid laws (W.wword (U.map Ch.ty)))) := by
      apply eq_of_heq
      refine (heq_ocomp (List.append_assoc _ _ _).symm rfl (List.append_assoc _ _ _).symm (heq_ocast _ _ _)
        (heq_oadj rfl (List.append_assoc _ _ _).symm (heq_ocast _ _ _))).trans ?_
      rw [oadj_otensor laws _ _ (hC.obimod_chart a).2.2 (leftComm_oid laws _), oadj_oid,
        otensor_ocomp_obimod laws _ _ _ _ (obimod_oadj laws (hC.obimod_chart a)) (obimod_oid laws _),
        ocomp_oid_right, hC.chart_chart_adj a, pieceCorner_eq_otensor_mate snake hrb a]
      exact heq_otensor_assoc _ _ _
    apply eq_of_heq
    refine (heq_ocomp (nflat_cons base a U) (W.wword_cons _ _) (nflat_cons base a U) (heq_pathChart_cons Ch a U)
      (heq_oadj (W.wword_cons _ _) (nflat_cons base a U) (heq_pathChart_cons Ch a U))).trans ?_
    refine HEq.trans ?_ (heq_nestCorner_cons laws a U).symm
    apply heq_of_eq
    rw [oadj_ocomp, ← ocomp_assoc, ocomp_assoc laws (ocast R _ _ _), e5,
      oadj_otensor laws _ _ (olin_oid _) hT.2.1, oadj_oid, ocomp_assoc,
      otensor_ocomp_obimod laws _ _ _ _ (hrb a) hT, ocomp_oid_left laws _ (hrb a).1,
      otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_ocomp hT
        (obimod_otensor hm (obimod_oid laws _))), ocomp_oid_right, ← ocomp_assoc, e4]

omit hW hC in
/-- A state placed between the identity of the letter and the identity of the dual letter of a piece, after the unit of
the piece, is the reader of the piece beside it after the cup. -/
theorem otensor_pieceCup (hrb : ∀ a, R.OBimod laws (rd a)) (a : Fin p) {Y : List (Fin R.letters)}
    (X : R.OMap [] Y) (hX : R.OBimod laws X) :
    ocomp laws (otensor laws (oid laws [base a]) (otensor laws X (oid laws [R.dual (base a)]))) (pieceCup laws rd a) =
      ocomp laws (otensor laws (rd a) (otensor laws X (oid laws [R.dual (base a)]))) (ocup laws (base a)) := by
  unfold pieceCup
  rw [ocomp_assoc]
  have h := otensor_ocomp_obimod laws (oid laws [base a]) (otensor laws X (oid laws [R.dual (base a)])) (rd a)
    (oid laws ([] ++ [R.dual (base a)])) (hrb a) (obimod_otensor hX (obimod_oid laws _))
  rw [ocomp_oid_left laws _ (hrb a).1, ocomp_oid_right] at h
  exact congrArg (fun F => ocomp laws F (ocup laws (base a))) h

omit hW hC in
/-- The unbending of the readers of a word with one more piece in front. -/
theorem heq_unbendMap_readerWord_cons (hrb : ∀ a, R.OBimod laws (rd a)) (a : Fin p) (U : List (Fin p)) :
    HEq (unbendMap laws ((a :: U).map base) (readerWord laws rd (a :: U)))
      (ocomp laws (otensor laws (rd a)
        (otensor laws (unbendMap laws (U.map base) (readerWord laws rd U)) (oid laws [R.dual (base a)])))
        (ocup laws (base a))) := by
  have hRd := obimod_readerWord_of laws hrb U
  have hD := obimod_cupWord laws (U.map base)
  have hU : R.OBimod laws (otensor laws (readerWord laws rd U) (oid laws (R.revDual (U.map base)))) :=
    obimod_otensor hRd (obimod_oid laws _)
  have hcup : HEq (cupWord laws ((a :: U).map base))
      (ocomp laws (otensor laws (oid laws [base a]) (otensor laws (cupWord laws (U.map base))
        (oid laws [R.dual (base a)]))) (ocup laws (base a))) := heq_ocast _ _ _
  have hX : HEq (otensor laws (readerWord laws rd (a :: U)) (oid laws (R.revDual ((a :: U).map base))))
      (otensor laws (rd a) (otensor laws (otensor laws (readerWord laws rd U) (oid laws (R.revDual (U.map base))))
        (oid laws [R.dual (base a)]))) := by
    refine (heq_otensor rfl rfl (revDual_cons _ _) (revDual_cons _ _) HEq.rfl (heq_oid (revDual_cons _ _))).trans ?_
    refine (heq_otensor_assoc _ _ _).trans ?_
    refine heq_otensor rfl rfl (List.append_assoc _ _ _).symm (List.append_assoc _ _ _).symm HEq.rfl ?_
    rw [← otensor_oid_oid laws (R.revDual (U.map base)) [R.dual (base a)]]
    exact (heq_otensor_assoc _ _ _).symm
  unfold unbendMap
  refine (heq_ocomp rfl (by simp [revDual_cons]) (by simp [revDual_cons]) hX hcup).trans ?_
  apply heq_of_eq
  rw [ocomp_assoc, otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_otensor hU (obimod_oid laws _)),
    ocomp_oid_right, otensor_ocomp_obimod laws _ _ _ _ hD (obimod_oid laws _), ocomp_oid_right]

include hrb in
/-- **The chart of a path carries the unit of its neutral word to the bent readers of the path.** -/
theorem pathChart_unit : ∀ U : List (Fin p),
    ocomp laws (W.pathChart Ch U) (W.unitWord (U.map Ch.ty)) =
      ocast R rfl (nflat_map base U) (unbendMap laws (U.map base) (readerWord laws rd U))
  | [] => by
    show ocomp laws (oid laws []) (oid laws []) = ocomp laws (otensor laws (oid laws []) (oid laws [])) (oid laws [])
    rw [otensor_oid_oid]
    rfl
  | a :: U => by
    have hu := obimod_unitWord hW (U.map Ch.ty)
    have hT := obimod_pathTail hW hC a U
    have hpc := obimod_pieceCup hrb a
    have hun : R.OBimod laws (unbendMap laws (U.map base) (readerWord laws rd U)) :=
      obimod_unbendMap laws _ (obimod_readerWord_of laws hrb U)
    have eB : ocomp laws (ocast R rfl (List.append_assoc [base a] [R.dual (base a)] (W.wword (U.map Ch.ty)))
          (otensor laws (Ch.chart a) (oid laws (W.wword (U.map Ch.ty)))))
          (otensor laws (W.unit (Ch.ty a)) (W.unitWord (U.map Ch.ty))) =
        ocast R rfl (List.append_assoc [base a] [R.dual (base a)] (W.wword (U.map Ch.ty)))
          (otensor laws (pieceCup laws rd a) (W.unitWord (U.map Ch.ty))) := by
      rw [ocomp_ocast_rfl_left, otensor_ocomp_obimod laws _ _ _ _ (hW.obimod_unit _) (obimod_oid laws _),
        hC.chart_unit a, ocomp_oid_left laws _ hu.1]
    have eC : HEq (ocast R rfl (List.append_assoc [base a] [R.dual (base a)] (W.wword (U.map Ch.ty)))
          (otensor laws (pieceCup laws rd a) (W.unitWord (U.map Ch.ty))))
        (ocomp laws (otensor laws (oid laws [base a]) (otensor laws (oid laws [R.dual (base a)])
          (W.unitWord (U.map Ch.ty)))) (pieceCup laws rd a)) := by
      refine (heq_ocast _ _ _).trans ?_
      have e : otensor laws (pieceCup laws rd a) (W.unitWord (U.map Ch.ty)) =
          ocomp laws (otensor laws (oid laws [base a, R.dual (base a)]) (W.unitWord (U.map Ch.ty)))
            (otensor laws (pieceCup laws rd a) (oid laws [])) := by
        rw [otensor_ocomp_obimod laws _ _ _ _ hpc hu, ocomp_oid_left laws _ hpc.1, ocomp_oid_right]
      rw [e]
      refine heq_ocomp (u := [] ++ []) (u' := []) (v := [base a, R.dual (base a)] ++ [])
        (v' := [base a, R.dual (base a)]) rfl rfl
        (List.append_assoc [base a] [R.dual (base a)] (W.wword (U.map Ch.ty))) ?_ ?_
      · exact (heq_otensor rfl rfl rfl rfl (heq_of_eq (otensor_oid_oid laws [base a] [R.dual (base a)])).symm
          HEq.rfl).trans (heq_otensor_assoc _ _ _)
      · exact (heq_of_eq (otensor_oid_nil laws _ hpc.1)).trans (heq_ocast _ _ _)
    apply eq_of_heq
    refine (heq_ocomp rfl (W.wword_cons _ _) (nflat_cons base a U) (heq_pathChart_cons Ch a U)
      (W.heq_unitWord_cons _ _)).trans ?_
    refine HEq.trans ?_ (heq_unbendMap_readerWord_cons hrb a U).symm
    rw [← ocomp_assoc, eB]
    refine (heq_ocomp rfl rfl rfl HEq.rfl eC).trans ?_
    apply heq_of_eq
    rw [ocomp_assoc, otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) hT, ocomp_oid_right,
      pathTail_unit hW a U, pathChart_unit U]
    exact otensor_pieceCup hrb a _ hun

include hRd hrb snake in
/-- The chart of a path on the bend of a physical endomorphism is the unbending of its reader sandwich. -/
theorem pathChart_bend (U : List (Fin p)) {B : R.OMap (U.map base) (U.map base)} (hB : R.OBimod laws B) :
    ocomp laws (W.pathChart Ch U) (W.bend Ch U B) =
      ocast R rfl (nflat_map base U)
        (unbendMap laws (U.map base) (ocomp laws (readerWord laws rd U) (ocomp laws B (readerWord laws rd U)))) := by
  unfold bend
  rw [ocomp_assoc, pathChart_coisom hW hC hRd hrb snake U, nestCorner_unbendMap laws hrb snake U hB]

include hRd hrb snake in
/-- **`act (bend B)` is the reader sandwich.** -/
theorem act_bend (U : List (Fin p)) {B : R.OMap (U.map base) (U.map base)} (hB : R.OBimod laws B) :
    W.act Ch U (W.bend Ch U B) = ocomp laws (readerWord laws rd U) (ocomp laws B (readerWord laws rd U)) := by
  have hRd' := obimod_readerWord_of laws hrb U
  have hS : R.OBimod laws (ocomp laws (readerWord laws rd U) (ocomp laws B (readerWord laws rd U))) :=
    obimod_ocomp hRd' (obimod_ocomp hB hRd')
  have hin : HEq (ocast R rfl (by simp [nflat] : R.nflat base U ++ U.map base =
        U.map base ++ (R.revDual (U.map base) ++ U.map base))
        (otensor laws (ocast R rfl (nflat_map base U) (unbendMap laws (U.map base)
          (ocomp laws (readerWord laws rd U) (ocomp laws B (readerWord laws rd U))))) (oid laws (U.map base))))
      (ocast R rfl (List.append_assoc (U.map base) (R.revDual (U.map base)) (U.map base))
        (otensor laws (unbendMap laws (U.map base) (ocomp laws (readerWord laws rd U)
          (ocomp laws B (readerWord laws rd U)))) (oid laws (U.map base)))) :=
    (heq_ocast _ _ _).trans ((heq_otensor rfl (nflat_map base U).symm rfl rfl (heq_ocast _ _ _) HEq.rfl).trans
      (heq_ocast _ _ _).symm)
  apply eq_of_heq
  unfold act
  rw [pathChart_bend hW hC hRd hrb snake U hB]
  refine (heq_ocast _ _ _).trans ?_
  refine (heq_ocomp rfl (by simp) rfl HEq.rfl hin).trans ?_
  rw [bend_unbendMap laws snake _ _ hS]
  exact heq_ocast _ _ _

include hrb snake in
omit hW in
/-- The reader of a piece on the physical leg of its chart: `(Θ_a ⊗ 1) P_a = P_a`. -/
theorem reader_chart (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a) (a : Fin p) :
    ocomp laws (otensor laws (rd a) (oid laws [R.dual (base a)])) (Ch.chart a) = Ch.chart a := by
  have hm : R.OBimod laws (mateLetter laws (base a) (rd a)) := obimod_mateLetter (hrb a)
  conv_lhs => rw [← hC.corner_chart a]
  rw [pieceCorner_eq_otensor_mate snake hrb a, ocomp_assoc,
    otensor_ocomp_obimod laws _ _ _ _ (hrb a) (obimod_oid laws _), hri a, ocomp_oid_left laws _ hm.1,
    ← pieceCorner_eq_otensor_mate snake hrb a, hC.corner_chart a]

omit hW hC in
/-- The readers of a path on the physical legs of its nested word. -/
theorem heq_readerNest_cons (a : Fin p) (U : List (Fin p)) :
    HEq (ocast R (nflat_map base (a :: U)) (nflat_map base (a :: U))
        (otensor laws (readerWord laws rd (a :: U)) (oid laws (R.revDual ((a :: U).map base)))))
      (otensor laws (rd a) (otensor laws (ocast R (nflat_map base U) (nflat_map base U)
        (otensor laws (readerWord laws rd U) (oid laws (R.revDual (U.map base))))) (oid laws [R.dual (base a)]))) := by
  refine (heq_ocast _ _ _).trans ?_
  refine (heq_otensor rfl rfl (revDual_cons _ _) (revDual_cons _ _) HEq.rfl (heq_oid (revDual_cons _ _))).trans ?_
  refine (heq_otensor_assoc _ _ _).trans ?_
  refine heq_otensor rfl rfl (List.append_assoc _ _ _).symm (List.append_assoc _ _ _).symm HEq.rfl ?_
  rw [← otensor_oid_oid laws (R.revDual (U.map base)) [R.dual (base a)]]
  refine (heq_otensor_assoc _ _ _).symm.trans ?_
  exact heq_otensor rfl rfl rfl rfl (heq_ocast _ _ _).symm HEq.rfl

include hrb snake in
/-- **The readers of a path on its physical legs absorb the chart of the path**: `(Θ_U ⊗ 1) P_U = P_U`. -/
theorem readerWord_pathChart (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a) : ∀ U : List (Fin p),
    ocomp laws (ocast R (nflat_map base U) (nflat_map base U)
        (otensor laws (readerWord laws rd U) (oid laws (R.revDual (U.map base))))) (W.pathChart Ch U) =
      W.pathChart Ch U
  | [] => by
    show ocomp laws (otensor laws (oid laws []) (oid laws [])) (oid laws []) = oid laws []
    rw [otensor_oid_oid, ocomp_oid_right]
    rfl
  | a :: U => by
    have hT := obimod_pathTail hW hC a U
    have hRdU := obimod_readerWord_of laws hrb U
    have hN : R.OBimod laws (ocast R (nflat_map base U) (nflat_map base U)
        (otensor laws (readerWord laws rd U) (oid laws (R.revDual (U.map base))))) :=
      obimod_ocast _ _ (obimod_otensor hRdU (obimod_oid laws _))
    have ih := readerWord_pathChart hri U
    have eT : ocomp laws (otensor laws (ocast R (nflat_map base U) (nflat_map base U)
        (otensor laws (readerWord laws rd U) (oid laws (R.revDual (U.map base))))) (oid laws [R.dual (base a)]))
        (pathTail Ch a U) = pathTail Ch a U := by
      unfold pathTail
      rw [ocomp_assoc, otensor_ocomp_obimod laws _ _ _ _ (obimod_pathChart hW hC U) (obimod_oid laws _),
        ocomp_oid_right, ih]
    have eB : ocomp laws (otensor laws (rd a) (oid laws ([R.dual (base a)] ++ W.wword (U.map Ch.ty))))
        (ocast R rfl (List.append_assoc [base a] [R.dual (base a)] (W.wword (U.map Ch.ty)))
          (otensor laws (Ch.chart a) (oid laws (W.wword (U.map Ch.ty))))) =
        ocast R rfl (List.append_assoc [base a] [R.dual (base a)] (W.wword (U.map Ch.ty)))
          (otensor laws (Ch.chart a) (oid laws (W.wword (U.map Ch.ty)))) := by
      apply eq_of_heq
      have hS : HEq (otensor laws (rd a) (oid laws ([R.dual (base a)] ++ W.wword (U.map Ch.ty))))
          (otensor laws (otensor laws (rd a) (oid laws [R.dual (base a)])) (oid laws (W.wword (U.map Ch.ty)))) := by
        rw [← otensor_oid_oid laws [R.dual (base a)] (W.wword (U.map Ch.ty))]
        exact (heq_otensor_assoc _ _ _).symm
      refine (heq_ocomp rfl (List.append_assoc _ _ _).symm (List.append_assoc _ _ _).symm hS
        (heq_ocast _ _ _)).trans ?_
      rw [otensor_ocomp_obimod laws _ _ _ _ (hC.obimod_chart a) (obimod_oid laws _),
        reader_chart hC hrb snake hri a, ocomp_oid_right]
      exact (heq_ocast _ _ _).symm
    apply eq_of_heq
    refine (heq_ocomp (W.wword_cons _ _) (nflat_cons base a U) (nflat_cons base a U) (heq_readerNest_cons a U)
      (heq_pathChart_cons Ch a U)).trans ?_
    refine HEq.trans ?_ (heq_pathChart_cons Ch a U).symm
    apply heq_of_eq
    have e6 : otensor laws (rd a) (pathTail Ch a U) =
        ocomp laws (otensor laws (oid laws [base a]) (pathTail Ch a U))
          (otensor laws (rd a) (oid laws ([R.dual (base a)] ++ W.wword (U.map Ch.ty)))) := by
      rw [otensor_ocomp_obimod laws _ _ _ _ (hrb a) hT, ocomp_oid_left laws _ (hrb a).1, ocomp_oid_right]
    rw [ocomp_assoc, otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_otensor hN (obimod_oid laws _)),
      ocomp_oid_right, eT, e6, ← ocomp_assoc, eB]

omit hW in
include hrb snake in
/-- The reader of the first piece on the chart of the first piece, tensored with the rest. -/
theorem reader_chartTensor (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a) (a : Fin p) (U : List (Fin p)) :
    ocomp laws (otensor laws (rd a) (oid laws ([R.dual (base a)] ++ W.wword (U.map Ch.ty))))
        (ocast R rfl (List.append_assoc [base a] [R.dual (base a)] (W.wword (U.map Ch.ty)))
          (otensor laws (Ch.chart a) (oid laws (W.wword (U.map Ch.ty))))) =
      ocast R rfl (List.append_assoc [base a] [R.dual (base a)] (W.wword (U.map Ch.ty)))
        (otensor laws (Ch.chart a) (oid laws (W.wword (U.map Ch.ty)))) := by
  apply eq_of_heq
  have hS : HEq (otensor laws (rd a) (oid laws ([R.dual (base a)] ++ W.wword (U.map Ch.ty))))
      (otensor laws (otensor laws (rd a) (oid laws [R.dual (base a)])) (oid laws (W.wword (U.map Ch.ty)))) := by
    rw [← otensor_oid_oid laws [R.dual (base a)] (W.wword (U.map Ch.ty))]
    exact (heq_otensor_assoc _ _ _).symm
  refine (heq_ocomp rfl (List.append_assoc _ _ _).symm (List.append_assoc _ _ _).symm hS (heq_ocast _ _ _)).trans ?_
  rw [otensor_ocomp_obimod laws _ _ _ _ (hC.obimod_chart a) (obimod_oid laws _), reader_chart hC hrb snake hri a,
    ocomp_oid_right]
  exact (heq_ocast _ _ _).symm

include hrb snake in
/-- **At an atom from which the path fails, the chart of the path vanishes**, given that a reader live at an atom
reaches an atom. -/
theorem pathChart_dead (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
    (hreach : ∀ (a : Fin p) (e : W.Atom), ocut R e.1 (rd a) ≠ 0 → W.reach rd a e ≠ none) :
    ∀ (U : List (Fin p)) (e : W.Atom), W.trm rd e U = none → ocut R e.1 (W.pathChart Ch U) = 0
  | [], e, he => by simp [trm_nil] at he
  | a :: U, e, he => by
    have hT := obimod_pathTail hW hC a U
    -- the chart of the first piece carries its reader on the physical leg
    have eRB : ocomp laws (otensor laws (oid laws [base a]) (pathTail Ch a U))
        (ocast R rfl (List.append_assoc [base a] [R.dual (base a)] (W.wword (U.map Ch.ty)))
          (otensor laws (Ch.chart a) (oid laws (W.wword (U.map Ch.ty))))) =
        ocomp laws (otensor laws (rd a) (pathTail Ch a U))
          (ocast R rfl (List.append_assoc [base a] [R.dual (base a)] (W.wword (U.map Ch.ty)))
            (otensor laws (Ch.chart a) (oid laws (W.wword (U.map Ch.ty))))) := by
      have e6 : otensor laws (rd a) (pathTail Ch a U) =
          ocomp laws (otensor laws (oid laws [base a]) (pathTail Ch a U))
            (otensor laws (rd a) (oid laws ([R.dual (base a)] ++ W.wword (U.map Ch.ty)))) := by
        rw [otensor_ocomp_obimod laws _ _ _ _ (hrb a) hT, ocomp_oid_left laws _ (hrb a).1, ocomp_oid_right]
      rw [e6, ← ocomp_assoc, reader_chartTensor hC hrb snake hri a U]
    have key : ocut R e.1 (otensor laws (rd a) (pathTail Ch a U)) = 0 := by
      rw [← otensor_ocut_left laws e.2.1.1]
      cases hk : W.reach rd a e with
      | none =>
        have h0 : ocut R e.1 (rd a) = 0 := by
          by_contra hne
          exact hreach a e hne hk
        rw [h0, otensor_zero_left]
      | some k =>
        rw [trm_cons, hk, Option.bind_some] at he
        rw [(W.reach_some hk).2, otensor_rcut_left laws k.2.1.1 _ _ hT.1]
        have ih := pathChart_dead hri hreach U k he
        unfold pathTail
        rw [ocut_ocomp, ← otensor_ocut_left laws k.2.1.1, ih, otensor_zero_left, ocomp_zero_left,
          otensor_zero_right]
    show ocut R e.1 (ocast R _ _ _) = 0
    rw [ocut_ocast, eRB, ocut_ocomp, key, ocomp_zero_left, ocast_zero]

include hrb snake in
/-- **At an atom from which the path is live, the chart of the path is isometric on the neutral range**, given
that the atom lies under the left support of each live reader. -/
theorem pathChart_isom (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
    (hlsupp : ∀ (a : Fin p) (e : W.Atom), W.reach rd a e ≠ none → R.prod e.1 (Ch.leftSupp a) = e.1) :
    ∀ (U : List (Fin p)) (e k : W.Atom), W.trm rd e U = some k →
      ocut R e.1 (ocomp laws (oadj laws (W.pathChart Ch U)) (W.pathChart Ch U)) =
        ocut R e.1 (W.projWord (U.map Ch.ty))
  | [], e, k, _ => by
    show ocut R e.1 (ocomp laws (oadj laws (oid laws [])) (oid laws [])) = ocut R e.1 (oid laws [])
    rw [oadj_oid, ocomp_oid_right]
  | a :: U, e, k, he => by
    rw [trm_cons, Option.bind_eq_some_iff] at he
    obtain ⟨k', hk', hU⟩ := he
    have hT := obimod_pathTail hW hC a U
    have hr := obimod_passWord hW (R.dual (base a)) (U.map Ch.ty)
    have hPU := obimod_pathChart hW hC U
    have hPw := obimod_projWord hW (U.map Ch.ty)
    have hch := hC.obimod_chart a
    -- the tail on the live atom reached through the first piece
    have eM : ocut R k'.1 (ocomp laws (oadj laws (pathTail Ch a U)) (pathTail Ch a U)) =
        ocut R k'.1 (otensor laws (oid laws [R.dual (base a)]) (W.projWord (U.map Ch.ty))) := by
      unfold pathTail
      rw [oadj_ocomp, oadj_oadj laws _ hr.1, oadj_otensor laws _ _ hPU.2.2 (leftComm_oid laws _), oadj_oid]
      have e1 : ocomp laws (ocomp laws (W.passWord (R.dual (base a)) (U.map Ch.ty))
          (otensor laws (oadj laws (W.pathChart Ch U)) (oid laws [R.dual (base a)])))
          (ocomp laws (otensor laws (W.pathChart Ch U) (oid laws [R.dual (base a)]))
            (oadj laws (W.passWord (R.dual (base a)) (U.map Ch.ty)))) =
          ocomp laws (W.passWord (R.dual (base a)) (U.map Ch.ty))
            (ocomp laws (otensor laws (ocomp laws (oadj laws (W.pathChart Ch U)) (W.pathChart Ch U))
              (oid laws [R.dual (base a)])) (oadj laws (W.passWord (R.dual (base a)) (U.map Ch.ty)))) := by
        have h1 : otensor laws (ocomp laws (oadj laws (W.pathChart Ch U)) (W.pathChart Ch U))
            (oid laws [R.dual (base a)]) =
            ocomp laws (otensor laws (oadj laws (W.pathChart Ch U)) (oid laws [R.dual (base a)]))
              (otensor laws (W.pathChart Ch U) (oid laws [R.dual (base a)])) := by
          rw [otensor_ocomp_obimod laws _ _ _ _ hPU (obimod_oid laws _), ocomp_oid_right]
        rw [h1, ← ocomp_assoc, ← ocomp_assoc]
      rw [e1, ← ocomp_ocut_right laws k'.2.1.1 _ _ hr.1 hr.2.1, ocut_ocomp, ← otensor_ocut_left laws k'.2.1.1,
        pathChart_isom hri hlsupp U k' k hU, otensor_ocut_left laws k'.2.1.1, ← ocut_ocomp,
        ocomp_ocut_right laws k'.2.1.1 _ _ hr.1 hr.2.1]
      have e2 : ocomp laws (otensor laws (W.projWord (U.map Ch.ty)) (oid laws [R.dual (base a)]))
          (oadj laws (W.passWord (R.dual (base a)) (U.map Ch.ty))) =
          oadj laws (W.passWord (R.dual (base a)) (U.map Ch.ty)) := by
        have h := congrArg (oadj laws) (passWord_in hW (R.dual (base a)) (U.map Ch.ty))
        rw [oadj_ocomp, oadj_otensor laws _ _ hPw.2.2 (leftComm_oid laws _), oadj_oid, oadj_projWord hW] at h
        exact h
      rw [e2, passWord_coisom hW]
    -- the chart of the first piece, with the reader of the first piece on its physical leg
    have hB : R.OBimod laws (ocast R rfl (List.append_assoc [base a] [R.dual (base a)] (W.wword (U.map Ch.ty)))
        (otensor laws (Ch.chart a) (oid laws (W.wword (U.map Ch.ty))))) :=
      obimod_ocast _ _ (obimod_otensor hch (obimod_oid laws _))
    have hBa := obimod_oadj laws hB
    have hM : R.OBimod laws (ocomp laws (oadj laws (pathTail Ch a U)) (pathTail Ch a U)) :=
      obimod_ocomp (obimod_oadj laws hT) hT
    have h1P : R.OBimod laws (otensor laws (oid laws [R.dual (base a)]) (W.projWord (U.map Ch.ty))) :=
      obimod_otensor (obimod_oid laws _) hPw
    have eA : ocomp laws (oadj laws (otensor laws (oid laws [base a]) (pathTail Ch a U)))
        (otensor laws (oid laws [base a]) (pathTail Ch a U)) =
        otensor laws (oid laws [base a]) (ocomp laws (oadj laws (pathTail Ch a U)) (pathTail Ch a U)) := by
      rw [oadj_otensor laws _ _ (olin_oid _) hT.2.1, oadj_oid,
        otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oadj laws hT), ocomp_oid_right]
    have eR : ∀ {M : R.OMap ([R.dual (base a)] ++ W.wword (U.map Ch.ty)) ([R.dual (base a)] ++ W.wword (U.map Ch.ty))},
        R.OBimod laws M →
        ocomp laws (otensor laws (oid laws [base a]) M)
          (ocast R rfl (List.append_assoc [base a] [R.dual (base a)] (W.wword (U.map Ch.ty)))
            (otensor laws (Ch.chart a) (oid laws (W.wword (U.map Ch.ty))))) =
        ocomp laws (otensor laws (rd a) M)
          (ocast R rfl (List.append_assoc [base a] [R.dual (base a)] (W.wword (U.map Ch.ty)))
            (otensor laws (Ch.chart a) (oid laws (W.wword (U.map Ch.ty))))) := by
      intro M hM'
      conv_lhs => rw [← reader_chartTensor hC hrb snake hri a U]
      rw [ocomp_assoc, otensor_ocomp_obimod laws _ _ _ _ (hrb a) hM', ocomp_oid_left laws _ (hrb a).1,
        ocomp_oid_right]
    have eB : ocomp laws (oadj laws (ocast R rfl (List.append_assoc [base a] [R.dual (base a)] (W.wword (U.map Ch.ty)))
          (otensor laws (Ch.chart a) (oid laws (W.wword (U.map Ch.ty))))))
        (ocast R rfl (List.append_assoc [base a] [R.dual (base a)] (W.wword (U.map Ch.ty)))
          (otensor laws (Ch.chart a) (oid laws (W.wword (U.map Ch.ty))))) =
        otensor laws (ocut R (Ch.leftSupp a) (W.proj (Ch.ty a))) (oid laws (W.wword (U.map Ch.ty))) := by
      apply eq_of_heq
      refine (heq_ocomp rfl (List.append_assoc _ _ _).symm rfl
        (heq_oadj rfl (List.append_assoc _ _ _).symm (heq_ocast _ _ _)) (heq_ocast _ _ _)).trans ?_
      rw [oadj_otensor laws _ _ hch.2.2 (leftComm_oid laws _), oadj_oid,
        otensor_ocomp_obimod laws _ _ _ _ hch (obimod_oid laws _), ocomp_oid_right, hC.chart_adj_chart a]
    have hlive : W.reach rd a e ≠ none := by
      rw [hk']
      exact Option.some_ne_none _
    have hcore : ocut R e.1 (ocomp laws
        (oadj laws (ocomp laws (otensor laws (oid laws [base a]) (pathTail Ch a U))
          (ocast R rfl (List.append_assoc [base a] [R.dual (base a)] (W.wword (U.map Ch.ty)))
            (otensor laws (Ch.chart a) (oid laws (W.wword (U.map Ch.ty)))))))
        (ocomp laws (otensor laws (oid laws [base a]) (pathTail Ch a U))
          (ocast R rfl (List.append_assoc [base a] [R.dual (base a)] (W.wword (U.map Ch.ty)))
            (otensor laws (Ch.chart a) (oid laws (W.wword (U.map Ch.ty))))))) =
        ocut R e.1 (otensor laws (W.proj (Ch.ty a)) (W.projWord (U.map Ch.ty))) := by
      rw [oadj_ocomp, ← ocomp_assoc, ocomp_assoc laws (oadj laws (otensor laws (oid laws [base a]) (pathTail Ch a U))),
        eA, eR hM, ← ocomp_ocut_right laws e.2.1.1 _ _ hBa.1 hBa.2.1, ocut_ocomp, ← otensor_ocut_left laws e.2.1.1,
        (W.reach_some hk').2, otensor_rcut_left laws k'.2.1.1 _ _ hM.1, eM,
        ← otensor_rcut_left laws k'.2.1.1 _ _ h1P.1, ← (W.reach_some hk').2, otensor_ocut_left laws e.2.1.1,
        ← ocut_ocomp, ocomp_ocut_right laws e.2.1.1 _ _ hBa.1 hBa.2.1, ← eR h1P, chartTensor_proj hW hC a U,
        ocomp_assoc, eB, otensor_ocomp_obimod laws _ _ _ _ (hW.obimod_proj _) (obimod_oid laws _),
        ← ocut_ocomp, hW.proj_idem, ocomp_oid_left laws _ hPw.1, ← otensor_ocut_left laws e.2.1.1,
        ocut_ocut laws, hlsupp a e hlive, otensor_ocut_left laws e.2.1.1]
    apply eq_of_heq
    refine (heq_ocut e.1 (W.wword_cons _ _) (W.wword_cons _ _) (heq_ocomp (W.wword_cons _ _) (nflat_cons base a U)
      (W.wword_cons _ _) (heq_oadj (W.wword_cons _ _) (nflat_cons base a U) (heq_pathChart_cons Ch a U))
      (heq_pathChart_cons Ch a U))).trans ((heq_of_eq hcore).trans ?_)
    exact heq_ocut e.1 (W.wword_cons _ _).symm (W.wword_cons _ _).symm (W.heq_projWord_cons _ _).symm

omit hW hC in
/-- The readers of a word of pieces are self-adjoint when the readers of the pieces are. -/
theorem oadj_readerWord_of (hrb : ∀ a, R.OBimod laws (rd a)) (hra : ∀ a, oadj laws (rd a) = rd a) :
    ∀ U : List (Fin p), oadj laws (readerWord laws rd U) = readerWord laws rd U
  | [] => oadj_oid (laws := laws) []
  | a :: U => by
    show oadj laws (otensor laws (rd a) (readerWord laws rd U)) = otensor laws (rd a) (readerWord laws rd U)
    rw [oadj_otensor laws _ _ (hrb a).2.2 (obimod_readerWord_of laws hrb U).2.1, hra a, oadj_readerWord_of hrb hra U]

omit hW hC in
/-- The action of a state is left-linear. -/
theorem leftLinear_act (U : List (Fin p)) (x : R.OMap [] (W.wword (U.map Ch.ty))) : R.LeftLinear (W.act Ch U x) :=
  leftLinear_ocast _ _ (R.leftLinear_compNode laws (leftLinear_otensor laws _ _) _)

/-- **The action of a right-linear state is right-linear** (OE1 at the whole lifts). -/
theorem olin_act (U : List (Fin p)) {x : R.OMap [] (W.wword (U.map Ch.ty))}
    (hx : R.OLin laws x) : R.OLin laws (W.act Ch U x) :=
  olin_ocast _ _ (olin_ocomp (olin_otensor (olin_oid _) (olin_capWord _))
    (olin_ocast _ _ (olin_otensor (olin_ocomp (obimod_pathChart hW hC U).2.2 hx) (olin_oid _))))

/-- The action of a bimodule state is a bimodule map. -/
theorem obimod_act (U : List (Fin p)) {x : R.OMap [] (W.wword (U.map Ch.ty))} (hx : R.OBimod laws x) :
    R.OBimod laws (W.act Ch U x) :=
  obimod_ocast _ _ (obimod_ocomp (obimod_otensor (obimod_oid laws _) (obimod_capWord laws _))
    (obimod_ocast _ _ (obimod_otensor (obimod_ocomp (obimod_pathChart hW hC U) hx) (obimod_oid laws _))))

include snake in
/-- **Unbending the action of a right-linear state gives back the chart of the state.** -/
theorem unbendMap_act_of_olin (U : List (Fin p))
    {x : R.OMap [] (W.wword (U.map Ch.ty))} (hx : R.OLin laws x) :
    ocast R rfl (nflat_map base U) (unbendMap laws (U.map base) (W.act Ch U x)) = ocomp laws (W.pathChart Ch U) x := by
  have hP := obimod_pathChart hW hC U
  have hn : R.LeftLinear (ocast R rfl (nflat_map base U).symm (ocomp laws (W.pathChart Ch U) x)) ∧
      R.OLin laws (ocast R rfl (nflat_map base U).symm (ocomp laws (W.pathChart Ch U) x)) :=
    ⟨leftLinear_ocast _ _ (R.leftLinear_compNode laws hP.1 x), olin_ocast _ _ (olin_ocomp hP.2.2 hx)⟩
  apply eq_of_heq
  refine (heq_ocast _ _ _).trans (HEq.trans ?_ ((unbend_bend_right laws snake (U.map base) _ hn).trans
    (heq_ocast _ _ _)))
  unfold unbendMap act
  refine heq_ocomp rfl rfl (by simp) (heq_otensor rfl (by simp) rfl rfl ?_ HEq.rfl) HEq.rfl
  refine (heq_ocast _ _ _).trans (heq_ocomp rfl rfl rfl HEq.rfl ?_)
  refine (heq_ocast _ _ _).trans (HEq.trans ?_ (heq_ocast _ _ _).symm)
  exact heq_otensor rfl (nflat_map base U).symm rfl rfl (heq_ocast _ _ _).symm HEq.rfl

include snake in
/-- **Unbending the action of a state gives back the chart of the state.** -/
theorem unbendMap_act (U : List (Fin p)) {x : R.OMap [] (W.wword (U.map Ch.ty))} (hx : R.OBimod laws x) :
    ocast R rfl (nflat_map base U) (unbendMap laws (U.map base) (W.act Ch U x)) = ocomp laws (W.pathChart Ch U) x :=
  unbendMap_act_of_olin hW hC snake U hx.2.2

include snake in
/-- **The bend of the action of a state** is the adjoint chart on the chart of the state. -/
theorem bend_act (U : List (Fin p)) {x : R.OMap [] (W.wword (U.map Ch.ty))} (hx : R.OBimod laws x) :
    W.bend Ch U (W.act Ch U x) = ocomp laws (oadj laws (W.pathChart Ch U)) (ocomp laws (W.pathChart Ch U) x) := by
  unfold bend
  rw [unbendMap_act hW hC snake U hx]

include hrb snake in
/-- **`bend (act x)` is `x` at an atom from which the path is live.** -/
theorem bend_act_live (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
    (hlsupp : ∀ (a : Fin p) (e : W.Atom), W.reach rd a e ≠ none → R.prod e.1 (Ch.leftSupp a) = e.1)
    (U : List (Fin p)) {e k : W.Atom} (he : W.trm rd e U = some k)
    {x : R.OMap [] (W.wword (U.map Ch.ty))} (hx : W.NeutralMap (U := []) x) :
    ocut R e.1 (W.bend Ch U (W.act Ch U x)) = ocut R e.1 x := by
  have hpx : ocomp laws (W.projWord (U.map Ch.ty)) x = x := projWord_ocomp_of_neutral hW hx
  rw [bend_act hW hC snake U hx.1, ocomp_assoc, ocut_ocomp, pathChart_isom hW hC hrb snake hri hlsupp U e k he,
    ← ocut_ocomp, hpx]

include hrb snake in
/-- **`bend (act x)` vanishes at an atom from which the path fails.** -/
theorem bend_act_dead (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
    (hreach : ∀ (a : Fin p) (e : W.Atom), ocut R e.1 (rd a) ≠ 0 → W.reach rd a e ≠ none)
    (U : List (Fin p)) {e : W.Atom} (he : W.trm rd e U = none)
    {x : R.OMap [] (W.wword (U.map Ch.ty))} (hx : W.NeutralMap (U := []) x) :
    ocut R e.1 (W.bend Ch U (W.act Ch U x)) = 0 := by
  have hPa := obimod_oadj laws (obimod_pathChart hW hC U)
  rw [bend_act hW hC snake U hx.1, ← ocomp_ocut_right laws e.2.1.1 _ _ hPa.1 hPa.2.1, ocut_ocomp,
    pathChart_dead hW hC hrb snake hri hreach U e he, ocomp_zero_left, ocomp_zero_right]

/-- The action commutes with the cut by a central element. -/
theorem act_ocut (U : List (Fin p)) {z : R.Reg → L.K} (hz : R.IsCentral z) (x : R.OMap [] (W.wword (U.map Ch.ty))) :
    W.act Ch U (ocut R z x) = ocut R z (W.act Ch U x) := by
  have hP := obimod_pathChart hW hC U
  have hcap : R.OBimod laws (otensor laws (oid laws (U.map base)) (capWord laws (U.map base))) :=
    obimod_otensor (obimod_oid laws _) (obimod_capWord laws _)
  unfold act
  rw [ocomp_ocut_right laws hz _ _ hP.1 hP.2.1, otensor_ocut_left laws hz, ← ocut_ocast,
    ocomp_ocut_right laws hz _ _ hcap.1 hcap.2.1, ← ocut_ocast]

/-- The bend commutes with the cut by a central element. -/
theorem bend_ocut (U : List (Fin p)) {z : R.Reg → L.K} (hz : R.IsCentral z) (B : R.OMap (U.map base) (U.map base)) :
    W.bend Ch U (ocut R z B) = ocut R z (W.bend Ch U B) := by
  have hPa := obimod_oadj laws (obimod_pathChart hW hC U)
  unfold bend unbendMap
  rw [otensor_ocut_left laws hz, ← ocut_ocomp, ← ocut_ocast, ocomp_ocut_right laws hz _ _ hPa.1 hPa.2.1]

include hRd hrb snake in
/-- **Every bimodule endomorphism of the reader range of a path is an action**: under each central cut it is the action
of its bend there. -/
theorem act_bend_ocut (U : List (Fin p)) {z : R.Reg → L.K} (hz : R.IsCentral z) {B : R.OMap (U.map base) (U.map base)}
    (hB : R.OBimod laws B) (hBr : ocomp laws (readerWord laws rd U) (ocomp laws B (readerWord laws rd U)) = B) :
    W.act Ch U (ocut R z (W.bend Ch U B)) = ocut R z B := by
  rw [act_ocut hW hC U hz, act_bend hW hC hRd hrb snake U hB, hBr]

include hrb snake in
/-- **The action is injective at an atom from which the path is live.** -/
theorem act_inj (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
    (hlsupp : ∀ (a : Fin p) (e : W.Atom), W.reach rd a e ≠ none → R.prod e.1 (Ch.leftSupp a) = e.1)
    (U : List (Fin p)) {e k : W.Atom} (he : W.trm rd e U = some k)
    {x y : R.OMap [] (W.wword (U.map Ch.ty))} (hx : W.NeutralMap (U := []) x) (hy : W.NeutralMap (U := []) y)
    (h : ocut R e.1 (W.act Ch U x) = ocut R e.1 (W.act Ch U y)) : ocut R e.1 x = ocut R e.1 y := by
  rw [← bend_act_live hW hC hrb snake hri hlsupp U he hx, ← bend_act_live hW hC hrb snake hri hlsupp U he hy,
    ← bend_ocut hW hC U e.2.1.1, ← bend_ocut hW hC U e.2.1.1, h]

include hrb snake in
/-- The bend trace of the action of a state is the pairing of the chart of the unit with the chart of the state. -/
theorem bendTrace_act_eq (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a) (hra : ∀ a, oadj laws (rd a) = rd a)
    (U : List (Fin p)) {x : R.OMap [] (W.wword (U.map Ch.ty))} (hx : R.OBimod laws x) :
    bendTrace laws (U.map base) (W.act Ch U x) =
      ocomp laws (oadj laws (ocomp laws (W.pathChart Ch U) (W.unitWord (U.map Ch.ty))))
        (ocomp laws (W.pathChart Ch U) x) := by
  have eA : bendTrace laws (U.map base) (W.act Ch U x) =
      ocomp laws (oadj laws (ocast R rfl (nflat_map base U) (cupWord laws (U.map base))))
        (ocomp laws (W.pathChart Ch U) x) := by
    rw [bendTrace_eq_unbend, ← unbendMap_act hW hC snake U hx]
    apply eq_of_heq
    exact heq_ocomp rfl (nflat_map base U) rfl (heq_oadj rfl (nflat_map base U) (heq_ocast _ _ _).symm)
      (heq_ocast _ _ _).symm
  have eB : ocomp laws (W.pathChart Ch U) (W.unitWord (U.map Ch.ty)) =
      ocomp laws (ocast R (nflat_map base U) (nflat_map base U)
          (otensor laws (readerWord laws rd U) (oid laws (R.revDual (U.map base)))))
        (ocast R rfl (nflat_map base U) (cupWord laws (U.map base))) := by
    rw [pathChart_unit hW hC hrb U]
    unfold unbendMap
    rw [ocast_ocomp laws rfl (nflat_map base U) (nflat_map base U)]
  have eC : oadj laws (ocast R (nflat_map base U) (nflat_map base U)
      (otensor laws (readerWord laws rd U) (oid laws (R.revDual (U.map base))))) =
      ocast R (nflat_map base U) (nflat_map base U)
        (otensor laws (readerWord laws rd U) (oid laws (R.revDual (U.map base)))) := by
    rw [← ocast_oadj, oadj_otensor laws _ _ (obimod_readerWord_of laws hrb U).2.2 (leftComm_oid laws _), oadj_oid,
      oadj_readerWord_of hrb hra U]
  rw [eA, eB, oadj_ocomp, eC, ← ocomp_assoc,
    ocomp_assoc laws (ocast R (nflat_map base U) (nflat_map base U)
      (otensor laws (readerWord laws rd U) (oid laws (R.revDual (U.map base))))),
    readerWord_pathChart hW hC hrb snake hri U]

include hrb snake in
/-- **The trace of an action**: `tr^r_{Y_U}(act_U x) = u_U^* x` at an atom from which the path is live. -/
theorem bendTrace_act (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a) (hra : ∀ a, oadj laws (rd a) = rd a)
    (hlsupp : ∀ (a : Fin p) (e : W.Atom), W.reach rd a e ≠ none → R.prod e.1 (Ch.leftSupp a) = e.1)
    (U : List (Fin p)) {e k : W.Atom} (he : W.trm rd e U = some k)
    {x : R.OMap [] (W.wword (U.map Ch.ty))} (hx : W.NeutralMap (U := []) x) :
    ocut R e.1 (bendTrace laws (U.map base) (W.act Ch U x)) =
      ocut R e.1 (ocomp laws (oadj laws (W.unitWord (U.map Ch.ty))) x) := by
  have hua := obimod_oadj laws (obimod_unitWord hW (U.map Ch.ty))
  have hpx : ocomp laws (W.projWord (U.map Ch.ty)) x = x := projWord_ocomp_of_neutral hW hx
  rw [bendTrace_act_eq hW hC hrb snake hri hra U hx.1, oadj_ocomp, ← ocomp_assoc,
    ocomp_assoc laws (oadj laws (W.pathChart Ch U)), ← ocomp_ocut_right laws e.2.1.1 _ _ hua.1 hua.2.1, ocut_ocomp,
    pathChart_isom hW hC hrb snake hri hlsupp U e k he, ← ocut_ocomp, hpx,
    ocomp_ocut_right laws e.2.1.1 _ _ hua.1 hua.2.1]

include hrb snake in
/-- **The pairing of two actions**: `tr^r_{Y_U}((act_U x)^* act_U y) = x^* y` at an atom from which the path is live. -/
theorem bendTrace_act_adj (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
    (hlsupp : ∀ (a : Fin p) (e : W.Atom), W.reach rd a e ≠ none → R.prod e.1 (Ch.leftSupp a) = e.1)
    (U : List (Fin p)) {e k : W.Atom} (he : W.trm rd e U = some k)
    {x y : R.OMap [] (W.wword (U.map Ch.ty))} (hx : W.NeutralMap (U := []) x) (hy : W.NeutralMap (U := []) y) :
    ocut R e.1 (bendTrace laws (U.map base) (ocomp laws (oadj laws (W.act Ch U x)) (W.act Ch U y))) =
      ocut R e.1 (ocomp laws (oadj laws x) y) := by
  have hxa : R.OBimod laws (oadj laws x) := obimod_oadj laws hx.1
  have hpy : ocomp laws (W.projWord (U.map Ch.ty)) y = y := projWord_ocomp_of_neutral hW hy
  have eT : bendTrace laws (U.map base) (ocomp laws (oadj laws (W.act Ch U x)) (W.act Ch U y)) =
      ocomp laws (oadj laws (ocomp laws (W.pathChart Ch U) x)) (ocomp laws (W.pathChart Ch U) y) := by
    rw [bendTrace_oadj_ocomp laws _ _ _ (obimod_act hW hC U hx.1) (obimod_act hW hC U hy.1),
      ← unbendMap_act hW hC snake U hx.1, ← unbendMap_act hW hC snake U hy.1]
    apply eq_of_heq
    exact heq_ocomp rfl (nflat_map base U) rfl (heq_oadj rfl (nflat_map base U) (heq_ocast _ _ _).symm)
      (heq_ocast _ _ _).symm
  rw [eT, oadj_ocomp, ← ocomp_assoc, ocomp_assoc laws (oadj laws (W.pathChart Ch U)),
    ← ocomp_ocut_right laws e.2.1.1 _ _ hxa.1 hxa.2.1, ocut_ocomp, pathChart_isom hW hC hrb snake hri hlsupp U e k he,
    ← ocut_ocomp, hpy, ocomp_ocut_right laws e.2.1.1 _ _ hxa.1 hxa.2.1]

end Path

end WholeLifts

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
