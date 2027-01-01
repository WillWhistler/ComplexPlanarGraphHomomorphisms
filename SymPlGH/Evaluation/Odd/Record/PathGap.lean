module

public import SymPlGH.Evaluation.Odd.Record.PathSplit
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeReadingPieces
public import SymPlGH.Evaluation.Odd.Record.NestNeutral

@[expose] public section

attribute [local simp] Function.swap

/-!
# The gap equation

Lemma 15.24 (the endomorphism algebra of a word is the ordered product of the
transported letter algebras; the nested identifications respect the physical caps on the moving neutral range),
Lemma 15.17 (the projection rule; the transported algebra is the cut of the bundled vacuum factors
at the starting support), Lemma 15.23 (two trees joined by a unit at the common gap).

* The passage of a word of whole types through a physical word commutes with the range projection of the word, is
  isometric on its range and carries the bent states of the physical word across (`WholeLifts.passPhysWord_proj`,
  `WholeLifts.passPhysWord_isom_proj`, `WholeLifts.passPhysWord_bent_map`).
* The chart of a path behind the unit of a part of it, and behind a state passing the readers of the first part
  (`WholeLifts.pathChart_append_unit`, `WholeLifts.pathChart_append_transport`).
* **The gap equation** (`WholeLifts.act_placeMid`, `WholeLifts.act_gap`): a state of a middle word that passes the
  readers of `L` as a state `x`, placed between the units, acts on `L M R` as the action of `x` between the readers of
  `L` and of `R`.
* **The exterior gap law** (`WholeLifts.act_placeExt_comm`): the action of an exterior state with the unit on the
  middle word, after the readers of `L` and `R` around a state of the middle word that every word of whole types
  passes, is that map after the action of the exterior state.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open Matrix

namespace RecordDatum

namespace WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}

/-! ### The passage through a physical word on the range -/

section PhysWord

variable (hW : W.Laws)
include hW

/-- The passage through the first letter absorbs the range projection of the word on its input. -/
theorem passFirst_proj_in (U : List W.T) (c : Fin R.letters) (w0 : List (Fin R.letters)) :
    ocomp laws (ocast R (u' := W.wword U ++ (c :: w0)) (v' := [c] ++ (W.wword U ++ w0)) (by simp) (by simp)
        (otensor laws (W.passWord c U) (oid laws w0))) (otensor laws (W.projWord U) (oid laws (c :: w0))) =
      ocast R (u' := W.wword U ++ (c :: w0)) (v' := [c] ++ (W.wword U ++ w0)) (by simp) (by simp)
        (otensor laws (W.passWord c U) (oid laws w0)) := by
  have hπ := obimod_projWord hW U
  apply eq_of_heq
  have hX : HEq (otensor laws (W.projWord U) (oid laws (c :: w0)))
      (otensor laws (otensor laws (W.projWord U) (oid laws [c])) (oid laws w0)) := by
    refine HEq.trans ?_ (heq_otensor_assoc _ _ _).symm
    exact heq_otensor rfl rfl rfl rfl HEq.rfl (heq_of_eq (otensor_oid_oid laws [c] w0)).symm
  refine (heq_ocomp (by simp) (by simp) (by simp) (heq_ocast _ _ _) hX).trans ?_
  rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_otensor hπ (obimod_oid laws _)) (obimod_oid laws _),
    passWord_in hW c U, ocomp_oid_right]
  exact (heq_ocast _ _ _).symm

/-- The passage through the first letter lands in the range projection of the word. -/
theorem passFirst_proj_out (U : List W.T) (c : Fin R.letters) (w0 : List (Fin R.letters)) :
    ocomp laws (otensor laws (oid laws [c]) (otensor laws (W.projWord U) (oid laws w0)))
        (ocast R (u' := W.wword U ++ (c :: w0)) (v' := [c] ++ (W.wword U ++ w0)) (by simp) (by simp)
          (otensor laws (W.passWord c U) (oid laws w0))) =
      ocast R (u' := W.wword U ++ (c :: w0)) (v' := [c] ++ (W.wword U ++ w0)) (by simp) (by simp)
        (otensor laws (W.passWord c U) (oid laws w0)) := by
  have hq := obimod_passWord hW c U
  apply eq_of_heq
  refine (heq_ocomp (by simp) (by simp) (by simp) (heq_otensor_assoc _ _ _).symm (heq_ocast _ _ _)).trans ?_
  rw [otensor_ocomp_obimod laws _ _ _ _ hq (obimod_oid laws _), passWord_out hW c U, ocomp_oid_right]
  exact (heq_ocast _ _ _).symm

/-- **The passage through a physical word commutes with the range projection of the word.** -/
theorem passPhysWord_proj (U : List W.T) : ∀ w : List (Fin R.letters),
    ocomp laws (W.passPhysWord U w) (otensor laws (W.projWord U) (oid laws w)) =
      ocomp laws (otensor laws (oid laws w) (W.projWord U)) (W.passPhysWord U w)
  | [] => by
    have hπ := obimod_projWord hW U
    apply eq_of_heq
    refine (heq_ocomp (by simp) (by simp) (by simp) (heq_ocast _ _ _)
      ((heq_of_eq (otensor_oid_nil laws _ hπ.1)).trans (heq_ocast _ _ _))).trans ?_
    refine (heq_of_eq (ocomp_oid_left laws _ hπ.1)).trans ?_
    refine HEq.symm ((heq_ocomp (by simp) (by simp) (by simp) (heq_of_eq (oid_nil_otensor laws _ hπ.1))
      (heq_ocast _ _ _)).trans ?_)
    exact heq_of_eq (ocomp_oid_right laws _)
  | c :: w0 => by
    have ih := passPhysWord_proj U w0
    have hπ := obimod_projWord hW U
    have hp0 := obimod_passPhysWord hW U w0
    have eA : ocomp laws (otensor laws (oid laws (c :: w0)) (W.projWord U))
          (otensor laws (oid laws [c]) (W.passPhysWord U w0) :
            R.OMap ([c] ++ (W.wword U ++ w0)) ([c] ++ (w0 ++ W.wword U))) =
        ocomp laws (otensor laws (oid laws [c]) (W.passPhysWord U w0))
          (otensor laws (oid laws [c]) (otensor laws (W.projWord U) (oid laws w0))) := by
      apply eq_of_heq
      refine (heq_ocomp rfl rfl rfl ((heq_otensor rfl rfl rfl rfl (heq_of_eq (otensor_oid_oid laws [c] w0)).symm
        HEq.rfl).trans (heq_otensor_assoc _ _ _)) HEq.rfl).trans ?_
      rw [← otensor_oid_ocomp _ _ _ (obimod_otensor (obimod_oid laws _) hπ), ← ih, otensor_oid_ocomp _ _ _ hp0]
    apply eq_of_heq
    refine (heq_ocomp rfl rfl rfl (W.heq_passPhysWord_cons U c w0) HEq.rfl).trans ?_
    rw [← ocomp_assoc, passFirst_proj_in hW]
    refine (W.heq_passPhysWord_cons U c w0).symm.trans ?_
    refine HEq.symm ((heq_ocomp rfl rfl rfl HEq.rfl (W.heq_passPhysWord_cons U c w0)).trans ?_)
    rw [ocomp_assoc, eA, ← ocomp_assoc, passFirst_proj_out hW]
    exact (W.heq_passPhysWord_cons U c w0).symm

/-- **The passage through a physical word is isometric on the range of the word.** -/
theorem passPhysWord_isom_proj (U : List W.T) : ∀ w : List (Fin R.letters),
    ocomp laws (oadj laws (W.passPhysWord U w))
        (ocomp laws (W.passPhysWord U w) (otensor laws (W.projWord U) (oid laws w))) =
      otensor laws (W.projWord U) (oid laws w)
  | [] => by
    have hπ := obimod_projWord hW U
    apply eq_of_heq
    have hpp : HEq (W.passPhysWord U []) (oid laws (W.wword U)) := heq_ocast _ _ _
    have hX : HEq (otensor laws (W.projWord U) (oid laws [])) (W.projWord U) :=
      (heq_of_eq (otensor_oid_nil laws _ hπ.1)).trans (heq_ocast _ _ _)
    refine (heq_ocomp (by simp) (by simp) (by simp)
      ((heq_oadj (by simp) (by simp) hpp).trans (heq_of_eq (oadj_oid _)))
      (heq_ocomp (by simp) (by simp) (by simp) hpp hX)).trans ?_
    rw [ocomp_oid_left laws _ hπ.1, ocomp_oid_left laws _ hπ.1]
    exact hX.symm
  | c :: w0 => by
    have ih := passPhysWord_isom_proj U w0
    have hq := obimod_passWord hW c U
    have hp0 := obimod_passPhysWord hW U w0
    -- the passage on the range is the passage
    have hP : HEq (ocomp laws (W.passPhysWord U (c :: w0)) (otensor laws (W.projWord U) (oid laws (c :: w0))))
        (W.passPhysWord U (c :: w0)) := by
      refine (heq_ocomp rfl rfl rfl (W.heq_passPhysWord_cons U c w0) HEq.rfl).trans ?_
      rw [← ocomp_assoc, passFirst_proj_in hW]
      exact (W.heq_passPhysWord_cons U c w0).symm
    -- the inner passage on the range of the first letter
    have eM : ocomp laws (ocomp laws (oadj laws (otensor laws (oid laws [c]) (W.passPhysWord U w0)))
          (otensor laws (oid laws [c]) (W.passPhysWord U w0)))
          (ocast R (u' := W.wword U ++ (c :: w0)) (v' := [c] ++ (W.wword U ++ w0)) (by simp) (by simp)
            (otensor laws (W.passWord c U) (oid laws w0))) =
        ocast R (u' := W.wword U ++ (c :: w0)) (v' := [c] ++ (W.wword U ++ w0)) (by simp) (by simp)
          (otensor laws (W.passWord c U) (oid laws w0)) := by
      rw [oadj_otensor laws _ _ (olin_oid _) hp0.2.1, oadj_oid,
        otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oadj laws hp0), ocomp_oid_right]
      conv_lhs => rw [← passFirst_proj_out hW U c w0]
      rw [ocomp_assoc, otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _)
        (obimod_ocomp (obimod_oadj laws hp0) hp0), ocomp_oid_right, ← ocomp_assoc, ih, passFirst_proj_out hW]
    have eT : ocomp laws (oadj laws (ocast R (u' := W.wword U ++ (c :: w0)) (v' := [c] ++ (W.wword U ++ w0))
          (by simp) (by simp) (otensor laws (W.passWord c U) (oid laws w0))))
          (ocast R (u' := W.wword U ++ (c :: w0)) (v' := [c] ++ (W.wword U ++ w0)) (by simp) (by simp)
            (otensor laws (W.passWord c U) (oid laws w0))) =
        ocast R (by simp) (by simp) (otensor laws (otensor laws (W.projWord U) (oid laws [c])) (oid laws w0)) := by
      apply eq_of_heq
      refine (heq_ocomp (by simp) (by simp) (by simp) (heq_oadj (by simp) (by simp) (heq_ocast _ _ _))
        (heq_ocast _ _ _)).trans ?_
      rw [oadj_otensor laws _ _ hq.2.2 (leftComm_oid laws _), oadj_oid,
        otensor_ocomp_obimod laws _ _ _ _ hq (obimod_oid laws _), passWord_isom hW c U, ocomp_oid_right]
      exact (heq_ocast _ _ _).symm
    apply eq_of_heq
    refine (heq_ocomp rfl rfl rfl (heq_oadj rfl rfl HEq.rfl) hP).trans ?_
    refine (heq_ocomp rfl (by simp) rfl (heq_oadj rfl (by simp) (W.heq_passPhysWord_cons U c w0))
      (W.heq_passPhysWord_cons U c w0)).trans ?_
    rw [oadj_ocomp, ← ocomp_assoc, ocomp_assoc laws (oadj laws (otensor laws (oid laws [c]) (W.passPhysWord U w0))),
      eM, eT]
    refine (heq_ocast _ _ _).trans ?_
    refine (heq_otensor_assoc _ _ _).trans ?_
    exact heq_otensor rfl rfl rfl rfl HEq.rfl (heq_of_eq (otensor_oid_oid laws [c] w0))

/-- **The unit of a word of whole types passes back through a physical word.** -/
theorem passPhysWord_unit (U : List W.T) : ∀ w : List (Fin R.letters),
    HEq (ocomp laws (oadj laws (W.passPhysWord U w)) (otensor laws (oid laws w) (W.unitWord U)))
      (otensor laws (W.unitWord U) (oid laws w))
  | [] => by
    have hu := obimod_unitWord hW U
    refine (heq_ocomp (by simp) (by simp) (by simp) ((heq_oadj (by simp) (by simp) (heq_ocast _ _ _)).trans
      (heq_of_eq (oadj_oid _))) (heq_of_eq (oid_nil_otensor laws _ hu.1))).trans ?_
    refine (heq_of_eq (ocomp_oid_left laws (W.unitWord U) hu.1)).trans ?_
    exact ((heq_of_eq (otensor_oid_nil laws _ hu.1)).trans (heq_ocast _ _ _)).symm
  | c :: w0 => by
    have ih := passPhysWord_unit U w0
    have hu := obimod_unitWord hW U
    have hq := obimod_passWord hW c U
    have hp0 := obimod_passPhysWord hW U w0
    -- the inner passage carries the unit
    have e1 : HEq (ocomp laws (oadj laws (otensor laws (oid laws [c]) (W.passPhysWord U w0)))
          (otensor laws (oid laws [c]) (otensor laws (oid laws w0) (W.unitWord U))))
        (otensor laws (oid laws [c]) (otensor laws (W.unitWord U) (oid laws w0))) := by
      rw [oadj_otensor laws _ _ (olin_oid _) hp0.2.1, oadj_oid,
        otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oadj laws hp0), ocomp_oid_right]
      exact heq_otensor rfl rfl (by simp) rfl HEq.rfl ih
    -- the passage through the first letter carries the unit
    have e2 : HEq (ocomp laws (oadj laws (ocast R (u' := W.wword U ++ (c :: w0)) (v' := [c] ++ (W.wword U ++ w0))
          (by simp) (by simp) (otensor laws (W.passWord c U) (oid laws w0))))
          (otensor laws (oid laws [c]) (otensor laws (W.unitWord U) (oid laws w0))))
        (otensor laws (W.unitWord U) (oid laws (c :: w0))) := by
      refine (heq_ocomp (by simp) (by simp) (by simp) (heq_oadj (by simp) (by simp) (heq_ocast _ _ _))
        (heq_otensor_assoc _ _ _).symm).trans ?_
      rw [oadj_otensor laws _ _ hq.2.2 (leftComm_oid laws _), oadj_oid,
        otensor_ocomp_obimod laws _ _ _ _ (obimod_otensor (obimod_oid laws _) hu) (obimod_oid laws _),
        oadj_passWord_unit hW c U, ocomp_oid_right]
      refine (heq_otensor_assoc _ _ _).trans ?_
      exact heq_otensor rfl rfl rfl rfl HEq.rfl (heq_of_eq (otensor_oid_oid laws [c] w0))
    refine (heq_ocomp rfl rfl rfl (heq_oadj rfl rfl (W.heq_passPhysWord_cons U c w0))
      ((heq_otensor rfl rfl rfl rfl (heq_of_eq (otensor_oid_oid laws [c] w0)).symm HEq.rfl).trans
        (heq_otensor_assoc _ _ _))).trans ?_
    rw [oadj_ocomp, ← ocomp_assoc]
    exact (heq_ocomp (by simp) rfl rfl HEq.rfl e1).trans e2

/-- **The passage of the empty word through the readers of a path is the reader word.** -/
theorem heq_rpassWord_nil {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base}
    (hrb : ∀ a, R.OBimod laws (rd a)) (L : List (Fin p)) : HEq (W.rpassWord rd L []) (readerWord laws rd L) := by
  rw [rpassWord_eq hW hrb L []]
  have hRd := obimod_readerWord_of laws hrb L
  refine (heq_ocomp (by simp [wword]) (by simp [wword]) (by simp [wword])
    ((heq_otensor rfl rfl (by simp [wword]) (by simp [wword]) HEq.rfl (heq_oid (by simp [wword]))).trans
      ((heq_of_eq (otensor_oid_nil laws _ hRd.1)).trans (heq_ocast _ _ _)))
    (heq_passPhysWord_nil (L.map base))).trans ?_
  exact heq_of_eq (ocomp_oid_right laws _)

/-- **The readers of a path pass the passage of a word of whole types through the letters of the path.** -/
theorem passPhysWord_readerWord {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base}
    (hR : W.ReaderLaws rd) (hrb : ∀ a, R.OBimod laws (rd a)) (U : List W.T) : ∀ Lw : List (Fin p),
    ocomp laws (W.passPhysWord U (Lw.map base)) (otensor laws (oid laws (W.wword U)) (readerWord laws rd Lw)) =
      ocomp laws (otensor laws (readerWord laws rd Lw) (oid laws (W.wword U))) (W.passPhysWord U (Lw.map base))
  | [] => by
    show ocomp laws (W.passPhysWord U []) (otensor laws (oid laws (W.wword U)) (oid laws [])) =
      ocomp laws (otensor laws (oid laws []) (oid laws (W.wword U))) (W.passPhysWord U [])
    rw [otensor_oid_oid, otensor_oid_oid, ocomp_oid_right, ocomp_oid_left laws _ (obimod_passPhysWord hW U []).1]
  | a :: L' => by
    have ih := passPhysWord_readerWord hR hrb U L'
    have hq := obimod_passWord hW (base a) U
    have hp0 := obimod_passPhysWord hW U (L'.map base)
    have hR' := obimod_readerWord_of laws hrb L'
    -- the passage through the first letter carries the readers
    have eC : ocomp laws (ocast R (u' := W.wword U ++ (base a :: L'.map base))
          (v' := [base a] ++ (W.wword U ++ L'.map base)) (by simp) (by simp)
          (otensor laws (W.passWord (base a) U) (oid laws (L'.map base))))
          (otensor laws (oid laws (W.wword U)) (otensor laws (rd a) (readerWord laws rd L'))) =
        ocomp laws (otensor laws (rd a) (otensor laws (oid laws (W.wword U)) (readerWord laws rd L')))
          (ocast R (u' := W.wword U ++ (base a :: L'.map base)) (v' := [base a] ++ (W.wword U ++ L'.map base))
            (by simp) (by simp) (otensor laws (W.passWord (base a) U) (oid laws (L'.map base)))) := by
      apply eq_of_heq
      refine (heq_ocomp (by simp) (by simp) (by simp) (heq_ocast _ _ _) (heq_otensor_assoc _ _ _).symm).trans ?_
      refine HEq.trans ?_ (heq_ocomp (by simp) (by simp) (by simp) (heq_otensor_assoc _ _ _).symm
        (heq_ocast _ _ _)).symm
      rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_otensor (obimod_oid laws _) (hrb a)) (obimod_oid laws _),
        passWord_reader hW hR hrb a U, ocomp_oid_left laws _ hR'.1,
        otensor_ocomp_obimod laws _ _ _ _ hq hR', ocomp_oid_right]
    have eA : ocomp laws (otensor laws (oid laws [base a]) (W.passPhysWord U (L'.map base)))
          (otensor laws (rd a) (otensor laws (oid laws (W.wword U)) (readerWord laws rd L'))) =
        ocomp laws (otensor laws (rd a) (otensor laws (readerWord laws rd L') (oid laws (W.wword U))))
          (otensor laws (oid laws [base a]) (W.passPhysWord U (L'.map base))) := by
      rw [otensor_ocomp_obimod laws _ _ _ _ (hrb a) hp0, ocomp_oid_left laws _ (hrb a).1, ih,
        otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_otensor hR' (obimod_oid laws _)),
        ocomp_oid_right]
    apply eq_of_heq
    refine (heq_ocomp rfl rfl rfl (W.heq_passPhysWord_cons U (base a) (L'.map base)) HEq.rfl).trans ?_
    show HEq (ocomp laws (ocomp laws (otensor laws (oid laws [base a]) (W.passPhysWord U (L'.map base)))
        (ocast R (u' := W.wword U ++ (base a :: L'.map base)) (v' := [base a] ++ (W.wword U ++ L'.map base))
          (by simp) (by simp) (otensor laws (W.passWord (base a) U) (oid laws (L'.map base)))))
        (otensor laws (oid laws (W.wword U)) (otensor laws (rd a) (readerWord laws rd L')))) _
    rw [← ocomp_assoc, eC, ocomp_assoc, eA, ← ocomp_assoc]
    exact heq_ocomp rfl rfl (by simp) (heq_otensor_assoc _ _ _).symm
      (W.heq_passPhysWord_cons U (base a) (L'.map base)).symm

/-- The cup of a letter passes the passage of a word of whole types on the range of the word. -/
theorem passPhysWord_ocup (U : List W.T) (c : Fin R.letters) :
    HEq (ocomp laws (W.passPhysWord U [c, R.dual c]) (otensor laws (W.projWord U) (ocup laws c)))
      (otensor laws (ocup laws c) (W.projWord U)) := by
  have hπ := obimod_projWord hW U
  have e : otensor laws (W.projWord U) (ocup laws c) =
      ocomp laws (otensor laws (oid laws (W.wword U)) (ocup laws c)) (otensor laws (W.projWord U) (oid laws [])) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ hπ (obimod_ocup laws c), ocomp_oid_left laws _ hπ.1, ocomp_oid_right]
  rw [e, ocomp_assoc, passPhysWord_cup hW U c]
  refine (heq_ocomp (by simp) (by simp) rfl (heq_ocast _ _ _)
    ((heq_of_eq (otensor_oid_nil laws _ hπ.1)).trans (heq_ocast _ _ _))).trans ?_
  have h := otensor_ocomp_obimod laws (ocup laws c) (W.projWord U) (oid laws []) (W.projWord U) (obimod_oid laws [])
    hπ
  rw [oid_nil_otensor laws _ hπ.1, ocomp_oid_right, projWord_idem hW] at h
  exact heq_of_eq h

/-- **The nested cup of a physical word passes the passage of a word of whole types**, on the range of the word. -/
theorem passPhysWord_cupWord (U : List W.T) : ∀ w : List (Fin R.letters),
    HEq (ocomp laws (W.passPhysWord U (w ++ R.revDual w)) (otensor laws (W.projWord U) (cupWord laws w)))
      (otensor laws (cupWord laws w) (W.projWord U))
  | [] => by
    have hπ := obimod_projWord hW U
    show HEq (ocomp laws (W.passPhysWord U []) (otensor laws (W.projWord U) (oid laws [])))
      (otensor laws (oid laws []) (W.projWord U))
    refine (heq_ocomp (by simp) (by simp) (by simp) (heq_ocast _ _ _)
      ((heq_of_eq (otensor_oid_nil laws _ hπ.1)).trans (heq_ocast _ _ _))).trans ?_
    refine (heq_of_eq (ocomp_oid_left laws _ hπ.1)).trans ?_
    exact (heq_of_eq (oid_nil_otensor laws _ hπ.1)).symm
  | c :: w0 => by
    have ih := passPhysWord_cupWord U w0
    have hπ := obimod_projWord hW U
    have hcX := obimod_cupWord laws w0
    have hZ : R.OBimod laws (otensor laws (cupWord laws w0) (oid laws [R.dual c])) :=
      obimod_otensor hcX (obimod_oid laws _)
    have hG : R.OBimod laws (otensor laws (oid laws [c]) (otensor laws (cupWord laws w0) (oid laws [R.dual c]))) :=
      obimod_otensor (obimod_oid laws _) hZ
    have hqc := obimod_passWord hW c U
    have hqd := obimod_passWord hW (R.dual c) U
    have hpX := obimod_passPhysWord hW U (w0 ++ R.revDual w0)
    have hpd := obimod_passPhysWord hW U [R.dual c]
    have hpY := obimod_passPhysWord hW U ((w0 ++ R.revDual w0) ++ [R.dual c])
    -- the word and the nested cup of `c :: w0`
    have hword : (c :: w0) ++ R.revDual (c :: w0) = c :: ((w0 ++ R.revDual w0) ++ [R.dual c]) := by
      simp [revDual_cons]
    refine (heq_ocomp rfl (by simp [revDual_cons]) (by simp [revDual_cons])
      (congr_arg_heq (W.passPhysWord U) hword)
      (heq_otensor rfl rfl rfl (by simp [revDual_cons]) HEq.rfl (heq_ocast _ _ _))).trans
      (HEq.trans ?_ (heq_otensor rfl (by simp [revDual_cons]) rfl rfl (heq_ocast _ _ _) HEq.rfl).symm)
    have hK : otensor laws (W.projWord U) (ocomp laws (otensor laws (oid laws [c])
          (otensor laws (cupWord laws w0) (oid laws [R.dual c]))) (ocup laws c)) =
        ocomp laws (otensor laws (oid laws (W.wword U)) (otensor laws (oid laws [c])
          (otensor laws (cupWord laws w0) (oid laws [R.dual c])))) (otensor laws (W.projWord U) (ocup laws c)) := by
      rw [otensor_ocomp_obimod laws _ _ _ _ hπ hG, ocomp_oid_left laws _ hπ.1]
    rw [hK]
    refine (heq_ocomp rfl rfl (by simp) (W.heq_passPhysWord_cons U c ((w0 ++ R.revDual w0) ++ [R.dual c]))
      HEq.rfl).trans ?_
    rw [ocomp_assoc_mid]
    -- the passage through `c` and the inner cup
    have eE : ocomp laws (ocast R (u' := W.wword U ++ (c :: ((w0 ++ R.revDual w0) ++ [R.dual c])))
          (v' := [c] ++ (W.wword U ++ ((w0 ++ R.revDual w0) ++ [R.dual c]))) (by simp) (by simp)
          (otensor laws (W.passWord c U) (oid laws ((w0 ++ R.revDual w0) ++ [R.dual c]))))
          (otensor laws (oid laws (W.wword U)) (otensor laws (oid laws [c])
            (otensor laws (cupWord laws w0) (oid laws [R.dual c])))) =
        ocomp laws (otensor laws (oid laws [c]) (otensor laws (oid laws (W.wword U))
            (otensor laws (cupWord laws w0) (oid laws [R.dual c]))))
          (ocast R (u' := W.wword U ++ [c, R.dual c]) (v' := [c] ++ (W.wword U ++ [R.dual c])) (by simp) (by simp)
            (otensor laws (W.passWord c U) (oid laws [R.dual c]))) := by
      apply eq_of_heq
      refine HEq.trans (b := otensor laws (W.passWord c U) (otensor laws (cupWord laws w0) (oid laws [R.dual c])))
        ?_ ?_
      · refine (heq_ocomp (by simp) (by simp) (by simp) (heq_ocast _ _ _)
          ((heq_otensor_assoc _ _ _).symm.trans (heq_otensor rfl rfl rfl rfl
            (heq_of_eq (otensor_oid_oid laws _ [c])) HEq.rfl))).trans ?_
        rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _), ocomp_oid_right,
          ocomp_oid_left laws _ hZ.1]
      · refine HEq.symm ((heq_ocomp (by simp) (by simp) (by simp)
          ((heq_otensor_assoc _ _ _).symm.trans (heq_otensor rfl rfl rfl rfl
            (heq_of_eq (otensor_oid_oid laws [c] _)) HEq.rfl)) (heq_ocast _ _ _)).trans ?_)
        rw [otensor_ocomp_obimod laws _ _ _ _ hqc hZ, ocomp_oid_left laws _ hqc.1]
        exact heq_otensor rfl rfl rfl rfl HEq.rfl (heq_of_eq (ocomp_oid_right laws _))
    rw [eE, ← passFirst_proj_out hW U c [R.dual c]]
    simp only [ocomp_assoc]
    rw [← otensor_oid_ocomp _ _ _ hpY, ← otensor_oid_ocomp _ _ _
      (obimod_ocomp hpY (obimod_otensor (obimod_oid laws _) hZ))]
    -- the inner passage through the nested cup and the dual letter
    have hM : HEq (ocomp laws (ocomp laws (W.passPhysWord U ((w0 ++ R.revDual w0) ++ [R.dual c]))
          (otensor laws (oid laws (W.wword U)) (otensor laws (cupWord laws w0) (oid laws [R.dual c]))))
          (otensor laws (W.projWord U) (oid laws [R.dual c])))
        (otensor laws (cupWord laws w0) (W.passWord (R.dual c) U)) := by
      have e1 : ocomp laws (otensor laws (oid laws (W.wword U)) (otensor laws (cupWord laws w0)
          (oid laws [R.dual c]))) (otensor laws (W.projWord U) (oid laws [R.dual c])) =
          otensor laws (W.projWord U) (ocomp laws (otensor laws (cupWord laws w0) (oid laws [R.dual c]))
            (oid laws [R.dual c])) := by
        rw [otensor_ocomp_obimod laws _ _ _ _ hπ hZ, ocomp_oid_left laws _ hπ.1]
      rw [← ocomp_assoc, e1]
      have hT : HEq (otensor laws (W.projWord U) (ocomp laws (otensor laws (cupWord laws w0) (oid laws [R.dual c]))
          (oid laws [R.dual c])))
          (otensor laws (otensor laws (W.projWord U) (cupWord laws w0)) (oid laws [R.dual c])) :=
        (heq_otensor rfl rfl rfl rfl HEq.rfl (heq_of_eq (ocomp_oid_right laws _))).trans
          (heq_otensor_assoc _ _ _).symm
      refine (heq_ocomp (by simp) (by simp) (by simp)
        (heq_passPhysWord_append hW U (w0 ++ R.revDual w0) [R.dual c]) hT).trans ?_
      rw [← ocomp_assoc, ocomp_ocast_rfl_left, ← otensor_ocomp_oid _ _ _ (obimod_otensor hπ hcX)]
      have hI : HEq (ocast R rfl (List.append_assoc (w0 ++ R.revDual w0) (W.wword U) [R.dual c])
          (otensor laws (ocomp laws (W.passPhysWord U (w0 ++ R.revDual w0)) (otensor laws (W.projWord U)
            (cupWord laws w0))) (oid laws [R.dual c])))
          (otensor laws (cupWord laws w0) (otensor laws (W.projWord U) (oid laws [R.dual c]))) :=
        (heq_ocast _ _ _).trans ((heq_otensor (by simp) (by simp) rfl rfl ih HEq.rfl).trans
          (heq_otensor_assoc _ _ _))
      refine (heq_ocomp (by simp) (by simp) rfl HEq.rfl hI).trans ?_
      rw [otensor_ocomp_obimod laws _ _ _ _ hcX hpd, ocomp_oid_left laws _ hcX.1]
      refine heq_otensor rfl rfl rfl rfl HEq.rfl ?_
      refine (heq_ocomp rfl rfl rfl (heq_passPhysWord_single hW U (R.dual c)) HEq.rfl).trans ?_
      rw [passWord_in hW (R.dual c) U]
    -- the gap: the inner passage, then the passage through the letter and its dual around its cup
    refine (heq_ocomp rfl rfl (by simp) (heq_ocomp rfl rfl (by simp)
      (heq_otensor rfl rfl (by simp) (by simp) HEq.rfl hM) HEq.rfl) HEq.rfl).trans ?_
    have eD' : otensor laws (cupWord laws w0) (W.passWord (R.dual c) U) =
        ocomp laws (otensor laws (cupWord laws w0) (oid laws ([R.dual c] ++ W.wword U))) (W.passWord (R.dual c) U) := by
      have h := otensor_ocomp_obimod laws (cupWord laws w0) (oid laws ([R.dual c] ++ W.wword U)) (oid laws [])
        (W.passWord (R.dual c) U) (obimod_oid laws []) (obimod_oid laws _)
      rw [oid_nil_otensor laws _ hqd.1, ocomp_oid_right, ocomp_oid_left laws _ hqd.1] at h
      exact h.symm
    rw [eD', otensor_oid_ocomp _ _ _ (obimod_otensor hcX (obimod_oid laws _)), ← ocomp_assoc, ← ocomp_assoc,
      ocomp_assoc laws (otensor laws (oid laws [c]) (W.passWord (R.dual c) U))]
    refine (heq_ocomp (by simp) (by simp) rfl HEq.rfl
      ((heq_ocomp rfl rfl (by simp) (heq_passPhysWord_two hW U c (R.dual c)).symm HEq.rfl).trans
        (passPhysWord_ocup hW U c))).trans ?_
    have hA : HEq (otensor laws (oid laws [c]) (otensor laws (cupWord laws w0) (oid laws ([R.dual c] ++ W.wword U))))
        (otensor laws (otensor laws (oid laws [c]) (otensor laws (cupWord laws w0) (oid laws [R.dual c])))
          (oid laws (W.wword U))) :=
      (heq_otensor rfl rfl (by simp) (by simp) HEq.rfl
        ((heq_otensor rfl rfl rfl rfl HEq.rfl (heq_of_eq (otensor_oid_oid laws [R.dual c] (W.wword U))).symm).trans
          (heq_otensor_assoc _ _ _).symm)).trans (heq_otensor_assoc _ _ _).symm
    refine (heq_ocomp rfl (by simp) (by simp) hA HEq.rfl).trans ?_
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_ocup laws c) (obimod_oid laws _), ocomp_oid_left laws _ hπ.1]

/-- **The inverse passage back through the dual of a physical word, after its nested cup, is the passage through the
word before it**, on a map into the range of a word of whole types. -/
theorem passPhysWord_bent_map (U : List W.T) (w : List (Fin R.letters)) {V : List (Fin R.letters)}
    {y : R.OMap V (W.wword U)} (hy : R.OBimod laws y) (hyπ : ocomp laws (W.projWord U) y = y) :
    HEq (ocomp laws (otensor laws (oid laws w) (oadj laws (W.passPhysWord U (R.revDual w))))
        (ocast R rfl (List.append_assoc w (R.revDual w) (W.wword U)) (otensor laws (cupWord laws w) y)))
      (ocomp laws (otensor laws (ocomp laws (W.passPhysWord U w) (otensor laws y (oid laws w)))
        (oid laws (R.revDual w))) (ocast R (List.append_nil V) (List.append_assoc V w (R.revDual w)).symm
          (otensor laws (oid laws V) (cupWord laws w)))) := by
  have hπ := obimod_projWord hW U
  have hcup := obimod_cupWord laws w
  have hpw := obimod_passPhysWord hW U w
  have hpr := obimod_passPhysWord hW U (R.revDual w)
  -- the nested cup passes the passage on the map
  have ha : HEq (ocomp laws (W.passPhysWord U (w ++ R.revDual w)) (otensor laws y (cupWord laws w)))
      (otensor laws (cupWord laws w) y) := by
    have e1 : otensor laws y (cupWord laws w) =
        ocomp laws (otensor laws (W.projWord U) (cupWord laws w)) (otensor laws y (oid laws [])) := by
      rw [otensor_ocomp_obimod laws _ _ _ _ hy hcup, hyπ, ocomp_oid_right]
    have e2 : otensor laws (cupWord laws w) y =
        ocomp laws (otensor laws (cupWord laws w) (W.projWord U)) (otensor laws (oid laws []) y) := by
      rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws []) hπ, ocomp_oid_right, hyπ]
    rw [e1, e2, ocomp_assoc]
    exact heq_ocomp (by simp) (by simp) rfl (passPhysWord_cupWord hW U w)
      ((heq_of_eq (otensor_oid_nil laws _ hy.1)).trans
        ((heq_ocast _ _ _).trans (heq_of_eq (oid_nil_otensor laws _ hy.1)).symm))
  -- the map beside the cup
  have hyc : HEq (ocast R rfl (List.append_assoc (W.wword U) w (R.revDual w)).symm (otensor laws y (cupWord laws w)))
      (ocomp laws (otensor laws (otensor laws y (oid laws w)) (oid laws (R.revDual w)))
        (ocast R (List.append_nil V) (List.append_assoc V w (R.revDual w)).symm
          (otensor laws (oid laws V) (cupWord laws w)))) := by
    refine (heq_ocast _ _ _).trans ?_
    have e : ocomp laws (otensor laws y (oid laws (w ++ R.revDual w))) (otensor laws (oid laws V) (cupWord laws w)) =
        otensor laws y (cupWord laws w) := by
      rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws V) (obimod_oid laws _), ocomp_oid_right,
        ocomp_oid_left laws _ hcup.1]
    refine (heq_of_eq e).symm.trans ?_
    refine heq_ocomp (List.append_nil V) (by simp) (by simp) ?_ (heq_ocast _ _ _).symm
    refine HEq.trans ?_ (heq_otensor_assoc _ _ _).symm
    exact heq_otensor rfl rfl rfl rfl HEq.rfl (heq_of_eq (otensor_oid_oid laws w (R.revDual w))).symm
  -- the passage through the word on the map beside the cup
  have hV : HEq (ocomp laws (ocast R rfl (List.append_assoc w (W.wword U) (R.revDual w))
        (otensor laws (W.passPhysWord U w) (oid laws (R.revDual w))))
        (ocast R rfl (List.append_assoc (W.wword U) w (R.revDual w)).symm (otensor laws y (cupWord laws w))))
      (ocomp laws (otensor laws (ocomp laws (W.passPhysWord U w) (otensor laws y (oid laws w)))
        (oid laws (R.revDual w))) (ocast R (List.append_nil V) (List.append_assoc V w (R.revDual w)).symm
          (otensor laws (oid laws V) (cupWord laws w)))) := by
    refine (heq_ocomp (List.append_nil V) rfl rfl HEq.rfl hyc).trans ?_
    rw [ocomp_assoc, ocomp_ocast_rfl_left, ← otensor_ocomp_oid _ _ _ (obimod_otensor hy (obimod_oid laws _))]
    exact heq_ocomp rfl rfl (by simp) (heq_ocast _ _ _) HEq.rfl
  -- the range projection on the map passes the passage through the word
  have c1 : ocast R rfl (List.append_assoc (W.wword U) w (R.revDual w)).symm (otensor laws y (cupWord laws w)) =
      ocomp laws (otensor laws (otensor laws (W.projWord U) (oid laws w)) (oid laws (R.revDual w)))
        (ocast R rfl (List.append_assoc (W.wword U) w (R.revDual w)).symm (otensor laws y (cupWord laws w))) := by
    apply eq_of_heq
    have e : ocomp laws (otensor laws (W.projWord U) (oid laws (w ++ R.revDual w))) (otensor laws y (cupWord laws w)) =
        otensor laws y (cupWord laws w) := by
      rw [otensor_ocomp_obimod laws _ _ _ _ hy (obimod_oid laws _), hyπ, ocomp_oid_left laws _ hcup.1]
    refine (heq_ocast _ _ _).trans (HEq.trans (heq_of_eq e).symm ?_)
    refine heq_ocomp rfl (by simp) (by simp) ?_ (heq_ocast _ _ _).symm
    refine HEq.trans ?_ (heq_otensor_assoc _ _ _).symm
    exact heq_otensor rfl rfl rfl rfl HEq.rfl (heq_of_eq (otensor_oid_oid laws w (R.revDual w))).symm
  have c2 : ocomp laws (ocast R rfl (List.append_assoc w (W.wword U) (R.revDual w))
        (otensor laws (W.passPhysWord U w) (oid laws (R.revDual w))))
        (otensor laws (otensor laws (W.projWord U) (oid laws w)) (oid laws (R.revDual w))) =
      ocomp laws (otensor laws (oid laws w) (otensor laws (W.projWord U) (oid laws (R.revDual w))))
        (ocast R rfl (List.append_assoc w (W.wword U) (R.revDual w))
          (otensor laws (W.passPhysWord U w) (oid laws (R.revDual w)))) := by
    apply eq_of_heq
    rw [ocomp_ocast_rfl_left, ← otensor_ocomp_oid _ _ _ (obimod_otensor hπ (obimod_oid laws _)),
      passPhysWord_proj hW U w]
    refine (heq_ocast _ _ _).trans ?_
    refine HEq.symm ((heq_ocomp rfl (by simp) (by simp) (heq_otensor_assoc _ _ _).symm (heq_ocast _ _ _)).trans ?_)
    rw [← otensor_ocomp_oid _ _ _ hpw]
  have c3 : ocomp laws (otensor laws (oid laws w) (ocomp laws (oadj laws (W.passPhysWord U (R.revDual w)))
        (W.passPhysWord U (R.revDual w)))) (otensor laws (oid laws w) (otensor laws (W.projWord U)
          (oid laws (R.revDual w)))) =
      otensor laws (oid laws w) (otensor laws (W.projWord U) (oid laws (R.revDual w))) := by
    rw [← otensor_oid_ocomp _ _ _ (obimod_ocomp (obimod_oadj laws hpr) hpr), ← ocomp_assoc,
      passPhysWord_isom_proj hW U (R.revDual w)]
  have eV : ocomp laws (ocast R rfl (List.append_assoc w (W.wword U) (R.revDual w))
        (otensor laws (W.passPhysWord U w) (oid laws (R.revDual w))))
        (ocast R rfl (List.append_assoc (W.wword U) w (R.revDual w)).symm (otensor laws y (cupWord laws w))) =
      ocomp laws (ocomp laws (otensor laws (oid laws w) (otensor laws (W.projWord U) (oid laws (R.revDual w))))
        (ocast R rfl (List.append_assoc w (W.wword U) (R.revDual w))
          (otensor laws (W.passPhysWord U w) (oid laws (R.revDual w)))))
        (ocast R rfl (List.append_assoc (W.wword U) w (R.revDual w)).symm (otensor laws y (cupWord laws w))) := by
    conv_lhs => rw [c1]
    rw [ocomp_assoc, c2]
  -- the split of the passage through the word and its dual, then the isometry on the range
  have hab : HEq (ocast R rfl (List.append_assoc w (R.revDual w) (W.wword U)) (otensor laws (cupWord laws w) y))
      (ocomp laws (otensor laws (oid laws w) (W.passPhysWord U (R.revDual w)))
        (ocomp laws (ocast R rfl (List.append_assoc w (W.wword U) (R.revDual w))
          (otensor laws (W.passPhysWord U w) (oid laws (R.revDual w))))
          (ocast R rfl (List.append_assoc (W.wword U) w (R.revDual w)).symm (otensor laws y (cupWord laws w))))) := by
    refine (heq_ocast _ _ _).trans (ha.symm.trans ?_)
    rw [ocomp_assoc]
    exact heq_ocomp (by simp) (by simp) (by simp) (heq_passPhysWord_append hW U w (R.revDual w))
      (heq_ocast _ _ _).symm
  refine (heq_ocomp (by simp) (by simp) rfl HEq.rfl hab).trans ?_
  rw [ocomp_assoc, ← otensor_oid_ocomp _ _ _ (obimod_oadj laws hpr), eV, ocomp_assoc, ocomp_assoc, c3, ← eV]
  exact hV

/-- **The inverse passage back through the dual of a physical word, after its nested cup, is the passage through the
word before it**, on a state in the range of a word of whole types. -/
theorem passPhysWord_bent (U : List W.T) (w : List (Fin R.letters)) {y : R.OMap [] (W.wword U)}
    (hy : R.OBimod laws y) (hyπ : ocomp laws (W.projWord U) y = y) :
    HEq (ocomp laws (otensor laws (oid laws w) (oadj laws (W.passPhysWord U (R.revDual w))))
        (ocast R rfl (List.append_assoc w (R.revDual w) (W.wword U)) (otensor laws (cupWord laws w) y)))
      (ocomp laws (otensor laws (ocomp laws (W.passPhysWord U w) (otensor laws y (oid laws w)))
        (oid laws (R.revDual w))) (cupWord laws w)) :=
  (passPhysWord_bent_map hW U w hy hyπ).trans (heq_ocomp rfl rfl rfl HEq.rfl
    ((heq_ocast _ _ _).trans (heq_of_eq (oid_nil_otensor laws _ (obimod_cupWord laws w).1))))

end PhysWord

/-! ### The chart of a path with units placed -/

section Units

variable {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base} {Ch : W.LocalCharts rd}
  (hW : W.Laws) (hC : Ch.Laws) (hrb : ∀ a, R.OBimod laws (rd a))
include hW hC hrb

/-- **The unit of a path on the right**: the chart of `U R` on a state of `U` beside the unit of `R` is the chart of `U`
with the bent readers of `R` placed between its two legs. -/
theorem pathChart_append_unit (U Rw : List (Fin p)) :
    HEq (ocomp laws (W.pathChart Ch (U ++ Rw)) (ocast R (u' := W.wword (U.map Ch.ty))
        (v' := W.wword ((U ++ Rw).map Ch.ty)) (by simp) (by simp [wword])
        (otensor laws (oid laws (W.wword (U.map Ch.ty))) (W.unitWord (Rw.map Ch.ty)))))
      (ocomp laws (otensor laws (oid laws (U.map base)) (otensor laws (ocast R rfl (nflat_map base Rw)
          (unbendMap laws (Rw.map base) (readerWord laws rd Rw))) (oid laws (R.revDual (U.map base)))))
        (W.pathChart Ch U)) := by
  have hPU := obimod_pathChart hW hC U
  have hPR := obimod_pathChart hW hC Rw
  have hu := obimod_unitWord hW (Rw.map Ch.ty)
  have hpp := obimod_passPhysWord hW (Rw.map Ch.ty) (R.revDual (U.map base))
  have hsM : R.OBimod laws (ocomp laws (otensor laws (W.pathChart Ch Rw) (oid laws (R.revDual (U.map base))))
      (oadj laws (W.passPhysWord (Rw.map Ch.ty) (R.revDual (U.map base))))) :=
    obimod_ocomp (obimod_otensor hPR (obimod_oid laws _)) (obimod_oadj laws hpp)
  -- the unit of `R` passes back through the dual word of `U`, then meets the chart of `R`
  have hS : HEq (ocomp laws (ocomp laws (otensor laws (W.pathChart Ch Rw) (oid laws (R.revDual (U.map base))))
        (oadj laws (W.passPhysWord (Rw.map Ch.ty) (R.revDual (U.map base)))))
        (otensor laws (oid laws (R.revDual (U.map base))) (W.unitWord (Rw.map Ch.ty))))
      (otensor laws (ocast R rfl (nflat_map base Rw) (unbendMap laws (Rw.map base) (readerWord laws rd Rw)))
        (oid laws (R.revDual (U.map base)))) := by
    rw [← ocomp_assoc]
    refine (heq_ocomp (by simp) rfl rfl HEq.rfl (passPhysWord_unit hW _ _)).trans ?_
    rw [← otensor_ocomp_oid _ _ _ hu, pathChart_unit hW hC hrb Rw]
  refine (heq_ocomp (by simp) (by simp [wword]) (by simp [nflat, revDual]) (pathChart_append hW hC U Rw)
    (heq_ocast _ _ _)).trans ?_
  -- the chart of `U` beside the unit of `R`, with the unit moved past the chart
  have eX : ocomp laws (otensor laws (W.pathChart Ch U) (oid laws (W.wword (Rw.map Ch.ty))))
        (otensor laws (oid laws (W.wword (U.map Ch.ty))) (W.unitWord (Rw.map Ch.ty))) =
      ocomp laws (otensor laws (oid laws (R.nflat base U)) (W.unitWord (Rw.map Ch.ty)))
        (otensor laws (W.pathChart Ch U) (oid laws [])) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _), ocomp_oid_right,
      ocomp_oid_left laws _ hu.1, otensor_ocomp_obimod laws _ _ _ _ hPU hu, ocomp_oid_left laws _ hPU.1,
      ocomp_oid_right]
  have hCX : HEq (ocomp laws (ocast R rfl (List.append_assoc (U.map base) (R.revDual (U.map base))
        (W.wword (Rw.map Ch.ty))) (otensor laws (W.pathChart Ch U) (oid laws (W.wword (Rw.map Ch.ty)))))
        (otensor laws (oid laws (W.wword (U.map Ch.ty))) (W.unitWord (Rw.map Ch.ty))))
      (ocomp laws (ocast R rfl (List.append_assoc (U.map base) (R.revDual (U.map base)) (W.wword (Rw.map Ch.ty)))
        (otensor laws (oid laws (R.nflat base U)) (W.unitWord (Rw.map Ch.ty))))
        (otensor laws (W.pathChart Ch U) (oid laws []))) :=
    (heq_ocomp rfl rfl (by simp) (heq_ocast _ _ _) HEq.rfl).trans
      ((heq_of_eq eX).trans (heq_ocomp rfl rfl (by simp [nflat]) (heq_ocast _ _ _).symm HEq.rfl))
  refine (heq_of_eq (ocomp_assoc laws _ _ _).symm).trans ?_
  refine (heq_ocomp rfl rfl rfl HEq.rfl hCX).trans ?_
  refine (heq_of_eq (ocomp_assoc laws _ _ _)).trans ?_
  have hX : HEq (ocast R rfl (List.append_assoc (U.map base) (R.revDual (U.map base)) (W.wword (Rw.map Ch.ty)))
        (otensor laws (oid laws (R.nflat base U)) (W.unitWord (Rw.map Ch.ty))))
      (otensor laws (oid laws (U.map base)) (otensor laws (oid laws (R.revDual (U.map base)))
        (W.unitWord (Rw.map Ch.ty)))) :=
    (heq_ocast _ _ _).trans ((heq_otensor rfl rfl rfl rfl
      (heq_of_eq (otensor_oid_oid laws (U.map base) (R.revDual (U.map base)))).symm HEq.rfl).trans
        (heq_otensor_assoc _ _ _))
  have hM : HEq (ocomp laws (otensor laws (oid laws (U.map base))
        (ocomp laws (otensor laws (W.pathChart Ch Rw) (oid laws (R.revDual (U.map base))))
          (oadj laws (W.passPhysWord (Rw.map Ch.ty) (R.revDual (U.map base))))))
        (ocast R rfl (List.append_assoc (U.map base) (R.revDual (U.map base)) (W.wword (Rw.map Ch.ty)))
          (otensor laws (oid laws (R.nflat base U)) (W.unitWord (Rw.map Ch.ty)))))
      (otensor laws (oid laws (U.map base)) (otensor laws (ocast R rfl (nflat_map base Rw)
          (unbendMap laws (Rw.map base) (readerWord laws rd Rw))) (oid laws (R.revDual (U.map base))))) := by
    refine (heq_ocomp (by simp [nflat]) rfl rfl HEq.rfl hX).trans ?_
    rw [← otensor_oid_ocomp _ _ _ hsM]
    exact heq_otensor rfl rfl (by simp) rfl HEq.rfl hS
  exact heq_ocomp (by simp) (by simp [nflat]) rfl hM
    ((heq_of_eq (otensor_oid_nil laws _ hPU.1)).trans (heq_ocast _ _ _))

omit hC in
/-- **The transport of a state along a path, bent by the readers of the path**: the inverse passage of the transported
state back through the dual word of the path, after the bent readers, is the state itself between the two legs of the
bent readers. -/
theorem passPhysWord_bent_transport (hR : W.ReaderLaws rd) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
    (Lw : List (Fin p)) (U : List W.T) {x y : R.OMap [] (W.wword U)} (hx : R.OBimod laws x) (hy : R.OBimod laws y)
    (hyπ : ocomp laws (W.projWord U) y = y)
    (hspec : ocomp laws (W.rpassWord rd Lw U) (otensor laws y (readerWord laws rd Lw)) =
      ocomp laws (otensor laws (readerWord laws rd Lw) x) (W.rpassWord rd Lw [])) :
    HEq (ocomp laws (otensor laws (oid laws (Lw.map base)) (oadj laws (W.passPhysWord U (R.revDual (Lw.map base)))))
        (ocast R rfl (List.append_assoc (Lw.map base) (R.revDual (Lw.map base)) (W.wword U))
          (otensor laws (unbendMap laws (Lw.map base) (readerWord laws rd Lw)) y)))
      (ocomp laws (otensor laws (oid laws (Lw.map base)) (otensor laws x (oid laws (R.revDual (Lw.map base)))))
        (unbendMap laws (Lw.map base) (readerWord laws rd Lw))) := by
  have hΘ := obimod_readerWord_of laws hrb Lw
  have hΘi := readerWord_idem_of laws hrb hri Lw
  have hcup := obimod_cupWord laws (Lw.map base)
  have hpL := obimod_passPhysWord hW U (Lw.map base)
  have hpr := obimod_passPhysWord hW U (R.revDual (Lw.map base))
  have hcΘ : R.OBimod laws (ocast R rfl (List.append_nil (Lw.map base)).symm (readerWord laws rd Lw)) :=
    obimod_ocast _ _ hΘ
  -- the passage through the readers on the transported state
  have eRP : ocomp laws (W.rpassWord rd Lw U) (otensor laws y (oid laws (Lw.map base))) =
      ocomp laws (otensor laws (oid laws (Lw.map base)) x)
        (ocast R rfl (List.append_nil (Lw.map base)).symm (readerWord laws rd Lw)) := by
    have e1 : ocomp laws (W.rpassWord rd Lw U) (otensor laws (oid laws (W.wword U)) (readerWord laws rd Lw)) =
        W.rpassWord rd Lw U := by
      rw [rpassWord_eq hW hrb, ← ocomp_assoc, passPhysWord_readerWord hW hR hrb U Lw, ocomp_assoc,
        otensor_ocomp_obimod laws _ _ _ _ hΘ (obimod_oid laws _), hΘi, ocomp_oid_right]
    have e2 : ocomp laws (otensor laws (oid laws (W.wword U)) (readerWord laws rd Lw))
        (otensor laws y (oid laws (Lw.map base))) = otensor laws y (readerWord laws rd Lw) := by
      rw [otensor_ocomp_obimod laws _ _ _ _ hy hΘ, ocomp_oid_left laws _ hy.1, ocomp_oid_right]
    conv_lhs => rw [← e1]
    rw [← ocomp_assoc, e2, hspec]
    apply eq_of_heq
    have hn : HEq (W.rpassWord rd Lw []) (otensor laws (readerWord laws rd Lw) (oid laws [])) :=
      (heq_rpassWord_nil hW hrb Lw).trans ((heq_ocast _ _ _).symm.trans (heq_of_eq (otensor_oid_nil laws _ hΘ.1)).symm)
    have e3 : ocomp laws (otensor laws (readerWord laws rd Lw) x) (otensor laws (readerWord laws rd Lw) (oid laws [])) =
        otensor laws (readerWord laws rd Lw) x := by
      rw [otensor_ocomp_obimod laws _ _ _ _ hΘ hx, hΘi, ocomp_oid_right]
    have e4 : ocomp laws (otensor laws (oid laws (Lw.map base)) x)
        (otensor laws (readerWord laws rd Lw) (oid laws [])) = otensor laws (readerWord laws rd Lw) x := by
      rw [otensor_ocomp_obimod laws _ _ _ _ hΘ hx, ocomp_oid_left laws _ hΘ.1, ocomp_oid_right]
    refine (heq_ocomp (by simp [wword]) (by simp [wword]) rfl HEq.rfl hn).trans ((heq_of_eq e3).trans
      ((heq_of_eq e4).symm.trans (heq_ocomp (by simp) rfl rfl HEq.rfl ?_)))
    exact (heq_of_eq (otensor_oid_nil laws _ hΘ.1)).trans ((heq_ocast _ _ _).trans (heq_ocast _ _ _).symm)
  -- the bent readers: the readers on the cup
  have e1 : otensor laws (ocomp laws (otensor laws (readerWord laws rd Lw) (oid laws (R.revDual (Lw.map base))))
        (cupWord laws (Lw.map base))) y =
      ocomp laws (otensor laws (otensor laws (readerWord laws rd Lw) (oid laws (R.revDual (Lw.map base))))
        (oid laws (W.wword U))) (otensor laws (cupWord laws (Lw.map base)) y) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ hcup (obimod_oid laws _), ocomp_oid_left laws _ hy.1]
  have hS1 : HEq (ocast R rfl (List.append_assoc (Lw.map base) (R.revDual (Lw.map base)) (W.wword U))
        (otensor laws (unbendMap laws (Lw.map base) (readerWord laws rd Lw)) y))
      (ocomp laws (otensor laws (readerWord laws rd Lw) (oid laws (R.revDual (Lw.map base) ++ W.wword U)))
        (ocast R rfl (List.append_assoc (Lw.map base) (R.revDual (Lw.map base)) (W.wword U))
          (otensor laws (cupWord laws (Lw.map base)) y))) := by
    show HEq (ocast R rfl (List.append_assoc (Lw.map base) (R.revDual (Lw.map base)) (W.wword U))
      (otensor laws (ocomp laws (otensor laws (readerWord laws rd Lw) (oid laws (R.revDual (Lw.map base))))
        (cupWord laws (Lw.map base))) y)) _
    rw [e1, ocast_ocomp laws rfl (List.append_assoc (Lw.map base) (R.revDual (Lw.map base)) (W.wword U))
      (List.append_assoc (Lw.map base) (R.revDual (Lw.map base)) (W.wword U))]
    exact heq_ocomp rfl rfl rfl ((heq_ocast _ _ _).trans ((heq_otensor_assoc _ _ _).trans
      (heq_otensor rfl rfl rfl rfl HEq.rfl (heq_of_eq (otensor_oid_oid laws _ _))))) HEq.rfl
  -- the readers pass the inverse passage through the dual word
  have eI : ocomp laws (otensor laws (oid laws (Lw.map base)) (oadj laws (W.passPhysWord U (R.revDual (Lw.map base)))))
        (otensor laws (readerWord laws rd Lw) (oid laws (R.revDual (Lw.map base) ++ W.wword U))) =
      ocomp laws (otensor laws (readerWord laws rd Lw) (oid laws (W.wword U ++ R.revDual (Lw.map base))))
        (otensor laws (oid laws (Lw.map base)) (oadj laws (W.passPhysWord U (R.revDual (Lw.map base))))) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ hΘ (obimod_oadj laws hpr), ocomp_oid_left laws _ hΘ.1, ocomp_oid_right,
      otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _), ocomp_oid_right,
      ocomp_oid_left laws _ (obimod_oadj laws hpr).1]
  have hZ : R.OBimod laws (ocomp laws (W.passPhysWord U (Lw.map base)) (otensor laws y (oid laws (Lw.map base)))) :=
    obimod_ocomp hpL (obimod_otensor hy (obimod_oid laws _))
  refine (heq_ocomp rfl rfl rfl HEq.rfl hS1).trans ?_
  rw [ocomp_assoc, eI, ← ocomp_assoc]
  refine (heq_ocomp (by simp) (by simp) (by simp)
    ((heq_otensor rfl rfl rfl rfl HEq.rfl (heq_of_eq (otensor_oid_oid laws (W.wword U) _)).symm).trans
      (heq_otensor_assoc _ _ _).symm) (passPhysWord_bent hW U (Lw.map base) hy hyπ)).trans ?_
  rw [ocomp_assoc, ← otensor_ocomp_oid _ _ _ hZ, ocomp_assoc, ← rpassWord_eq hW hrb, eRP,
    otensor_ocomp_oid _ _ _ hcΘ, ← ocomp_assoc]
  exact heq_ocomp rfl (by simp) (by simp) (heq_otensor_assoc _ _ _)
    (heq_ocomp rfl rfl (by simp) (heq_otensor rfl (by simp) rfl rfl (heq_ocast _ _ _) HEq.rfl) HEq.rfl)

/-- **The units of a path on the left of a transported state**: the chart of `L M` on the unit of `L` beside the
transport of a state of `M` is the chart of `M` on the state, placed between the two legs of the bent readers of `L`. -/
theorem pathChart_append_transport (hR : W.ReaderLaws rd) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
    (Lw M : List (Fin p)) {x y : R.OMap [] (W.wword (M.map Ch.ty))} (hx : R.OBimod laws x) (hy : R.OBimod laws y)
    (hyπ : ocomp laws (W.projWord (M.map Ch.ty)) y = y)
    (hspec : ocomp laws (W.rpassWord rd Lw (M.map Ch.ty)) (otensor laws y (readerWord laws rd Lw)) =
      ocomp laws (otensor laws (readerWord laws rd Lw) x) (W.rpassWord rd Lw [])) :
    HEq (ocomp laws (W.pathChart Ch (Lw ++ M)) (ocast R (u' := []) (v' := W.wword ((Lw ++ M).map Ch.ty)) (by simp)
        (by simp [wword]) (otensor laws (W.unitWord (Lw.map Ch.ty)) y)))
      (ocomp laws (otensor laws (oid laws (Lw.map base)) (otensor laws (ocomp laws (W.pathChart Ch M) x)
        (oid laws (R.revDual (Lw.map base))))) (unbendMap laws (Lw.map base) (readerWord laws rd Lw))) := by
  have hPM := obimod_pathChart hW hC M
  have huL := obimod_unitWord hW (Lw.map Ch.ty)
  have eX : ocomp laws (otensor laws (W.pathChart Ch Lw) (oid laws (W.wword (M.map Ch.ty))))
        (otensor laws (W.unitWord (Lw.map Ch.ty)) y) =
      otensor laws (ocast R rfl (nflat_map base Lw) (unbendMap laws (Lw.map base) (readerWord laws rd Lw))) y := by
    rw [otensor_ocomp_obimod laws _ _ _ _ huL (obimod_oid laws _), pathChart_unit hW hC hrb Lw,
      ocomp_oid_left laws _ hy.1]
  have hCX : HEq (ocomp laws (ocast R rfl (List.append_assoc (Lw.map base) (R.revDual (Lw.map base))
        (W.wword (M.map Ch.ty))) (otensor laws (W.pathChart Ch Lw) (oid laws (W.wword (M.map Ch.ty)))))
        (otensor laws (W.unitWord (Lw.map Ch.ty)) y))
      (ocast R rfl (List.append_assoc (Lw.map base) (R.revDual (Lw.map base)) (W.wword (M.map Ch.ty)))
        (otensor laws (unbendMap laws (Lw.map base) (readerWord laws rd Lw)) y)) :=
    (heq_ocomp rfl rfl (by simp) (heq_ocast _ _ _) HEq.rfl).trans ((heq_of_eq eX).trans
      ((heq_otensor rfl (nflat_map base Lw).symm rfl rfl (heq_ocast _ _ _) HEq.rfl).trans (heq_ocast _ _ _).symm))
  refine (heq_ocomp (by simp) (by simp [wword]) (by simp [nflat, revDual]) (pathChart_append hW hC Lw M)
    (heq_ocast _ _ _)).trans ?_
  refine (heq_of_eq (ocomp_assoc laws _ _ _).symm).trans ?_
  refine (heq_ocomp rfl rfl rfl HEq.rfl hCX).trans ?_
  rw [otensor_oid_ocomp _ _ _ (obimod_otensor hPM (obimod_oid laws _)), ← ocomp_assoc]
  refine (heq_ocomp (by simp) rfl rfl HEq.rfl
    (passPhysWord_bent_transport hW hrb hR hri Lw (M.map Ch.ty) hx hy hyπ hspec)).trans ?_
  rw [ocomp_assoc, ← otensor_oid_ocomp _ _ _ (obimod_otensor hPM (obimod_oid laws _)),
    ← otensor_ocomp_oid _ _ _ hx]

end Units

/-! ### The unbending of a joined word -/

section Unbend

omit W in
/-- **The nested cup of a joined word**: the cup of the second part placed between the two legs of the cup of the
first part. -/
theorem heq_cupWord_append : ∀ T1 T2 : List (Fin R.letters),
    HEq (cupWord laws (T1 ++ T2))
      (ocomp laws (otensor laws (oid laws T1) (otensor laws (cupWord laws T2) (oid laws (R.revDual T1))))
        (cupWord laws T1))
  | [], T2 => by
    have hc := obimod_cupWord laws T2
    have h1 : R.OBimod laws (otensor laws (cupWord laws T2) (oid laws [])) := obimod_otensor hc (obimod_oid laws _)
    show HEq (cupWord laws T2)
      (ocomp laws (otensor laws (oid laws []) (otensor laws (cupWord laws T2) (oid laws []))) (oid laws []))
    exact HEq.symm ((heq_of_eq (ocomp_oid_right laws _)).trans ((heq_of_eq (oid_nil_otensor laws _ h1.1)).trans
      ((heq_of_eq (otensor_oid_nil laws _ hc.1)).trans (heq_ocast _ _ _))))
  | a :: T1, T2 => by
    have ih := heq_cupWord_append T1 T2
    have hc1 := obimod_cupWord laws T1
    have hc2 := obimod_cupWord laws T2
    have hG : R.OBimod laws (otensor laws (oid laws T1) (otensor laws (cupWord laws T2) (oid laws (R.revDual T1)))) :=
      obimod_otensor (obimod_oid laws _) (obimod_otensor hc2 (obimod_oid laws _))
    have hK : HEq (cupWord laws (T1 ++ T2)) (ocomp laws (otensor laws (oid laws T1)
        (otensor laws (cupWord laws T2) (oid laws (R.revDual T1)))) (cupWord laws T1)) := ih
    have hcons : HEq (cupWord laws (a :: (T1 ++ T2))) (ocomp laws (otensor laws (oid laws [a])
        (otensor laws (cupWord laws (T1 ++ T2)) (oid laws [R.dual a]))) (ocup laws a)) := heq_ocast _ _ _
    have hw1 : [a] ++ (((T1 ++ T2) ++ R.revDual (T1 ++ T2)) ++ [R.dual a]) =
        [a] ++ ((T1 ++ ((T2 ++ R.revDual T2) ++ R.revDual T1)) ++ [R.dual a]) := by
      rw [revDual_append]; simp
    have hw2 : ((T1 ++ T2) ++ R.revDual (T1 ++ T2)) ++ [R.dual a] =
        (T1 ++ ((T2 ++ R.revDual T2) ++ R.revDual T1)) ++ [R.dual a] := by
      rw [revDual_append]; simp
    have hw3 : (T1 ++ T2) ++ R.revDual (T1 ++ T2) = T1 ++ ((T2 ++ R.revDual T2) ++ R.revDual T1) := by
      rw [revDual_append]; simp
    have hL : HEq (cupWord laws (a :: (T1 ++ T2)))
        (ocomp laws (otensor laws (oid laws [a]) (otensor laws (ocomp laws (otensor laws (oid laws T1)
          (otensor laws (cupWord laws T2) (oid laws (R.revDual T1)))) (cupWord laws T1)) (oid laws [R.dual a])))
          (ocup laws a)) :=
      hcons.trans (heq_ocomp rfl rfl hw1 (heq_otensor rfl rfl rfl hw2 HEq.rfl
        (heq_otensor rfl hw3 rfl rfl hK HEq.rfl)) HEq.rfl)
    have hcons1 : HEq (cupWord laws (a :: T1)) (ocomp laws (otensor laws (oid laws [a])
        (otensor laws (cupWord laws T1) (oid laws [R.dual a]))) (ocup laws a)) := heq_ocast _ _ _
    -- the identity and the cup of `T2` on the joined word, regrouped along the cup of `a`
    have hg : HEq (otensor laws (oid laws (a :: T1)) (otensor laws (cupWord laws T2) (oid laws (R.revDual (a :: T1)))))
        (otensor laws (oid laws [a]) (otensor laws (otensor laws (oid laws T1) (otensor laws (cupWord laws T2)
          (oid laws (R.revDual T1)))) (oid laws [R.dual a]))) := by
      refine HEq.symm ?_
      refine (heq_otensor rfl rfl (by simp) (by simp) HEq.rfl (heq_otensor_assoc _ _ _)).trans ?_
      refine (heq_otensor rfl rfl (by simp) (by simp) HEq.rfl (heq_otensor rfl rfl (by simp) (by simp) HEq.rfl
        (heq_otensor_assoc _ _ _))).trans ?_
      refine (heq_otensor rfl rfl rfl rfl HEq.rfl (heq_otensor rfl rfl rfl rfl HEq.rfl (heq_otensor rfl rfl rfl rfl
        HEq.rfl (heq_of_eq (otensor_oid_oid laws _ _))))).trans ?_
      refine (heq_otensor_assoc _ _ _).symm.trans ?_
      exact heq_otensor rfl rfl (by simp [revDual_cons]) (by simp [revDual_cons])
        (heq_of_eq (otensor_oid_oid laws [a] T1))
        (heq_otensor rfl rfl (revDual_cons a T1).symm (revDual_cons a T1).symm HEq.rfl
          (heq_oid (revDual_cons a T1).symm))
    have hR : HEq (ocomp laws (otensor laws (oid laws (a :: T1)) (otensor laws (cupWord laws T2)
          (oid laws (R.revDual (a :: T1))))) (cupWord laws (a :: T1)))
        (ocomp laws (otensor laws (oid laws [a]) (otensor laws (otensor laws (oid laws T1) (otensor laws
          (cupWord laws T2) (oid laws (R.revDual T1)))) (oid laws [R.dual a])))
          (ocomp laws (otensor laws (oid laws [a]) (otensor laws (cupWord laws T1) (oid laws [R.dual a])))
            (ocup laws a))) :=
      heq_ocomp rfl (by simp [revDual_cons]) (by simp [revDual_cons]) hg hcons1
    refine hL.trans (HEq.trans ?_ hR.symm)
    rw [otensor_ocomp_oid _ _ _ hc1, otensor_oid_ocomp _ _ _ (obimod_otensor hG (obimod_oid laws _)), ← ocomp_assoc]

omit W in
/-- **The unbending of a tensor product on a joined word**: the unbending of the second factor placed between the two
legs of the unbending of the first. -/
theorem unbendMap_otensor (T1 T2 : List (Fin R.letters)) {B1 : R.OMap T1 T1} {B2 : R.OMap T2 T2}
    (hB1 : R.OBimod laws B1) (hB2 : R.OBimod laws B2) :
    HEq (unbendMap laws (T1 ++ T2) (otensor laws B1 B2))
      (ocomp laws (otensor laws (oid laws T1) (otensor laws (unbendMap laws T2 B2) (oid laws (R.revDual T1))))
        (unbendMap laws T1 B1)) := by
  have hc1 := obimod_cupWord laws T1
  have hc2 := obimod_cupWord laws T2
  have hcw : HEq (cupWord laws (T1 ++ T2))
      (ocomp laws (otensor laws (oid laws T1) (otensor laws (cupWord laws T2) (oid laws (R.revDual T1))))
        (cupWord laws T1)) := heq_cupWord_append (laws := laws) T1 T2
  have hB : HEq (otensor laws (otensor laws B1 B2) (oid laws (R.revDual (T1 ++ T2))))
      (otensor laws B1 (otensor laws (otensor laws B2 (oid laws (R.revDual T2))) (oid laws (R.revDual T1)))) := by
    refine (heq_otensor rfl rfl (revDual_append _ _) (revDual_append _ _) HEq.rfl
      (heq_oid (revDual_append _ _))).trans ?_
    refine (heq_otensor_assoc _ _ _).trans (heq_otensor rfl rfl (by simp) (by simp) HEq.rfl ?_)
    refine HEq.trans ?_ (heq_otensor_assoc _ _ _).symm
    exact heq_otensor rfl rfl rfl rfl HEq.rfl (heq_of_eq (otensor_oid_oid laws _ _)).symm
  have e1 : ocomp laws (otensor laws B1 (otensor laws (otensor laws B2 (oid laws (R.revDual T2)))
        (oid laws (R.revDual T1)))) (otensor laws (oid laws T1) (otensor laws (cupWord laws T2)
          (oid laws (R.revDual T1)))) =
      ocomp laws (otensor laws (oid laws T1) (otensor laws (unbendMap laws T2 B2) (oid laws (R.revDual T1))))
        (otensor laws B1 (oid laws (R.revDual T1))) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _)
      (obimod_otensor (obimod_otensor hB2 (obimod_oid laws _)) (obimod_oid laws _)), ocomp_oid_right,
      otensor_ocomp_obimod laws _ _ _ _ hc2 (obimod_oid laws _), ocomp_oid_right,
      otensor_ocomp_obimod laws _ _ _ _ hB1 (obimod_otensor (obimod_unbendMap laws _ hB2) (obimod_oid laws _)),
      ocomp_oid_left laws _ hB1.1, ocomp_oid_right]
    rfl
  unfold unbendMap
  refine (heq_ocomp rfl (by simp [revDual_append]) (by simp [revDual_append]) hB hcw).trans ?_
  rw [ocomp_assoc, e1, ← ocomp_assoc]
  exact HEq.rfl

/-- **The dual of a state of a physical word**: the nested cap of the word against the state, `cap_T (1 ⊗ s)`. -/
def stateDual {T : List (Fin R.letters)} (s : R.OMap [] T) : R.OMap (R.revDual T) [] :=
  ocomp laws (capWord laws T) (ocast R (List.append_nil _) rfl (otensor laws (oid laws (R.revDual T)) s))

omit W in
/-- The dual of a bimodule state is a bimodule map. -/
theorem obimod_stateDual {T : List (Fin R.letters)} {s : R.OMap [] T} (hs : R.OBimod laws s) :
    R.OBimod laws (stateDual (laws := laws) s) :=
  obimod_ocomp (obimod_capWord laws _) (obimod_ocast _ _ (obimod_otensor (obimod_oid laws _) hs))

omit W in
/-- **The snake of a state**: the dual of a state on the dual leg of the nested cup is the state. -/
theorem stateDual_cupWord (snake : R.Snake) {T : List (Fin R.letters)} {s : R.OMap [] T} (hs : R.OBimod laws s) :
    HEq (ocomp laws (otensor laws (oid laws T) (stateDual (laws := laws) s)) (cupWord laws T)) s := by
  have hcup := obimod_cupWord laws T
  have hcap := obimod_capWord laws T
  have hX : R.OBimod laws (ocast R (List.append_nil (R.revDual T)) rfl (otensor laws (oid laws (R.revDual T)) s)) :=
    obimod_ocast _ _ (obimod_otensor (obimod_oid laws _) hs)
  -- the cup beside the state, in both orders
  have e1 : ocomp laws (otensor laws (oid laws (T ++ R.revDual T)) s) (otensor laws (cupWord laws T) (oid laws [])) =
      otensor laws (cupWord laws T) s := by
    rw [otensor_ocomp_obimod laws _ _ _ _ hcup hs, ocomp_oid_left laws _ hcup.1, ocomp_oid_right]
  have e2 : ocomp laws (otensor laws (cupWord laws T) (oid laws T)) (otensor laws (oid laws []) s) =
      otensor laws (cupWord laws T) s := by
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _), ocomp_oid_right,
      ocomp_oid_left laws _ hs.1]
  have hA : HEq (ocomp laws (otensor laws (oid laws T)
        (ocast R (List.append_nil (R.revDual T)) rfl (otensor laws (oid laws (R.revDual T)) s))) (cupWord laws T))
      (ocomp laws (ocast R rfl (List.append_assoc T (R.revDual T) T)
        (otensor laws (cupWord laws T) (oid laws T))) s) := by
    refine HEq.trans ?_ ((heq_of_eq e1).trans ((heq_of_eq e2).symm.trans
      (heq_ocomp rfl rfl (List.append_assoc _ _ _) (heq_ocast _ _ _).symm (heq_of_eq (oid_nil_otensor laws _ hs.1)))))
    refine heq_ocomp (by simp) (by simp) (by simp) ?_ ((heq_ocast _ _ _).symm.trans
      ((heq_of_eq (otensor_oid_nil laws _ hcup.1)).symm))
    refine (heq_otensor rfl rfl (by simp) rfl HEq.rfl (heq_ocast _ _ _)).trans ?_
    refine (heq_otensor_assoc _ _ _).symm.trans ?_
    exact heq_otensor rfl rfl rfl rfl (heq_of_eq (otensor_oid_oid laws _ _)) HEq.rfl
  unfold stateDual
  rw [otensor_oid_ocomp _ _ _ hcap, ← ocomp_assoc]
  refine (heq_ocomp rfl (by simp) rfl HEq.rfl hA).trans ?_
  rw [ocomp_assoc, snakeWord_left laws snake T]
  exact (heq_ocomp rfl rfl (List.append_nil T) (heq_ocast _ _ _) HEq.rfl).trans
    (heq_of_eq (ocomp_oid_left laws _ hs.1))

omit W in
/-- **A state before a cabled passage**: the cable `(x ⊗ 1)(1 ⊗ q)` after a state of `B C` placed before `D` is the
state followed by `x` on `B C E`, beside `D`, after `q`. -/
theorem heq_state_cable {A B C D E N : List (Fin R.letters)} {u : R.OMap [] (B ++ C)}
    {x : R.OMap (C ++ E) (N ++ C)} {q : R.OMap (D ++ E) (E ++ D)} (hu : R.OBimod laws u) (hx : R.OBimod laws x)
    (hq : R.OBimod laws q) :
    HEq (ocomp laws (otensor laws (oid laws (A ++ B)) (ocomp laws
        (ocast R (List.append_assoc C E D) (List.append_assoc N C D) (otensor laws x (oid laws D)))
        (otensor laws (oid laws C) q)))
        (ocast R rfl (by simp) (otensor laws (otensor laws (oid laws A) (otensor laws u (oid laws D))) (oid laws E))))
      (otensor laws (oid laws A) (ocomp laws (otensor laws (ocomp laws (otensor laws (oid laws B) x)
        (ocast R rfl (List.append_assoc B C E) (otensor laws u (oid laws E)))) (oid laws D)) q)) := by
  have hxD : R.OBimod laws
      (ocast R (List.append_assoc C E D) (List.append_assoc N C D) (otensor laws x (oid laws D))) :=
    obimod_ocast _ _ (obimod_otensor hx (obimod_oid laws _))
  have hcu : R.OBimod laws (ocast R rfl (List.append_assoc B C E) (otensor laws u (oid laws E))) :=
    obimod_ocast _ _ (obimod_otensor hu (obimod_oid laws _))
  have hBX : R.OBimod laws (otensor laws (oid laws B) (ocomp laws
      (ocast R (List.append_assoc C E D) (List.append_assoc N C D) (otensor laws x (oid laws D)))
      (otensor laws (oid laws C) q))) :=
    obimod_otensor (obimod_oid laws _) (obimod_ocomp hxD (obimod_otensor (obimod_oid laws _) hq))
  -- the state beside the passage `q`
  have c1 : HEq (ocomp laws (otensor laws (oid laws B) (otensor laws (oid laws C) q))
        (ocast R (u' := ([] ++ D) ++ E) (v' := B ++ (C ++ (D ++ E))) rfl (by simp)
          (otensor laws (otensor laws u (oid laws D)) (oid laws E))))
      (ocomp laws (otensor laws (ocast R rfl (List.append_assoc B C E) (otensor laws u (oid laws E)))
        (oid laws D)) q) := by
    have e_int : ocomp laws (otensor laws (oid laws (B ++ C)) q) (otensor laws u (oid laws (D ++ E))) =
        ocomp laws (otensor laws u (oid laws (E ++ D))) (otensor laws (oid laws []) q) := by
      rw [otensor_ocomp_obimod laws _ _ _ _ hu hq, ocomp_oid_left laws _ hu.1, ocomp_oid_right,
        otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _), ocomp_oid_right,
        ocomp_oid_left laws _ hq.1]
    refine (heq_ocomp (by simp) (by simp) (by simp) ((heq_otensor_assoc _ _ _).symm.trans
      (heq_otensor rfl rfl rfl rfl (heq_of_eq (otensor_oid_oid laws B C)) HEq.rfl))
      ((heq_ocast _ _ _).trans ((heq_otensor_assoc _ _ _).trans
        (heq_otensor rfl rfl rfl rfl HEq.rfl (heq_of_eq (otensor_oid_oid laws D E)))))).trans ?_
    refine (heq_of_eq e_int).trans ?_
    refine (heq_ocomp rfl rfl rfl HEq.rfl (heq_of_eq (oid_nil_otensor laws _ hq.1))).trans ?_
    refine heq_ocomp rfl (by simp) (by simp) ?_ HEq.rfl
    exact (heq_otensor rfl rfl rfl rfl HEq.rfl (heq_of_eq (otensor_oid_oid laws E D)).symm).trans
      ((heq_otensor_assoc _ _ _).symm.trans (heq_otensor rfl (by simp) rfl rfl (heq_ocast _ _ _).symm HEq.rfl))
  -- the cabled passage on the right
  have c2 : HEq (otensor laws (oid laws B)
        (ocast R (List.append_assoc C E D) (List.append_assoc N C D) (otensor laws x (oid laws D))))
      (otensor laws (otensor laws (oid laws B) x) (oid laws D)) :=
    (heq_otensor rfl rfl (by simp) (by simp) HEq.rfl (heq_ocast _ _ _)).trans (heq_otensor_assoc _ _ _).symm
  have core : HEq (ocomp laws (otensor laws (oid laws B) (ocomp laws
        (ocast R (List.append_assoc C E D) (List.append_assoc N C D) (otensor laws x (oid laws D)))
        (otensor laws (oid laws C) q)))
        (ocast R (u' := ([] ++ D) ++ E) (v' := B ++ (C ++ (D ++ E))) rfl (by simp)
          (otensor laws (otensor laws u (oid laws D)) (oid laws E))))
      (ocomp laws (otensor laws (ocomp laws (otensor laws (oid laws B) x)
        (ocast R rfl (List.append_assoc B C E) (otensor laws u (oid laws E)))) (oid laws D)) q) := by
    rw [otensor_oid_ocomp _ _ _ hxD, ← ocomp_assoc]
    refine (heq_ocomp (by simp) (by simp) (by simp) c2 c1).trans ?_
    rw [ocomp_assoc, ← otensor_ocomp_oid _ _ _ hcu]
  have hfR : HEq (ocast R (u' := (A ++ ([] ++ D)) ++ E) (v' := (A ++ B) ++ (C ++ (D ++ E))) rfl (by simp)
        (otensor laws (otensor laws (oid laws A) (otensor laws u (oid laws D))) (oid laws E)))
      (otensor laws (oid laws A) (ocast R (u' := ([] ++ D) ++ E) (v' := B ++ (C ++ (D ++ E))) rfl (by simp)
        (otensor laws (otensor laws u (oid laws D)) (oid laws E)))) :=
    (heq_ocast _ _ _).trans ((heq_otensor_assoc _ _ _).trans
      (heq_otensor rfl rfl rfl (by simp) HEq.rfl (heq_ocast _ _ _).symm))
  refine (heq_ocomp (by simp) (by simp) (by simp)
    ((heq_otensor rfl rfl rfl rfl (heq_of_eq (otensor_oid_oid laws A B)).symm HEq.rfl).trans
      (heq_otensor_assoc _ _ _)) hfR).trans ?_
  rw [← otensor_oid_ocomp _ _ _ hBX]
  exact heq_otensor rfl rfl (by simp) (by simp) HEq.rfl core

omit W in
/-- **The nested cap of a joined word against a state of its second part**: the dual of the state beside the cap of the
first part. -/
theorem heq_capWord_append_state {A B : List (Fin R.letters)} {s : R.OMap [] B} (hs : R.OBimod laws s) :
    HEq (ocomp laws (capWord laws (A ++ B))
        (otensor laws (oid laws (R.revDual (A ++ B))) (otensor laws (oid laws A) s)))
      (otensor laws (stateDual (laws := laws) s) (capWord laws A)) := by
  have hcA := obimod_capWord laws A
  have hsD := obimod_stateDual hs
  -- the identity of the dual word, split
  have hI : HEq (otensor laws (oid laws (R.revDual (A ++ B))) (otensor laws (oid laws A) s))
      (otensor laws (oid laws (R.revDual B)) (otensor laws (oid laws (R.revDual A ++ A)) s)) := by
    refine (heq_otensor (revDual_append A B) (revDual_append A B) rfl rfl (heq_oid (revDual_append A B))
      HEq.rfl).trans ?_
    refine (heq_otensor rfl rfl rfl rfl (heq_of_eq (otensor_oid_oid laws _ _)).symm HEq.rfl).trans ?_
    refine (heq_otensor_assoc _ _ _).trans (heq_otensor rfl rfl (by simp) (by simp) HEq.rfl ?_)
    exact (heq_otensor_assoc _ _ _).symm.trans (heq_otensor rfl rfl rfl rfl (heq_of_eq (otensor_oid_oid laws _ _))
      HEq.rfl)
  -- the cap of `A` beside the state, in both orders
  have e1 : ocomp laws (otensor laws (capWord laws A) (oid laws B)) (otensor laws (oid laws (R.revDual A ++ A)) s) =
      ocomp laws (otensor laws (oid laws []) s) (otensor laws (capWord laws A) (oid laws [])) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _), ocomp_oid_right,
      ocomp_oid_left laws _ hs.1, otensor_ocomp_obimod laws _ _ _ _ hcA hs, ocomp_oid_left laws _ hcA.1,
      ocomp_oid_right]
  have e2 : ocomp laws (otensor laws (stateDual (laws := laws) s) (oid laws []))
      (otensor laws (oid laws (R.revDual B)) (capWord laws A)) =
        otensor laws (stateDual (laws := laws) s) (capWord laws A) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _), ocomp_oid_right,
      ocomp_oid_left laws _ hcA.1]
  refine (heq_ocomp (by simp [revDual_append]) (by simp [revDual_append]) rfl (capWord_append A B) hI).trans ?_
  rw [← ocomp_assoc, ← otensor_oid_ocomp _ _ _ (obimod_otensor hcA (obimod_oid laws _)), e1,
    otensor_oid_ocomp _ _ _ (obimod_otensor (obimod_oid laws _) hs), ocomp_assoc]
  refine HEq.trans ?_ (heq_of_eq e2)
  refine heq_ocomp (by simp) (by simp) (by simp) ?_ (heq_otensor rfl rfl (by simp) rfl HEq.rfl
    ((heq_of_eq (otensor_oid_nil laws _ hcA.1)).trans (heq_ocast _ _ _)))
  refine HEq.trans ?_ ((heq_of_eq (otensor_oid_nil laws _ hsD.1)).trans (heq_ocast _ _ _)).symm
  unfold stateDual
  refine heq_ocomp (by simp) rfl rfl HEq.rfl ?_
  exact (heq_otensor rfl rfl rfl rfl HEq.rfl (heq_of_eq (oid_nil_otensor laws _ hs.1))).trans (heq_ocast _ _ _).symm

omit W in
/-- **The nested cap after a state inserted in the middle of a word** is the nested cap of the word without the
middle part after the dual of the state, inserted in the middle of the dual word. -/
theorem capWord_insert_state {A B C : List (Fin R.letters)} {s : R.OMap [] B} (hs : R.OBimod laws s) :
    HEq (ocomp laws (capWord laws ((A ++ B) ++ C))
        (otensor laws (oid laws (R.revDual ((A ++ B) ++ C))) (otensor laws (otensor laws (oid laws A) s) (oid laws C))))
      (ocomp laws (capWord laws (A ++ C)) (otensor laws (ocast R (u' := R.revDual ((A ++ B) ++ C))
        (v' := R.revDual (A ++ C)) (by simp [revDual_append]) (by simp [revDual_append])
        (otensor laws (oid laws (R.revDual C)) (otensor laws (stateDual (laws := laws) s) (oid laws (R.revDual A)))))
        (oid laws (A ++ C)))) := by
  have hcA := obimod_capWord laws A
  have hcAB := obimod_capWord laws (A ++ B)
  have hsD := obimod_stateDual hs
  have hAs : R.OBimod laws (otensor laws (oid laws (R.revDual (A ++ B))) (otensor laws (oid laws A) s)) :=
    obimod_otensor (obimod_oid laws _) (obimod_otensor (obimod_oid laws _) hs)
  have hsA : R.OBimod laws (otensor laws (stateDual (laws := laws) s) (oid laws (R.revDual A ++ A)) :
      R.OMap (R.revDual B ++ (R.revDual A ++ A)) ([] ++ (R.revDual A ++ A))) :=
    obimod_otensor hsD (obimod_oid laws _)
  -- the left side: the cap of `A B` against the state, inside the cap of `C`
  have hL : HEq (ocomp laws (capWord laws ((A ++ B) ++ C))
        (otensor laws (oid laws (R.revDual ((A ++ B) ++ C))) (otensor laws (otensor laws (oid laws A) s) (oid laws C))))
      (ocomp laws (capWord laws C) (otensor laws (oid laws (R.revDual C))
        (otensor laws (otensor laws (stateDual (laws := laws) s) (capWord laws A)) (oid laws C)))) := by
    have hI : HEq (otensor laws (oid laws (R.revDual ((A ++ B) ++ C)))
          (otensor laws (otensor laws (oid laws A) s) (oid laws C)))
        (otensor laws (oid laws (R.revDual C)) (otensor laws (otensor laws (oid laws (R.revDual (A ++ B)))
          (otensor laws (oid laws A) s)) (oid laws C))) := by
      refine (heq_otensor (revDual_append _ _) (revDual_append _ _) rfl rfl (heq_oid (revDual_append _ _))
        HEq.rfl).trans ?_
      refine (heq_otensor rfl rfl rfl rfl (heq_of_eq (otensor_oid_oid laws _ _)).symm HEq.rfl).trans ?_
      refine (heq_otensor_assoc _ _ _).trans (heq_otensor rfl rfl (by simp) (by simp) HEq.rfl ?_)
      exact (heq_otensor_assoc _ _ _).symm
    refine (heq_ocomp (by simp [revDual_append]) (by simp [revDual_append]) rfl (capWord_append (A ++ B) C)
      hI).trans ?_
    rw [← ocomp_assoc, ← otensor_oid_ocomp _ _ _ (obimod_otensor hcAB (obimod_oid laws _)),
      ← otensor_ocomp_oid _ _ _ hAs]
    have h0 : R.revDual (A ++ B) ++ (A ++ []) = R.revDual B ++ (R.revDual A ++ A) := by simp [revDual_append]
    have hin : HEq (otensor laws (ocomp laws (capWord laws (A ++ B))
          (otensor laws (oid laws (R.revDual (A ++ B))) (otensor laws (oid laws A) s))) (oid laws C))
        (otensor laws (otensor laws (stateDual (laws := laws) s) (capWord laws A)) (oid laws C)) :=
      heq_otensor h0 rfl rfl rfl (heq_capWord_append_state (A := A) hs) HEq.rfl
    exact heq_ocomp (congrArg (R.revDual C ++ ·) (congrArg (· ++ C) h0)) rfl rfl HEq.rfl
      (heq_otensor rfl rfl (congrArg (· ++ C) h0) rfl HEq.rfl hin)
  -- the right side: the dual of the state beside the cap of `A`, inside the cap of `C`
  have e : ocomp laws (capWord laws A) (otensor laws (stateDual (laws := laws) s) (oid laws (R.revDual A ++ A)) :
        R.OMap (R.revDual B ++ (R.revDual A ++ A)) ([] ++ (R.revDual A ++ A))) =
      otensor laws (stateDual (laws := laws) s) (capWord laws A) := by
    have h := otensor_ocomp_obimod laws (oid laws []) (capWord laws A) (stateDual (laws := laws) s)
      (oid laws (R.revDual A ++ A)) hsD hcA
    rw [oid_nil_otensor laws _ hcA.1, ocomp_oid_left laws _ hsD.1, ocomp_oid_right] at h
    exact h
  have hR : HEq (ocomp laws (capWord laws (A ++ C)) (otensor laws (ocast R (u' := R.revDual ((A ++ B) ++ C))
        (v' := R.revDual (A ++ C)) (by simp [revDual_append]) (by simp [revDual_append])
        (otensor laws (oid laws (R.revDual C)) (otensor laws (stateDual (laws := laws) s) (oid laws (R.revDual A)))))
        (oid laws (A ++ C))))
      (ocomp laws (capWord laws C) (otensor laws (oid laws (R.revDual C))
        (otensor laws (otensor laws (stateDual (laws := laws) s) (capWord laws A)) (oid laws C)))) := by
    have hI : HEq (otensor laws (ocast R (u' := R.revDual ((A ++ B) ++ C))
          (v' := R.revDual (A ++ C)) (by simp [revDual_append]) (by simp [revDual_append])
          (otensor laws (oid laws (R.revDual C)) (otensor laws (stateDual (laws := laws) s) (oid laws (R.revDual A)))))
          (oid laws (A ++ C)))
        (otensor laws (oid laws (R.revDual C)) (otensor laws (otensor laws (stateDual (laws := laws) s)
          (oid laws (R.revDual A ++ A))) (oid laws C))) := by
      have hu : R.revDual ((A ++ B) ++ C) = R.revDual C ++ (R.revDual B ++ R.revDual A) := by
        simp [revDual_append]
      have hv : R.revDual (A ++ C) = R.revDual C ++ ([] ++ R.revDual A) := by simp [revDual_append]
      have hu2 : (R.revDual B ++ R.revDual A) ++ (A ++ C) = (R.revDual B ++ (R.revDual A ++ A)) ++ C := by simp
      have hv2 : ([] ++ R.revDual A) ++ (A ++ C) = ([] ++ (R.revDual A ++ A)) ++ C := by simp
      have h3 : HEq (otensor laws (otensor laws (stateDual (laws := laws) s) (oid laws (R.revDual A)))
            (oid laws (A ++ C)))
          (otensor laws (otensor laws (stateDual (laws := laws) s) (oid laws (R.revDual A ++ A))) (oid laws C)) :=
        (heq_otensor_assoc _ _ _).trans ((heq_otensor rfl rfl (List.append_assoc _ _ _).symm
          (List.append_assoc _ _ _).symm HEq.rfl ((heq_of_eq (otensor_oid_oid laws _ _)).trans
            ((heq_oid (List.append_assoc _ _ _).symm).trans (heq_of_eq (otensor_oid_oid laws _ _).symm)))).trans
              (heq_otensor_assoc _ _ _).symm)
      exact (heq_otensor hu hv rfl rfl (heq_ocast _ _ _) HEq.rfl).trans ((heq_otensor_assoc _ _ _).trans
        (heq_otensor rfl rfl hu2 hv2 HEq.rfl h3))
    refine (heq_ocomp (by simp [revDual_append]) (by simp [revDual_append]) rfl (capWord_append A C) hI).trans ?_
    rw [← ocomp_assoc, ← otensor_oid_ocomp _ _ _ (obimod_otensor hcA (obimod_oid laws _)),
      ← otensor_ocomp_oid _ _ _ hsA]
    exact heq_ocomp rfl rfl rfl HEq.rfl (heq_otensor rfl rfl rfl rfl HEq.rfl
      (heq_otensor rfl rfl rfl rfl (heq_of_eq e) HEq.rfl))
  exact hL.trans hR.symm

omit W in
/-- **The bend of a state after a map on its source**: bending `X` by the nested cap of `B`, then composing with `f`,
is bending `(1 ⊗ g) X` by the nested cap of `B₀`, when `f` slides to `g` along the caps. -/
theorem bend_ocomp_right {A B B₀ : List (Fin R.letters)} (X : R.OMap [] (A ++ R.revDual B)) (f : R.OMap B₀ B)
    (g : R.OMap (R.revDual B) (R.revDual B₀)) (hX : R.OBimod laws X) (hf : R.OBimod laws f)
    (hfg : ocomp laws (capWord laws B) (otensor laws (oid laws (R.revDual B)) f) =
      ocomp laws (capWord laws B₀) (otensor laws g (oid laws B₀))) :
    ocomp laws (ocomp laws (otensor laws (oid laws A) (capWord laws B))
        (ocast R rfl (List.append_assoc A (R.revDual B) B) (otensor laws X (oid laws B)))) f =
      ocomp laws (otensor laws (oid laws A) (capWord laws B₀))
        (ocast R rfl (List.append_assoc A (R.revDual B₀) B₀)
          (otensor laws (ocomp laws (otensor laws (oid laws A) g) X) (oid laws B₀))) := by
  have hcB := obimod_capWord laws B
  have hcB₀ := obimod_capWord laws B₀
  -- the map on the source slides into the bent state
  have e1 : HEq (ocomp laws (ocast R rfl (List.append_assoc A (R.revDual B) B) (otensor laws X (oid laws B))) f)
      (ocomp laws (otensor laws (oid laws A) (otensor laws (oid laws (R.revDual B)) f))
        (ocast R rfl (List.append_assoc A (R.revDual B) B₀) (otensor laws X (oid laws B₀)))) := by
    have e : ocomp laws (otensor laws X (oid laws B)) (otensor laws (oid laws []) f) =
        ocomp laws (otensor laws (oid laws (A ++ R.revDual B)) f) (otensor laws X (oid laws B₀)) := by
      rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _), ocomp_oid_right,
        ocomp_oid_left laws _ hf.1, otensor_ocomp_obimod laws _ _ _ _ hX hf, ocomp_oid_left laws _ hX.1,
        ocomp_oid_right]
    refine (heq_ocomp rfl rfl (by simp) (heq_ocast _ _ _) (heq_of_eq (oid_nil_otensor laws _ hf.1)).symm).trans ?_
    refine (heq_of_eq e).trans ?_
    exact heq_ocomp rfl (by simp) (by simp) ((heq_otensor rfl rfl rfl rfl (heq_of_eq (otensor_oid_oid laws _ _)).symm
      HEq.rfl).trans (heq_otensor_assoc _ _ _)) (heq_ocast _ _ _).symm
  apply eq_of_heq
  rw [← ocomp_assoc]
  refine (heq_ocomp rfl rfl rfl HEq.rfl e1).trans ?_
  rw [ocomp_assoc, ← otensor_oid_ocomp _ _ _ hcB, hfg, otensor_oid_ocomp _ _ _ hcB₀, ← ocomp_assoc]
  refine heq_ocomp rfl rfl rfl HEq.rfl ?_
  refine (heq_ocomp rfl (by simp) (by simp) (heq_otensor_assoc _ _ _).symm (heq_ocast _ _ _)).trans ?_
  rw [← otensor_ocomp_oid _ _ _ hX]
  exact (heq_ocast _ _ _).symm

omit W in
/-- **A map after the bend of a state** is the bend of the state after the map. -/
theorem ocomp_bend_left {A A' B : List (Fin R.letters)} (X : R.OMap [] (A ++ R.revDual B)) (h : R.OMap A A')
    (hX : R.OBimod laws X) (hh : R.OBimod laws h) :
    ocomp laws (otensor laws h (oid laws [])) (ocomp laws (otensor laws (oid laws A) (capWord laws B))
        (ocast R rfl (List.append_assoc A (R.revDual B) B) (otensor laws X (oid laws B)))) =
      ocomp laws (otensor laws (oid laws A') (capWord laws B))
        (ocast R rfl (List.append_assoc A' (R.revDual B) B)
          (otensor laws (ocomp laws (otensor laws h (oid laws (R.revDual B))) X) (oid laws B))) := by
  have hcB := obimod_capWord laws B
  have e : ocomp laws (otensor laws h (oid laws [])) (otensor laws (oid laws A) (capWord laws B)) =
      ocomp laws (otensor laws (oid laws A') (capWord laws B)) (otensor laws h (oid laws (R.revDual B ++ B))) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _), ocomp_oid_right,
      ocomp_oid_left laws _ hcB.1, otensor_ocomp_obimod laws _ _ _ _ hh hcB, ocomp_oid_left laws _ hh.1,
      ocomp_oid_right]
  apply eq_of_heq
  rw [ocomp_assoc, e, ← ocomp_assoc]
  refine heq_ocomp rfl rfl rfl HEq.rfl ?_
  refine (heq_ocomp rfl (by simp) (by simp) ((heq_otensor rfl rfl rfl rfl HEq.rfl
    (heq_of_eq (otensor_oid_oid laws _ _)).symm).trans (heq_otensor_assoc _ _ _).symm) (heq_ocast _ _ _)).trans ?_
  rw [← otensor_ocomp_oid _ _ _ hX]
  exact (heq_ocast _ _ _).symm

end Unbend

omit W in
/-- Unbending respects heterogeneous equality along equalities of words. -/
theorem heq_unbendMap {T T' : List (Fin R.letters)} (h : T = T') {f : R.OMap T T} {f' : R.OMap T' T'}
    (hf : HEq f f') : HEq (unbendMap laws T f) (unbendMap laws T' f') := by
  subst h
  cases eq_of_heq hf
  rfl

/-- The placed state over a word of pieces is the units of `L` and `R` around the state. -/
theorem placeMidP_eq_otensor {p : ℕ} (ty : Fin p → W.T) (Lw M Rw : List (Fin p))
    (y : R.OMap [] (W.wword (M.map ty))) :
    W.placeMidP ty Lw M Rw y = ocast R (u' := []) (v' := W.wword ((Lw ++ M ++ Rw).map ty)) rfl (by simp [wword])
      (otensor laws (otensor laws (W.unitWord (Lw.map ty)) y) (W.unitWord (Rw.map ty))) := by
  apply eq_of_heq
  unfold placeMidP placeMid
  exact (heq_ocast _ _ _).trans ((heq_ocast _ _ _).trans (heq_ocast _ _ _).symm)

/-- The exterior state over a word of pieces is the unit of `M` between the identities of `L` and `R` after the
state. -/
theorem placeExtP_eq_ocomp {p : ℕ} (ty : Fin p → W.T) (Lw M Rw : List (Fin p))
    (y : R.OMap [] (W.wword ((Lw ++ Rw).map ty))) :
    W.placeExtP ty Lw M Rw y = ocomp laws (ocast R (u' := W.wword ((Lw ++ Rw).map ty))
      (v' := W.wword ((Lw ++ M ++ Rw).map ty)) (by simp [wword]) (by simp [wword])
      (otensor laws (otensor laws (oid laws (W.wword (Lw.map ty))) (W.unitWord (M.map ty)))
        (oid laws (W.wword (Rw.map ty))))) y := by
  apply eq_of_heq
  unfold placeExtP placeExt
  exact (heq_ocast _ _ _).trans (heq_ocomp rfl (by simp [wword]) (by simp [wword])
    ((heq_ocast _ _ _).trans (heq_ocast _ _ _).symm) (heq_ocast _ _ _))

/-! ### The gap equation -/

section Gap

variable {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base} {Ch : W.LocalCharts rd}

/-- **The action of a state is the left-linear, right-linear endomorphism whose unbending is the chart of the
state.** -/
theorem act_eq_of_pathChart_of_olin (snake : R.Snake) (U : List (Fin p)) {z : R.OMap [] (W.wword (U.map Ch.ty))}
    {B : R.OMap (U.map base) (U.map base)} (hB : R.LeftLinear B ∧ R.OLin laws B)
    (h : ocomp laws (W.pathChart Ch U) z = ocast R rfl (nflat_map base U) (unbendMap laws (U.map base) B)) :
    W.act Ch U z = B := by
  have hin : HEq (ocast R rfl (by simp [nflat] : R.nflat base U ++ U.map base =
        U.map base ++ (R.revDual (U.map base) ++ U.map base))
        (otensor laws (ocast R rfl (nflat_map base U) (unbendMap laws (U.map base) B)) (oid laws (U.map base))))
      (ocast R rfl (List.append_assoc (U.map base) (R.revDual (U.map base)) (U.map base))
        (otensor laws (unbendMap laws (U.map base) B) (oid laws (U.map base)))) :=
    (heq_ocast _ _ _).trans ((heq_otensor rfl (nflat_map base U).symm rfl rfl (heq_ocast _ _ _) HEq.rfl).trans
      (heq_ocast _ _ _).symm)
  apply eq_of_heq
  unfold act
  rw [h]
  refine (heq_ocast _ _ _).trans ?_
  refine (heq_ocomp rfl (by simp) rfl HEq.rfl hin).trans ?_
  rw [bend_unbendMap_of_olin laws snake _ _ hB]
  exact heq_ocast _ _ _

/-- **The action of a state is the endomorphism whose unbending is the chart of the state.** -/
theorem act_eq_of_pathChart (snake : R.Snake) (U : List (Fin p)) {z : R.OMap [] (W.wword (U.map Ch.ty))}
    {B : R.OMap (U.map base) (U.map base)} (hB : R.OBimod laws B)
    (h : ocomp laws (W.pathChart Ch U) z = ocast R rfl (nflat_map base U) (unbendMap laws (U.map base) B)) :
    W.act Ch U z = B :=
  act_eq_of_pathChart_of_olin snake U ⟨hB.1, hB.2.2⟩ h

variable (hW : W.Laws) (hC : Ch.Laws) (hrb : ∀ a, R.OBimod laws (rd a))
include hW hC hrb

/-- **The action of a placed state**: a projected state of the middle word, passing through the readers of `L` as the
state `x`, acts on `L M R` between the units as the action of `x` between the readers of `L` and of `R`. -/
theorem act_placeMid (hR : W.ReaderLaws rd) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a) (snake : R.Snake)
    (Lw M Rw : List (Fin p)) {x y : R.OMap [] (W.wword (M.map Ch.ty))} (hx : R.OBimod laws x)
    (hy : R.OBimod laws y) (hyπ : ocomp laws (W.projWord (M.map Ch.ty)) y = y)
    (hspec : ocomp laws (W.rpassWord rd Lw (M.map Ch.ty)) (otensor laws y (readerWord laws rd Lw)) =
      ocomp laws (otensor laws (readerWord laws rd Lw) x) (W.rpassWord rd Lw [])) :
    W.act Ch (Lw ++ M ++ Rw) (W.placeMidP Ch.ty Lw M Rw y) =
      ocast R (by simp) (by simp)
        (otensor laws (otensor laws (readerWord laws rd Lw) (W.act Ch M x)) (readerWord laws rd Rw)) := by
  have hΘL := obimod_readerWord_of laws hrb Lw
  have hΘR := obimod_readerWord_of laws hrb Rw
  have hA := obimod_act hW hC M hx
  have huL := obimod_unitWord hW (Lw.map Ch.ty)
  have huR := obimod_unitWord hW (Rw.map Ch.ty)
  have hLy : R.OBimod laws (otensor laws (W.unitWord (Lw.map Ch.ty)) y) := obimod_otensor huL hy
  -- the placed state is the unit of `R` after the unit of `L` beside the state
  have eP : W.placeMidP Ch.ty Lw M Rw y =
      ocomp laws (ocast R (u' := W.wword ((Lw ++ M).map Ch.ty)) (v' := W.wword ((Lw ++ M ++ Rw).map Ch.ty))
          (by simp) (by simp [wword])
          (otensor laws (oid laws (W.wword ((Lw ++ M).map Ch.ty))) (W.unitWord (Rw.map Ch.ty))))
        (ocast R (u' := []) (v' := W.wword ((Lw ++ M).map Ch.ty)) (by simp) (by simp [wword])
          (otensor laws (W.unitWord (Lw.map Ch.ty)) y)) := by
    have e1 : otensor laws (otensor laws (W.unitWord (Lw.map Ch.ty)) y) (W.unitWord (Rw.map Ch.ty)) =
        ocomp laws (otensor laws (oid laws (W.wword (Lw.map Ch.ty) ++ W.wword (M.map Ch.ty)))
          (W.unitWord (Rw.map Ch.ty))) (otensor laws (otensor laws (W.unitWord (Lw.map Ch.ty)) y) (oid laws [])) := by
      rw [otensor_ocomp_obimod laws _ _ _ _ hLy huR, ocomp_oid_left laws _ hLy.1, ocomp_oid_right]
    apply eq_of_heq
    rw [placeMidP_eq_otensor]
    refine (heq_ocast _ _ _).trans ((heq_of_eq e1).trans (heq_ocomp (by simp) (by simp [wword]) (by simp [wword])
      ((heq_otensor (by simp [wword]) (by simp [wword]) rfl rfl (heq_oid (by simp [wword])) HEq.rfl).trans
        (heq_ocast _ _ _).symm) ?_))
    exact (heq_of_eq (otensor_oid_nil laws _ hLy.1)).trans ((heq_ocast _ _ _).trans (heq_ocast _ _ _).symm)
  -- the unbending of the readers of `L` beside the action of `x` is the chart of `L M` on the left part
  have hU : HEq (unbendMap laws (Lw.map base ++ M.map base) (otensor laws (readerWord laws rd Lw) (W.act Ch M x)))
      (ocomp laws (W.pathChart Ch (Lw ++ M)) (ocast R (u' := []) (v' := W.wword ((Lw ++ M).map Ch.ty)) (by simp)
        (by simp [wword]) (otensor laws (W.unitWord (Lw.map Ch.ty)) y))) := by
    refine (unbendMap_otensor (laws := laws) _ _ hΘL hA).trans (HEq.trans ?_
      (pathChart_append_transport hW hC hrb hR hri Lw M hx hy hyπ hspec).symm)
    refine heq_ocomp rfl rfl rfl (heq_otensor rfl rfl rfl rfl HEq.rfl (heq_otensor rfl rfl rfl rfl ?_ HEq.rfl)) HEq.rfl
    exact (heq_ocast _ _ _).symm.trans (heq_of_eq (unbendMap_act hW hC snake M hx))
  have hY : HEq (otensor laws (oid laws ((Lw ++ M).map base)) (otensor laws (ocast R rfl (nflat_map base Rw)
        (unbendMap laws (Rw.map base) (readerWord laws rd Rw))) (oid laws (R.revDual ((Lw ++ M).map base)))))
      (otensor laws (oid laws (Lw.map base ++ M.map base)) (otensor laws (unbendMap laws (Rw.map base)
        (readerWord laws rd Rw)) (oid laws (R.revDual (Lw.map base ++ M.map base))))) :=
    heq_otensor (by simp) (by simp) (by simp) (by simp [nflat]) (heq_oid (by simp))
      (heq_otensor rfl rfl (by simp) (by simp) (heq_ocast _ _ _) (heq_oid (by simp)))
  refine act_eq_of_pathChart snake (Lw ++ M ++ Rw)
    (obimod_ocast _ _ (obimod_otensor (obimod_otensor hΘL hA) hΘR)) ?_
  rw [eP, ocomp_assoc]
  apply eq_of_heq
  refine (heq_ocomp rfl rfl (by simp [nflat, revDual]) (pathChart_append_unit hW hC hrb (Lw ++ M) Rw)
    HEq.rfl).trans ?_
  refine (heq_of_eq (ocomp_assoc laws _ _ _).symm).trans ?_
  refine HEq.trans ?_ ((heq_ocast _ _ _).trans ((heq_unbendMap (laws := laws) (by simp) (heq_ocast _ _ _)).trans
    (unbendMap_otensor (laws := laws) (Lw.map base ++ M.map base) (Rw.map base) (obimod_otensor hΘL hA) hΘR))).symm
  exact heq_ocomp rfl (by simp) (by simp [nflat]) hY hU.symm

/-- **The gap equation**: a neutral state of the middle word at the atom `k` reached after `L`, transported to
`e` and placed between the units, acts as its own action between the readers of `L` and of `R`. -/
theorem act_gap (hR : W.ReaderLaws rd) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a) (snake : R.Snake)
    (htr : ∀ (L' : List (Fin p)) {e k : W.Atom}, W.trm rd e L' = some k → ∀ {U U' : List W.T}
      {f : R.OMap (W.wword U) (W.wword U')}, W.NeutralMap f → ocut R k.1 f = f →
        W.NeutralMap (W.transportPath Ch L' f) ∧ ocut R e.1 (W.transportPath Ch L' f) = W.transportPath Ch L' f ∧
          ocomp laws (W.rpassWord rd L' U') (otensor laws (W.transportPath Ch L' f) (readerWord laws rd L')) =
            ocomp laws (otensor laws (readerWord laws rd L') f) (W.rpassWord rd L' U))
    (Lw M Rw : List (Fin p)) {e k : W.Atom} (he : W.trm rd e Lw = some k)
    {x : R.OMap [] (W.wword (M.map Ch.ty))} (hx : W.NeutralMap (U := []) x) (hk : ocut R k.1 x = x) :
    ocut R e.1 (W.act Ch (Lw ++ M ++ Rw) (W.placeMidP Ch.ty Lw M Rw (W.transportPath Ch Lw (U := []) x))) =
      ocut R e.1 (ocast R (by simp) (by simp)
        (otensor laws (otensor laws (readerWord laws rd Lw) (W.act Ch M x)) (readerWord laws rd Rw))) := by
  obtain ⟨hneu, -, hspec⟩ := htr Lw he hx hk
  have hyπ : ocomp laws (W.projWord (M.map Ch.ty)) (W.transportPath Ch Lw (U := []) x) =
      W.transportPath Ch Lw (U := []) x := projWord_ocomp_of_neutral hW hneu
  congr 1
  exact act_placeMid hW hC hrb hR hri snake Lw M Rw hx.1 hneu.1 hyπ hspec

end Gap

/-! ### The exterior gap law -/

section Exterior

variable {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base} {Ch : W.LocalCharts rd}
  (hW : W.Laws) (hC : Ch.Laws) (hrb : ∀ a, R.OBimod laws (rd a))
include hW hC hrb

/-- **The dual of a passing state against the chart behind the unit of a word**: the chart of `R` behind the bent
readers of `M`, through the inverse passage back through the dual word of `M`, against the dual of a state of `M` that
every word of whole types passes, is the state beside the chart of `R`. -/
theorem stateDual_unitChart (snake : R.Snake) (M Rw : List (Fin p)) {s : R.OMap [] (M.map base)}
    (hs : R.OBimod laws s)
    (hsp : ∀ U : List W.T, ocomp laws (W.rpassWord rd M U)
      (ocast R (List.append_nil _) rfl (otensor laws (oid laws (W.wword U)) s)) = otensor laws s (W.projWord U)) :
    HEq (ocomp laws (otensor laws (oid laws (M.map base)) (otensor laws (oid laws (R.nflat base Rw))
          (stateDual (laws := laws) s)))
        (ocomp laws (otensor laws (oid laws (M.map base)) (ocomp laws (otensor laws (W.pathChart Ch Rw)
            (oid laws (R.revDual (M.map base)))) (oadj laws (W.passPhysWord (Rw.map Ch.ty) (R.revDual (M.map base))))))
          (ocast R rfl (List.append_assoc (M.map base) (R.revDual (M.map base)) (W.wword (Rw.map Ch.ty)))
            (otensor laws (unbendMap laws (M.map base) (readerWord laws rd M)) (oid laws (W.wword (Rw.map Ch.ty)))))))
      (otensor laws s (W.pathChart Ch Rw)) := by
  have hP := obimod_pathChart hW hC Rw
  have hπ := obimod_projWord hW (Rw.map Ch.ty)
  have hΘ := obimod_readerWord_of laws hrb M
  have hcup := obimod_cupWord laws (M.map base)
  have hq := obimod_passPhysWord hW (Rw.map Ch.ty) (R.revDual (M.map base))
  have hqa := obimod_oadj laws hq
  have hpM := obimod_passPhysWord hW (Rw.map Ch.ty) (M.map base)
  have hsD := obimod_stateDual hs
  have hA0 : R.OBimod laws (otensor laws (W.pathChart Ch Rw) (oid laws [])) := obimod_otensor hP (obimod_oid laws _)
  have hB0 : R.OBimod laws (otensor laws (oid laws (W.wword (Rw.map Ch.ty))) (stateDual (laws := laws) s)) :=
    obimod_otensor (obimod_oid laws _) hsD
  have hX1 : R.OBimod laws (ocomp laws (otensor laws (W.pathChart Ch Rw) (oid laws []))
      (ocomp laws (otensor laws (oid laws (W.wword (Rw.map Ch.ty))) (stateDual (laws := laws) s))
        (oadj laws (W.passPhysWord (Rw.map Ch.ty) (R.revDual (M.map base)))))) :=
    obimod_ocomp hA0 (obimod_ocomp hB0 hqa)
  have hYb : R.OBimod laws (ocomp laws (W.passPhysWord (Rw.map Ch.ty) (M.map base))
      (otensor laws (W.projWord (Rw.map Ch.ty)) (oid laws (M.map base)))) :=
    obimod_ocomp hpM (obimod_otensor hπ (obimod_oid laws _))
  -- the dual of the state on the dual leg commutes with the chart on the physical leg
  have eS1 : ocomp laws (otensor laws (oid laws (R.nflat base Rw)) (stateDual (laws := laws) s))
        (otensor laws (W.pathChart Ch Rw) (oid laws (R.revDual (M.map base)))) =
      ocomp laws (otensor laws (W.pathChart Ch Rw) (oid laws []))
        (otensor laws (oid laws (W.wword (Rw.map Ch.ty))) (stateDual (laws := laws) s)) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ hP hsD, ocomp_oid_left laws _ hP.1, ocomp_oid_right,
      otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _), ocomp_oid_right,
      ocomp_oid_left laws _ hsD.1]
  -- the inverse passage carries the range projection across, and the chart absorbs it
  have eqa : ocomp laws (oadj laws (W.passPhysWord (Rw.map Ch.ty) (R.revDual (M.map base))))
        (otensor laws (oid laws (R.revDual (M.map base))) (W.projWord (Rw.map Ch.ty))) =
      ocomp laws (otensor laws (W.projWord (Rw.map Ch.ty)) (oid laws (R.revDual (M.map base))))
        (oadj laws (W.passPhysWord (Rw.map Ch.ty) (R.revDual (M.map base)))) := by
    have h := congrArg (oadj laws) (passPhysWord_proj hW (Rw.map Ch.ty) (R.revDual (M.map base)))
    rw [oadj_ocomp, oadj_ocomp, oadj_otensor laws _ _ hπ.2.2 (leftComm_oid laws _),
      oadj_otensor laws _ _ (olin_oid _) hπ.2.1, oadj_projWord hW, oadj_oid] at h
    exact h.symm
  have eS2 : ocomp laws (otensor laws (oid laws (W.wword (Rw.map Ch.ty))) (stateDual (laws := laws) s))
        (otensor laws (W.projWord (Rw.map Ch.ty)) (oid laws (R.revDual (M.map base)))) =
      ocomp laws (otensor laws (W.projWord (Rw.map Ch.ty)) (oid laws []))
        (otensor laws (oid laws (W.wword (Rw.map Ch.ty))) (stateDual (laws := laws) s)) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ hπ hsD, ocomp_oid_left laws _ hπ.1, ocomp_oid_right,
      otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _), ocomp_oid_right,
      ocomp_oid_left laws _ hsD.1]
  have eA : ocomp laws (otensor laws (W.pathChart Ch Rw) (oid laws []))
        (otensor laws (W.projWord (Rw.map Ch.ty)) (oid laws [])) = otensor laws (W.pathChart Ch Rw) (oid laws []) := by
    rw [← otensor_ocomp_oid _ _ _ hπ, pathChart_proj hW hC Rw]
  have eπ : ocomp laws (otensor laws (W.pathChart Ch Rw) (oid laws []))
        (ocomp laws (otensor laws (oid laws (W.wword (Rw.map Ch.ty))) (stateDual (laws := laws) s))
          (oadj laws (W.passPhysWord (Rw.map Ch.ty) (R.revDual (M.map base))))) =
      ocomp laws (ocomp laws (otensor laws (W.pathChart Ch Rw) (oid laws []))
        (ocomp laws (otensor laws (oid laws (W.wword (Rw.map Ch.ty))) (stateDual (laws := laws) s))
          (oadj laws (W.passPhysWord (Rw.map Ch.ty) (R.revDual (M.map base))))))
        (otensor laws (oid laws (R.revDual (M.map base))) (W.projWord (Rw.map Ch.ty))) := by
    symm
    rw [← ocomp_assoc, ← ocomp_assoc, eqa,
      ocomp_assoc laws (otensor laws (oid laws (W.wword (Rw.map Ch.ty))) (stateDual (laws := laws) s)), eS2,
      ← ocomp_assoc laws (otensor laws (W.projWord (Rw.map Ch.ty)) (oid laws [])),
      ocomp_assoc laws (otensor laws (W.pathChart Ch Rw) (oid laws [])) (otensor laws (W.projWord (Rw.map Ch.ty))
        (oid laws [])), eA]
  -- the bent readers of `M` beside the range projection
  have hC0 : ocomp laws (otensor laws (oid laws (M.map base)) (otensor laws (oid laws (R.revDual (M.map base)))
        (W.projWord (Rw.map Ch.ty))))
        (ocast R rfl (List.append_assoc (M.map base) (R.revDual (M.map base)) (W.wword (Rw.map Ch.ty)))
          (otensor laws (unbendMap laws (M.map base) (readerWord laws rd M)) (oid laws (W.wword (Rw.map Ch.ty))))) =
      ocomp laws (otensor laws (readerWord laws rd M) (oid laws (R.revDual (M.map base) ++ W.wword (Rw.map Ch.ty))))
        (ocast R rfl (List.append_assoc (M.map base) (R.revDual (M.map base)) (W.wword (Rw.map Ch.ty)))
          (otensor laws (cupWord laws (M.map base)) (W.projWord (Rw.map Ch.ty)))) := by
    have hun := obimod_unbendMap laws _ hΘ
    have e1 : ocomp laws (otensor laws (oid laws (M.map base ++ R.revDual (M.map base))) (W.projWord (Rw.map Ch.ty)))
          (otensor laws (unbendMap laws (M.map base) (readerWord laws rd M)) (oid laws (W.wword (Rw.map Ch.ty)))) =
        ocomp laws (otensor laws (otensor laws (readerWord laws rd M) (oid laws (R.revDual (M.map base))))
          (oid laws (W.wword (Rw.map Ch.ty))))
          (otensor laws (cupWord laws (M.map base)) (W.projWord (Rw.map Ch.ty))) := by
      rw [otensor_ocomp_obimod laws _ _ _ _ hun hπ, ocomp_oid_left laws _ hun.1, ocomp_oid_right,
        otensor_ocomp_obimod laws _ _ _ _ hcup (obimod_oid laws _), ocomp_oid_left laws _ hπ.1]
      rfl
    apply eq_of_heq
    refine (heq_ocomp rfl (by simp) (by simp) ((heq_otensor_assoc _ _ _).symm.trans
      (heq_otensor rfl rfl rfl rfl (heq_of_eq (otensor_oid_oid laws _ _)) HEq.rfl)) (heq_ocast _ _ _)).trans ?_
    refine (heq_of_eq e1).trans ?_
    exact heq_ocomp rfl (by simp) (by simp) ((heq_otensor_assoc _ _ _).trans
      (heq_otensor rfl rfl rfl rfl HEq.rfl (heq_of_eq (otensor_oid_oid laws _ _)))) (heq_ocast _ _ _).symm
  -- the readers of `M` pass the rest on the physical leg of the bent readers
  have eΘ : ocomp laws (otensor laws (oid laws (M.map base))
        (ocomp laws (otensor laws (W.pathChart Ch Rw) (oid laws []))
          (ocomp laws (otensor laws (oid laws (W.wword (Rw.map Ch.ty))) (stateDual (laws := laws) s))
            (oadj laws (W.passPhysWord (Rw.map Ch.ty) (R.revDual (M.map base)))))))
        (otensor laws (readerWord laws rd M) (oid laws (R.revDual (M.map base) ++ W.wword (Rw.map Ch.ty)))) =
      ocomp laws (otensor laws (readerWord laws rd M) (oid laws (R.nflat base Rw ++ [])))
        (otensor laws (oid laws (M.map base)) (ocomp laws (otensor laws (W.pathChart Ch Rw) (oid laws []))
          (ocomp laws (otensor laws (oid laws (W.wword (Rw.map Ch.ty))) (stateDual (laws := laws) s))
            (oadj laws (W.passPhysWord (Rw.map Ch.ty) (R.revDual (M.map base))))))) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ hΘ hX1, ocomp_oid_left laws _ hΘ.1, ocomp_oid_right,
      otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _), ocomp_oid_right,
      ocomp_oid_left laws _ hX1.1]
  rw [ocomp_assoc, ← otensor_oid_ocomp _ _ _ (obimod_otensor (obimod_oid laws _) hsD), ocomp_assoc, eS1,
    ← ocomp_assoc, eπ, otensor_oid_ocomp _ _ _ hX1, ← ocomp_assoc, hC0, ocomp_assoc, eΘ, ← ocomp_assoc]
  -- the passage before the cup of `M`, then the snake of the state
  have hD : HEq (ocomp laws (otensor laws (oid laws (W.wword (Rw.map Ch.ty) ++ M.map base))
        (stateDual (laws := laws) s)) (ocast R (List.append_nil (W.wword (Rw.map Ch.ty)))
          (List.append_assoc (W.wword (Rw.map Ch.ty)) (M.map base) (R.revDual (M.map base))).symm
          (otensor laws (oid laws (W.wword (Rw.map Ch.ty))) (cupWord laws (M.map base)))))
      (otensor laws (oid laws (W.wword (Rw.map Ch.ty))) s) := by
    refine (heq_ocomp (List.append_nil _).symm (by simp) (by simp)
      ((heq_otensor rfl rfl rfl rfl (heq_of_eq (otensor_oid_oid laws _ _)).symm HEq.rfl).trans
        (heq_otensor_assoc _ _ _)) (heq_ocast _ _ _)).trans ?_
    rw [← otensor_oid_ocomp _ _ _ (obimod_otensor (obimod_oid laws _) hsD)]
    exact heq_otensor rfl rfl rfl (by simp) HEq.rfl (stateDual_cupWord snake hs)
  have eY : ocomp laws (otensor laws (oid laws (M.map base ++ W.wword (Rw.map Ch.ty))) (stateDual (laws := laws) s))
        (otensor laws (ocomp laws (W.passPhysWord (Rw.map Ch.ty) (M.map base))
          (otensor laws (W.projWord (Rw.map Ch.ty)) (oid laws (M.map base)))) (oid laws (R.revDual (M.map base)))) =
      ocomp laws (otensor laws (ocomp laws (W.passPhysWord (Rw.map Ch.ty) (M.map base))
          (otensor laws (W.projWord (Rw.map Ch.ty)) (oid laws (M.map base)))) (oid laws []))
        (otensor laws (oid laws (W.wword (Rw.map Ch.ty) ++ M.map base)) (stateDual (laws := laws) s)) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ hYb hsD, ocomp_oid_left laws _ hYb.1, ocomp_oid_right,
      otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _), ocomp_oid_right,
      ocomp_oid_left laws _ hsD.1]
  have hPY : R.OBimod laws (ocomp laws (otensor laws (oid laws (M.map base)) (W.pathChart Ch Rw))
      (ocomp laws (W.passPhysWord (Rw.map Ch.ty) (M.map base))
        (otensor laws (W.projWord (Rw.map Ch.ty)) (oid laws (M.map base))))) :=
    obimod_ocomp (obimod_otensor (obimod_oid laws _) hP) hYb
  have hIn : HEq (ocomp laws (otensor laws (oid laws (M.map base))
        (ocomp laws (otensor laws (W.pathChart Ch Rw) (oid laws [])) (ocomp laws
          (otensor laws (oid laws (W.wword (Rw.map Ch.ty))) (stateDual (laws := laws) s))
            (oadj laws (W.passPhysWord (Rw.map Ch.ty) (R.revDual (M.map base)))))))
        (ocast R rfl (List.append_assoc (M.map base) (R.revDual (M.map base)) (W.wword (Rw.map Ch.ty)))
          (otensor laws (cupWord laws (M.map base)) (W.projWord (Rw.map Ch.ty)))))
      (ocomp laws (otensor laws (oid laws (M.map base)) (W.pathChart Ch Rw))
        (ocomp laws (ocomp laws (W.passPhysWord (Rw.map Ch.ty) (M.map base))
          (otensor laws (W.projWord (Rw.map Ch.ty)) (oid laws (M.map base))))
          (otensor laws (oid laws (W.wword (Rw.map Ch.ty))) s))) := by
    rw [otensor_oid_ocomp _ _ _ hA0, otensor_oid_ocomp _ _ _ hB0, ← ocomp_assoc, ← ocomp_assoc]
    refine (heq_ocomp (by simp) (by simp) (by simp) (heq_otensor_assoc _ _ _).symm
      (heq_ocomp (by simp) (by simp) (by simp) ((heq_otensor_assoc _ _ _).symm.trans
        (heq_otensor rfl rfl rfl rfl (heq_of_eq (otensor_oid_oid laws _ _)) HEq.rfl))
        (passPhysWord_bent_map hW (Rw.map Ch.ty) (M.map base) hπ (projWord_idem hW _)))).trans ?_
    have eD : ocomp laws (otensor laws (oid laws (M.map base ++ W.wword (Rw.map Ch.ty))) (stateDual (laws := laws) s))
          (ocomp laws (otensor laws (ocomp laws (W.passPhysWord (Rw.map Ch.ty) (M.map base))
            (otensor laws (W.projWord (Rw.map Ch.ty)) (oid laws (M.map base)))) (oid laws (R.revDual (M.map base))))
            (ocast R (List.append_nil (W.wword (Rw.map Ch.ty)))
              (List.append_assoc (W.wword (Rw.map Ch.ty)) (M.map base) (R.revDual (M.map base))).symm
              (otensor laws (oid laws (W.wword (Rw.map Ch.ty))) (cupWord laws (M.map base))))) =
        ocomp laws (otensor laws (ocomp laws (W.passPhysWord (Rw.map Ch.ty) (M.map base))
            (otensor laws (W.projWord (Rw.map Ch.ty)) (oid laws (M.map base)))) (oid laws []))
          (ocomp laws (otensor laws (oid laws (W.wword (Rw.map Ch.ty) ++ M.map base)) (stateDual (laws := laws) s))
            (ocast R (List.append_nil (W.wword (Rw.map Ch.ty)))
              (List.append_assoc (W.wword (Rw.map Ch.ty)) (M.map base) (R.revDual (M.map base))).symm
              (otensor laws (oid laws (W.wword (Rw.map Ch.ty))) (cupWord laws (M.map base))))) := by
      rw [ocomp_assoc, eY, ← ocomp_assoc]
    rw [eD, ocomp_assoc, ← otensor_ocomp_oid _ _ _ hYb]
    refine (heq_ocomp (List.append_nil _).symm (by simp) (by simp)
      ((heq_of_eq (otensor_oid_nil laws _ hPY.1)).trans (heq_ocast _ _ _)) hD).trans ?_
    exact heq_of_eq (ocomp_assoc laws _ _ _).symm
  -- the readers of `M` and the passage of the word of `R` are the passage through the readers, which the state passes
  have e_a : ocomp laws (otensor laws (readerWord laws rd M) (oid laws (R.nflat base Rw)))
        (otensor laws (oid laws (M.map base)) (W.pathChart Ch Rw)) =
      ocomp laws (otensor laws (oid laws (M.map base)) (W.pathChart Ch Rw))
        (otensor laws (readerWord laws rd M) (oid laws (W.wword (Rw.map Ch.ty)))) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _), ocomp_oid_right,
      ocomp_oid_left laws _ hP.1, otensor_ocomp_obimod laws _ _ _ _ hΘ hP, ocomp_oid_left laws _ hΘ.1,
      ocomp_oid_right]
  have e_c : ocomp laws (otensor laws (W.projWord (Rw.map Ch.ty)) (oid laws (M.map base)))
        (otensor laws (oid laws (W.wword (Rw.map Ch.ty))) s) =
      ocomp laws (otensor laws (oid laws (W.wword (Rw.map Ch.ty))) s)
        (otensor laws (W.projWord (Rw.map Ch.ty)) (oid laws [])) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _), ocomp_oid_right,
      ocomp_oid_left laws _ hs.1, otensor_ocomp_obimod laws _ _ _ _ hπ hs, ocomp_oid_left laws _ hπ.1,
      ocomp_oid_right]
  have e_b : ocomp laws (otensor laws (readerWord laws rd M) (oid laws (W.wword (Rw.map Ch.ty))))
      (W.passPhysWord (Rw.map Ch.ty) (M.map base)) = W.rpassWord rd M (Rw.map Ch.ty) :=
    (rpassWord_eq hW hrb M _).symm
  have eFP1 : ocomp laws (otensor laws (readerWord laws rd M) (oid laws (R.nflat base Rw)))
        (ocomp laws (otensor laws (oid laws (M.map base)) (W.pathChart Ch Rw))
          (ocomp laws (ocomp laws (W.passPhysWord (Rw.map Ch.ty) (M.map base))
            (otensor laws (W.projWord (Rw.map Ch.ty)) (oid laws (M.map base))))
            (otensor laws (oid laws (W.wword (Rw.map Ch.ty))) s))) =
      ocomp laws (otensor laws (oid laws (M.map base)) (W.pathChart Ch Rw))
        (ocomp laws (ocomp laws (W.rpassWord rd M (Rw.map Ch.ty)) (otensor laws (oid laws (W.wword (Rw.map Ch.ty))) s))
          (otensor laws (W.projWord (Rw.map Ch.ty)) (oid laws []))) := by
    rw [← ocomp_assoc laws (W.passPhysWord (Rw.map Ch.ty) (M.map base)), e_c,
      ocomp_assoc laws (otensor laws (readerWord laws rd M) (oid laws (R.nflat base Rw))), e_a,
      ← ocomp_assoc laws (otensor laws (oid laws (M.map base)) (W.pathChart Ch Rw)),
      ocomp_assoc laws (otensor laws (readerWord laws rd M) (oid laws (W.wword (Rw.map Ch.ty)))), e_b,
      ocomp_assoc laws (W.rpassWord rd M (Rw.map Ch.ty))]
  have e_d : ocomp laws (otensor laws s (W.projWord (Rw.map Ch.ty))) (W.projWord (Rw.map Ch.ty)) =
      otensor laws s (W.projWord (Rw.map Ch.ty)) := by
    have h := otensor_ocomp_obimod laws s (W.projWord (Rw.map Ch.ty)) (oid laws []) (W.projWord (Rw.map Ch.ty))
      (obimod_oid laws []) hπ
    rw [ocomp_oid_right, projWord_idem hW, oid_nil_otensor laws _ hπ.1] at h
    exact h
  have e_e : ocomp laws (otensor laws (oid laws (M.map base)) (W.pathChart Ch Rw))
      (otensor laws s (W.projWord (Rw.map Ch.ty))) = otensor laws s (W.pathChart Ch Rw) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ hs hP, ocomp_oid_left laws _ hs.1, pathChart_proj hW hC Rw]
  have FP : HEq (ocomp laws (otensor laws (readerWord laws rd M) (oid laws (R.nflat base Rw)))
        (ocomp laws (otensor laws (oid laws (M.map base)) (W.pathChart Ch Rw))
          (ocomp laws (ocomp laws (W.passPhysWord (Rw.map Ch.ty) (M.map base))
            (otensor laws (W.projWord (Rw.map Ch.ty)) (oid laws (M.map base))))
            (otensor laws (oid laws (W.wword (Rw.map Ch.ty))) s))))
      (otensor laws s (W.pathChart Ch Rw)) := by
    refine (heq_of_eq eFP1).trans ((heq_ocomp (by simp) rfl rfl HEq.rfl (heq_ocomp (List.append_nil _) (by simp) rfl
      ((heq_ocomp (List.append_nil _) rfl rfl HEq.rfl (heq_ocast _ _ _).symm).trans (heq_of_eq (hsp _)))
      ((heq_of_eq (otensor_oid_nil laws _ hπ.1)).trans (heq_ocast _ _ _)))).trans ?_)
    rw [e_d, e_e]
  exact (heq_ocomp (by simp) (by simp) (by simp) (heq_otensor rfl rfl (by simp) (by simp) HEq.rfl (heq_oid (by simp)))
    hIn).trans FP

/-- **The chart of a path on an exterior state with the unit of a middle word**: the chart of `L M R` behind the unit
of `M` is the split of the chart of `L R` with the chart of `R` behind the bent readers of `M` in place of the chart
of `R`. -/
theorem pathChart_placeExt (Lw M Rw : List (Fin p)) :
    HEq (ocomp laws (W.pathChart Ch (Lw ++ M ++ Rw)) (ocast R (u' := W.wword ((Lw ++ Rw).map Ch.ty))
        (v' := W.wword ((Lw ++ M ++ Rw).map Ch.ty)) (by simp [wword]) (by simp [wword])
        (otensor laws (otensor laws (oid laws (W.wword (Lw.map Ch.ty))) (W.unitWord (M.map Ch.ty)))
          (oid laws (W.wword (Rw.map Ch.ty))))))
      (ocomp laws (otensor laws (oid laws (Lw.map base)) (ocomp laws (otensor laws
          (ocomp laws (otensor laws (oid laws (M.map base)) (ocomp laws (otensor laws (W.pathChart Ch Rw)
            (oid laws (R.revDual (M.map base)))) (oadj laws (W.passPhysWord (Rw.map Ch.ty) (R.revDual (M.map base))))))
            (ocast R rfl (List.append_assoc (M.map base) (R.revDual (M.map base)) (W.wword (Rw.map Ch.ty)))
              (otensor laws (unbendMap laws (M.map base) (readerWord laws rd M)) (oid laws (W.wword (Rw.map Ch.ty))))))
          (oid laws (R.revDual (Lw.map base))))
          (oadj laws (W.passPhysWord (Rw.map Ch.ty) (R.revDual (Lw.map base))))))
        (ocast R rfl (List.append_assoc (Lw.map base) (R.revDual (Lw.map base)) (W.wword (Rw.map Ch.ty)))
          (otensor laws (W.pathChart Ch Lw) (oid laws (W.wword (Rw.map Ch.ty)))))) := by
  have hPL := obimod_pathChart hW hC Lw
  have hPR := obimod_pathChart hW hC Rw
  have hPLM := obimod_pathChart hW hC (Lw ++ M)
  have hΘ := obimod_readerWord_of laws hrb M
  have hun := obimod_unbendMap laws _ hΘ
  have huM := obimod_unitWord hW (M.map Ch.ty)
  have hpL := obimod_passPhysWord hW (Rw.map Ch.ty) (R.revDual (Lw.map base))
  have hpM := obimod_passPhysWord hW (Rw.map Ch.ty) (R.revDual (M.map base))
  have hr : R.revDual ((Lw ++ M).map base) = R.revDual (M.map base) ++ R.revDual (Lw.map base) := by
    simp [revDual_append]
  -- the inverse passage back through the dual word of `L M` splits at `L`
  have hpp : HEq (oadj laws (W.passPhysWord (Rw.map Ch.ty) (R.revDual ((Lw ++ M).map base))))
      (ocomp laws (ocast R (List.append_assoc (R.revDual (M.map base)) (W.wword (Rw.map Ch.ty))
          (R.revDual (Lw.map base))) rfl
          (otensor laws (oadj laws (W.passPhysWord (Rw.map Ch.ty) (R.revDual (M.map base))))
            (oid laws (R.revDual (Lw.map base)))))
        (otensor laws (oid laws (R.revDual (M.map base)))
          (oadj laws (W.passPhysWord (Rw.map Ch.ty) (R.revDual (Lw.map base)))))) := by
    have e : oadj laws (ocomp laws (otensor laws (oid laws (R.revDual (M.map base)))
          (W.passPhysWord (Rw.map Ch.ty) (R.revDual (Lw.map base))))
          (ocast R rfl (List.append_assoc (R.revDual (M.map base)) (W.wword (Rw.map Ch.ty)) (R.revDual (Lw.map base)))
            (otensor laws (W.passPhysWord (Rw.map Ch.ty) (R.revDual (M.map base)))
              (oid laws (R.revDual (Lw.map base)))))) =
        ocomp laws (ocast R (List.append_assoc (R.revDual (M.map base)) (W.wword (Rw.map Ch.ty))
            (R.revDual (Lw.map base))) rfl
            (otensor laws (oadj laws (W.passPhysWord (Rw.map Ch.ty) (R.revDual (M.map base))))
              (oid laws (R.revDual (Lw.map base)))))
          (otensor laws (oid laws (R.revDual (M.map base)))
            (oadj laws (W.passPhysWord (Rw.map Ch.ty) (R.revDual (Lw.map base))))) := by
      rw [oadj_ocomp, ← ocast_oadj, oadj_otensor laws _ _ hpM.2.2 (leftComm_oid laws _),
        oadj_otensor laws _ _ (olin_oid _) hpL.2.1, oadj_oid, oadj_oid]
    refine (heq_oadj (by rw [hr]) (by rw [hr]) (congr_arg_heq (W.passPhysWord (Rw.map Ch.ty)) hr)).trans ?_
    refine (heq_oadj (by simp) (by simp)
      (heq_passPhysWord_append hW (Rw.map Ch.ty) (R.revDual (M.map base)) (R.revDual (Lw.map base)))).trans ?_
    exact heq_of_eq e
  have hXM : R.OBimod laws (ocomp laws (otensor laws (W.pathChart Ch Rw) (oid laws (R.revDual (M.map base))))
      (oadj laws (W.passPhysWord (Rw.map Ch.ty) (R.revDual (M.map base))))) :=
    obimod_ocomp (obimod_otensor hPR (obimod_oid laws _)) (obimod_oadj laws hpM)
  -- the passage of the chart of `R` back through the dual word of `L M` is the cable through `M`, then `L`
  have eXCD : ocomp laws (ocast R (List.append_assoc (R.revDual (M.map base)) (W.wword (Rw.map Ch.ty))
          (R.revDual (Lw.map base))) (List.append_assoc (R.nflat base Rw) (R.revDual (M.map base))
          (R.revDual (Lw.map base)))
          (otensor laws (ocomp laws (otensor laws (W.pathChart Ch Rw) (oid laws (R.revDual (M.map base))))
            (oadj laws (W.passPhysWord (Rw.map Ch.ty) (R.revDual (M.map base))))) (oid laws (R.revDual (Lw.map base)))))
        (otensor laws (oid laws (R.revDual (M.map base)))
          (oadj laws (W.passPhysWord (Rw.map Ch.ty) (R.revDual (Lw.map base))))) =
      ocomp laws (ocast R rfl (List.append_assoc (R.nflat base Rw) (R.revDual (M.map base)) (R.revDual (Lw.map base)))
          (otensor laws (otensor laws (W.pathChart Ch Rw) (oid laws (R.revDual (M.map base))))
            (oid laws (R.revDual (Lw.map base)))))
        (ocomp laws (ocast R (List.append_assoc (R.revDual (M.map base)) (W.wword (Rw.map Ch.ty))
            (R.revDual (Lw.map base))) rfl
            (otensor laws (oadj laws (W.passPhysWord (Rw.map Ch.ty) (R.revDual (M.map base))))
              (oid laws (R.revDual (Lw.map base)))))
          (otensor laws (oid laws (R.revDual (M.map base)))
            (oadj laws (W.passPhysWord (Rw.map Ch.ty) (R.revDual (Lw.map base)))))) := by
    rw [otensor_ocomp_oid _ _ _ (obimod_oadj laws hpM),
      ocast_ocomp laws (List.append_assoc (R.revDual (M.map base)) (W.wword (Rw.map Ch.ty)) (R.revDual (Lw.map base)))
        rfl (List.append_assoc (R.nflat base Rw) (R.revDual (M.map base)) (R.revDual (Lw.map base))), ← ocomp_assoc]
  have hX : HEq (ocomp laws (otensor laws (W.pathChart Ch Rw) (oid laws (R.revDual ((Lw ++ M).map base))))
        (oadj laws (W.passPhysWord (Rw.map Ch.ty) (R.revDual ((Lw ++ M).map base)))))
      (ocomp laws (ocast R (List.append_assoc (R.revDual (M.map base)) (W.wword (Rw.map Ch.ty))
          (R.revDual (Lw.map base))) (List.append_assoc (R.nflat base Rw) (R.revDual (M.map base))
          (R.revDual (Lw.map base)))
          (otensor laws (ocomp laws (otensor laws (W.pathChart Ch Rw) (oid laws (R.revDual (M.map base))))
            (oadj laws (W.passPhysWord (Rw.map Ch.ty) (R.revDual (M.map base))))) (oid laws (R.revDual (Lw.map base)))))
        (otensor laws (oid laws (R.revDual (M.map base)))
          (oadj laws (W.passPhysWord (Rw.map Ch.ty) (R.revDual (Lw.map base)))))) := by
    rw [eXCD]
    exact heq_ocomp (by simp only [hr, List.append_assoc]) (by simp only [hr, List.append_assoc]) (by rw [hr])
      ((heq_otensor rfl rfl hr hr HEq.rfl (heq_oid hr)).trans ((heq_otensor rfl rfl rfl rfl HEq.rfl
        (heq_of_eq (otensor_oid_oid laws _ _)).symm).trans ((heq_otensor_assoc _ _ _).symm.trans
          (heq_ocast _ _ _).symm))) hpp
  -- the unit of `M` between the charts of `L` and of `M`
  have hE : HEq (ocast R (u' := W.wword ((Lw ++ Rw).map Ch.ty)) (v' := W.wword ((Lw ++ M ++ Rw).map Ch.ty))
        (by simp [wword]) (by simp [wword])
        (otensor laws (otensor laws (oid laws (W.wword (Lw.map Ch.ty))) (W.unitWord (M.map Ch.ty)))
          (oid laws (W.wword (Rw.map Ch.ty)))))
      (otensor laws (ocast R (u' := W.wword (Lw.map Ch.ty)) (v' := W.wword ((Lw ++ M).map Ch.ty)) (by simp)
        (by simp [wword]) (otensor laws (oid laws (W.wword (Lw.map Ch.ty))) (W.unitWord (M.map Ch.ty))))
        (oid laws (W.wword (Rw.map Ch.ty)))) :=
    (heq_ocast _ _ _).trans (heq_otensor (by simp) (by simp [wword]) rfl rfl (heq_ocast _ _ _).symm HEq.rfl)
  have hFM : R.OBimod laws (ocast R (u' := W.wword (Lw.map Ch.ty)) (v' := W.wword ((Lw ++ M).map Ch.ty)) (by simp)
      (by simp [wword]) (otensor laws (oid laws (W.wword (Lw.map Ch.ty))) (W.unitWord (M.map Ch.ty)))) :=
    obimod_ocast _ _ (obimod_otensor (obimod_oid laws _) huM)
  have hU : R.OBimod laws (otensor laws (oid laws (Lw.map base)) (otensor laws (ocast R rfl (nflat_map base M)
      (unbendMap laws (M.map base) (readerWord laws rd M))) (oid laws (R.revDual (Lw.map base))))) :=
    obimod_otensor (obimod_oid laws _) (obimod_otensor (obimod_ocast _ _ hun) (obimod_oid laws _))
  have hCE : HEq (ocomp laws (ocast R rfl (List.append_assoc _ _ _)
        (otensor laws (W.pathChart Ch (Lw ++ M)) (oid laws (W.wword (Rw.map Ch.ty)))))
        (otensor laws (ocast R (u' := W.wword (Lw.map Ch.ty)) (v' := W.wword ((Lw ++ M).map Ch.ty)) (by simp)
          (by simp [wword]) (otensor laws (oid laws (W.wword (Lw.map Ch.ty))) (W.unitWord (M.map Ch.ty))))
          (oid laws (W.wword (Rw.map Ch.ty)))))
      (ocomp laws (ocast R (u' := (Lw.map base ++ ([] ++ R.revDual (Lw.map base))) ++ W.wword (Rw.map Ch.ty))
          (v' := (Lw.map base ++ M.map base) ++ (R.revDual (M.map base) ++ (R.revDual (Lw.map base) ++
            W.wword (Rw.map Ch.ty)))) rfl (by simp)
          (otensor laws (otensor laws (oid laws (Lw.map base)) (otensor laws
            (unbendMap laws (M.map base) (readerWord laws rd M)) (oid laws (R.revDual (Lw.map base)))))
            (oid laws (W.wword (Rw.map Ch.ty)))))
        (otensor laws (W.pathChart Ch Lw) (oid laws (W.wword (Rw.map Ch.ty))))) := by
    refine (heq_ocomp rfl rfl (by simp) (heq_ocast _ _ _) HEq.rfl).trans ?_
    refine (heq_of_eq (otensor_ocomp_oid _ _ _ hFM).symm).trans ?_
    refine (heq_otensor rfl (by simp [nflat, revDual_append]) rfl rfl (pathChart_append_unit hW hC hrb Lw M)
      HEq.rfl).trans ?_
    refine (heq_of_eq (otensor_ocomp_oid _ _ _ hPL)).trans ?_
    exact heq_ocomp rfl rfl (by simp [nflat]) ((heq_otensor rfl rfl rfl rfl
      (heq_otensor rfl rfl rfl rfl HEq.rfl (heq_otensor rfl rfl rfl rfl (heq_ocast _ _ _) HEq.rfl)) HEq.rfl).trans
        (heq_ocast _ _ _).symm) HEq.rfl
  refine (heq_ocomp (by simp [wword]) (by simp [wword]) (by simp [nflat, revDual])
    (pathChart_append hW hC (Lw ++ M) Rw) hE).trans ?_
  refine (heq_of_eq (ocomp_assoc laws _ _ _).symm).trans ?_
  refine (heq_ocomp rfl (by rw [hr]; simp) (by rw [hr]; simp) (heq_otensor (by simp) (by simp)
    (by simp only [hr, List.append_assoc]) (by rw [hr]) (heq_oid (by simp)) hX) hCE).trans ?_
  refine (heq_of_eq (ocomp_assoc laws _ _ _)).trans ?_
  exact heq_ocomp rfl (by simp) (by simp) (heq_state_cable hun hXM (obimod_oadj laws hpL)) (heq_ocast _ _ _).symm

/-- **The exterior placement against a passing state**: the chart of `L M R` on an exterior state with the unit of `M`,
with the dual of a passing state of `M` on the dual word, is the chart of `L R` on the exterior state with the state
inserted between the physical words of `L` and `R`. -/
theorem pathChart_placeExt_state (snake : R.Snake) (Lw M Rw : List (Fin p)) {s : R.OMap [] (M.map base)}
    (hs : R.OBimod laws s)
    (hsp : ∀ U : List W.T, ocomp laws (W.rpassWord rd M U)
      (ocast R (List.append_nil _) rfl (otensor laws (oid laws (W.wword U)) s)) = otensor laws s (W.projWord U)) :
    ocomp laws (otensor laws (oid laws ((Lw ++ M ++ Rw).map base)) (ocast R
        (u' := R.revDual ((Lw ++ M ++ Rw).map base)) (v' := R.revDual ((Lw ++ Rw).map base))
        (by simp [revDual_append]) (by simp [revDual_append])
        (otensor laws (oid laws (R.revDual (Rw.map base))) (otensor laws (stateDual (laws := laws) s)
          (oid laws (R.revDual (Lw.map base)))))))
      (ocomp laws (W.pathChart Ch (Lw ++ M ++ Rw)) (ocast R (u' := W.wword ((Lw ++ Rw).map Ch.ty))
        (v' := W.wword ((Lw ++ M ++ Rw).map Ch.ty)) (by simp [wword]) (by simp [wword])
        (otensor laws (otensor laws (oid laws (W.wword (Lw.map Ch.ty))) (W.unitWord (M.map Ch.ty)))
          (oid laws (W.wword (Rw.map Ch.ty)))))) =
    ocomp laws (otensor laws (ocast R (u' := (Lw ++ Rw).map base) (v' := (Lw ++ M ++ Rw).map base) (by simp)
        (by simp) (otensor laws (otensor laws (oid laws (Lw.map base)) s) (oid laws (Rw.map base))))
        (oid laws (R.revDual ((Lw ++ Rw).map base))))
      (W.pathChart Ch (Lw ++ Rw)) := by
  have hPL := obimod_pathChart hW hC Lw
  have hPR := obimod_pathChart hW hC Rw
  have hsD := obimod_stateDual hs
  have hpL := obimod_passPhysWord hW (Rw.map Ch.ty) (R.revDual (Lw.map base))
  have hΘ := obimod_readerWord_of laws hrb M
  have hun := obimod_unbendMap laws _ hΘ
  have hpM := obimod_passPhysWord hW (Rw.map Ch.ty) (R.revDual (M.map base))
  have hK : R.OBimod laws (ocomp laws (otensor laws (oid laws (M.map base)) (ocomp laws (otensor laws
      (W.pathChart Ch Rw) (oid laws (R.revDual (M.map base))))
        (oadj laws (W.passPhysWord (Rw.map Ch.ty) (R.revDual (M.map base))))))
      (ocast R rfl (List.append_assoc (M.map base) (R.revDual (M.map base)) (W.wword (Rw.map Ch.ty)))
        (otensor laws (unbendMap laws (M.map base) (readerWord laws rd M)) (oid laws (W.wword (Rw.map Ch.ty)))))) :=
    obimod_ocomp (obimod_otensor (obimod_oid laws _) (obimod_ocomp (obimod_otensor hPR (obimod_oid laws _))
      (obimod_oadj laws hpM))) (obimod_ocast _ _ (obimod_otensor hun (obimod_oid laws _)))
  have hX : R.OBimod laws (otensor laws (otensor laws (oid laws (M.map base)) (otensor laws (oid laws (R.nflat base Rw))
      (stateDual (laws := laws) s))) (oid laws (R.revDual (Lw.map base)))) :=
    obimod_otensor (obimod_otensor (obimod_oid laws _) (obimod_otensor (obimod_oid laws _) hsD)) (obimod_oid laws _)
  have hS1 : R.OBimod laws (otensor laws (otensor laws s (oid laws (R.nflat base Rw)))
      (oid laws (R.revDual (Lw.map base)))) :=
    obimod_otensor (obimod_otensor hs (obimod_oid laws _)) (obimod_oid laws _)
  -- list equalities of the words involved
  have hw0 : W.wword ((Lw ++ Rw).map Ch.ty) = W.wword (Lw.map Ch.ty) ++ W.wword (Rw.map Ch.ty) := by simp [wword]
  have hv1 : (Lw ++ M ++ Rw).map base ++ R.revDual ((Lw ++ M ++ Rw).map base) =
      Lw.map base ++ ((M.map base ++ (R.nflat base Rw ++ R.revDual (M.map base))) ++ R.revDual (Lw.map base)) := by
    simp [nflat, revDual_append]
  have hw1 : (Lw ++ M ++ Rw).map base ++ R.revDual ((Lw ++ Rw).map base) =
      Lw.map base ++ ((M.map base ++ (R.nflat base Rw ++ [])) ++ R.revDual (Lw.map base)) := by
    simp [nflat, revDual_append]
  have hv2 : (Lw ++ Rw).map base ++ R.revDual ((Lw ++ Rw).map base) =
      Lw.map base ++ (([] ++ R.nflat base Rw) ++ R.revDual (Lw.map base)) := by
    simp [nflat, revDual_append]
  have hw2 : (Lw ++ M ++ Rw).map base ++ R.revDual ((Lw ++ Rw).map base) =
      Lw.map base ++ ((M.map base ++ R.nflat base Rw) ++ R.revDual (Lw.map base)) := by
    simp [nflat, revDual_append]
  -- the dual of the state on the dual word, nested
  have hN1 : HEq (otensor laws (oid laws ((Lw ++ M ++ Rw).map base)) (ocast R
        (u' := R.revDual ((Lw ++ M ++ Rw).map base)) (v' := R.revDual ((Lw ++ Rw).map base))
        (by simp [revDual_append]) (by simp [revDual_append])
        (otensor laws (oid laws (R.revDual (Rw.map base))) (otensor laws (stateDual (laws := laws) s)
          (oid laws (R.revDual (Lw.map base)))))))
      (otensor laws (oid laws (Lw.map base)) (otensor laws (otensor laws (oid laws (M.map base))
        (otensor laws (oid laws (R.nflat base Rw)) (stateDual (laws := laws) s)))
          (oid laws (R.revDual (Lw.map base))))) := by
    have hY : HEq (otensor laws (oid laws ((Lw ++ M ++ Rw).map base)) (ocast R
          (u' := R.revDual ((Lw ++ M ++ Rw).map base)) (v' := R.revDual ((Lw ++ Rw).map base))
          (by simp [revDual_append]) (by simp [revDual_append])
          (otensor laws (oid laws (R.revDual (Rw.map base))) (otensor laws (stateDual (laws := laws) s)
            (oid laws (R.revDual (Lw.map base)))))))
        (otensor laws (oid laws (Lw.map base ++ (M.map base ++ R.nflat base Rw)))
          (otensor laws (stateDual (laws := laws) s) (oid laws (R.revDual (Lw.map base))))) := by
      have h1 : R.revDual ((Lw ++ M ++ Rw).map base) =
          R.revDual (Rw.map base) ++ (R.revDual (M.map base) ++ R.revDual (Lw.map base)) := by simp [revDual_append]
      have h2 : R.revDual ((Lw ++ Rw).map base) = R.revDual (Rw.map base) ++ ([] ++ R.revDual (Lw.map base)) := by
        simp [revDual_append]
      have h3 : (Lw ++ M ++ Rw).map base ++ R.revDual (Rw.map base) =
          Lw.map base ++ (M.map base ++ R.nflat base Rw) := by simp [nflat]
      refine (heq_otensor rfl rfl h1 h2 HEq.rfl (heq_ocast _ _ _)).trans ?_
      refine (heq_otensor_assoc _ _ _).symm.trans ?_
      exact heq_otensor h3 h3 rfl rfl ((heq_of_eq (otensor_oid_oid laws _ _)).trans (heq_oid h3)) HEq.rfl
    refine hY.trans ?_
    -- the nested identity with the dual of the state, regrouped
    have g1 : (R.nflat base Rw ++ R.revDual (M.map base)) ++ R.revDual (Lw.map base) =
        R.nflat base Rw ++ (R.revDual (M.map base) ++ R.revDual (Lw.map base)) := List.append_assoc _ _ _
    have g2 : (R.nflat base Rw ++ []) ++ R.revDual (Lw.map base) = R.nflat base Rw ++ ([] ++ R.revDual (Lw.map base)) :=
      List.append_assoc _ _ _
    have g3 : (M.map base ++ (R.nflat base Rw ++ R.revDual (M.map base))) ++ R.revDual (Lw.map base) =
        (M.map base ++ R.nflat base Rw) ++ (R.revDual (M.map base) ++ R.revDual (Lw.map base)) := by simp
    have g4 : (M.map base ++ (R.nflat base Rw ++ [])) ++ R.revDual (Lw.map base) =
        (M.map base ++ R.nflat base Rw) ++ ([] ++ R.revDual (Lw.map base)) := by simp
    have hin1 : HEq (otensor laws (otensor laws (oid laws (R.nflat base Rw)) (stateDual (laws := laws) s))
          (oid laws (R.revDual (Lw.map base))))
        (otensor laws (oid laws (R.nflat base Rw)) (otensor laws (stateDual (laws := laws) s)
          (oid laws (R.revDual (Lw.map base))))) := heq_otensor_assoc _ _ _
    have hin2 : HEq (otensor laws (otensor laws (oid laws (M.map base)) (otensor laws (oid laws (R.nflat base Rw))
          (stateDual (laws := laws) s))) (oid laws (R.revDual (Lw.map base))))
        (otensor laws (oid laws (M.map base ++ R.nflat base Rw)) (otensor laws (stateDual (laws := laws) s)
          (oid laws (R.revDual (Lw.map base))))) :=
      (heq_otensor_assoc _ _ _).trans ((heq_otensor rfl rfl g1 g2 HEq.rfl hin1).trans
        ((heq_otensor_assoc _ _ _).symm.trans (heq_otensor rfl rfl rfl rfl (heq_of_eq (otensor_oid_oid laws _ _))
          HEq.rfl)))
    refine HEq.symm ((heq_otensor rfl rfl g3 g4 HEq.rfl hin2).trans ?_)
    exact (heq_otensor_assoc _ _ _).symm.trans (heq_otensor rfl rfl rfl rfl (heq_of_eq (otensor_oid_oid laws _ _))
      HEq.rfl)
  -- the inserted state, nested
  have hN2 : HEq (otensor laws (ocast R (u' := (Lw ++ Rw).map base) (v' := (Lw ++ M ++ Rw).map base) (by simp)
        (by simp) (otensor laws (otensor laws (oid laws (Lw.map base)) s) (oid laws (Rw.map base))))
        (oid laws (R.revDual ((Lw ++ Rw).map base))))
      (otensor laws (oid laws (Lw.map base)) (otensor laws (otensor laws s (oid laws (R.nflat base Rw)))
        (oid laws (R.revDual (Lw.map base))))) := by
    have h1 : (Lw ++ Rw).map base = (Lw.map base ++ []) ++ Rw.map base := by simp
    have h2 : (Lw ++ M ++ Rw).map base = (Lw.map base ++ M.map base) ++ Rw.map base := by simp
    have h3 : R.revDual ((Lw ++ Rw).map base) = R.revDual (Rw.map base) ++ R.revDual (Lw.map base) := by
      simp [revDual_append]
    have h4 : Rw.map base ++ (R.revDual (Rw.map base) ++ R.revDual (Lw.map base)) =
        R.nflat base Rw ++ R.revDual (Lw.map base) := by simp [nflat]
    have h5 : [] ++ (Rw.map base ++ (R.revDual (Rw.map base) ++ R.revDual (Lw.map base))) =
        ([] ++ R.nflat base Rw) ++ R.revDual (Lw.map base) := by simp [nflat]
    have h6 : M.map base ++ (Rw.map base ++ (R.revDual (Rw.map base) ++ R.revDual (Lw.map base))) =
        (M.map base ++ R.nflat base Rw) ++ R.revDual (Lw.map base) := by simp [nflat]
    have hin : HEq (otensor laws s (oid laws (Rw.map base ++ (R.revDual (Rw.map base) ++ R.revDual (Lw.map base)))))
        (otensor laws (otensor laws s (oid laws (R.nflat base Rw))) (oid laws (R.revDual (Lw.map base)))) :=
      (heq_otensor rfl rfl h4 h4 HEq.rfl ((heq_oid h4).trans (heq_of_eq (otensor_oid_oid laws _ _)).symm)).trans
        (heq_otensor_assoc _ _ _).symm
    refine (heq_otensor h1 h2 h3 h3 (heq_ocast _ _ _) (heq_oid h3)).trans ?_
    refine (heq_otensor_assoc _ _ _).trans ?_
    refine (heq_otensor rfl rfl rfl rfl HEq.rfl (heq_of_eq (otensor_oid_oid laws _ _))).trans ?_
    exact (heq_otensor_assoc _ _ _).trans (heq_otensor rfl rfl h5 h6 HEq.rfl hin)
  have hv3 : (M.map base ++ (R.nflat base Rw ++ [])) ++ R.revDual (Lw.map base) =
      (M.map base ++ R.nflat base Rw) ++ R.revDual (Lw.map base) := by simp
  have hv5 : M.map base ++ (R.nflat base Rw ++ []) = M.map base ++ R.nflat base Rw := by simp
  have eSP : ocomp laws (otensor laws s (oid laws (R.nflat base Rw))) (W.pathChart Ch Rw) =
      otensor laws s (W.pathChart Ch Rw) := by
    have h := otensor_ocomp_obimod laws s (oid laws (R.nflat base Rw)) (oid laws []) (W.pathChart Ch Rw)
      (obimod_oid laws []) (obimod_oid laws _)
    rw [oid_nil_otensor laws _ hPR.1, ocomp_oid_right, ocomp_oid_left laws _ hPR.1] at h
    exact h
  -- the left side: the dual of the state meets the chart of `R` behind the bent readers of `M`
  have hL : HEq (ocomp laws (otensor laws (oid laws ((Lw ++ M ++ Rw).map base)) (ocast R
        (u' := R.revDual ((Lw ++ M ++ Rw).map base)) (v' := R.revDual ((Lw ++ Rw).map base))
        (by simp [revDual_append]) (by simp [revDual_append])
        (otensor laws (oid laws (R.revDual (Rw.map base))) (otensor laws (stateDual (laws := laws) s)
          (oid laws (R.revDual (Lw.map base)))))))
      (ocomp laws (W.pathChart Ch (Lw ++ M ++ Rw)) (ocast R (u' := W.wword ((Lw ++ Rw).map Ch.ty))
        (v' := W.wword ((Lw ++ M ++ Rw).map Ch.ty)) (by simp [wword]) (by simp [wword])
        (otensor laws (otensor laws (oid laws (W.wword (Lw.map Ch.ty))) (W.unitWord (M.map Ch.ty)))
          (oid laws (W.wword (Rw.map Ch.ty)))))))
      (ocomp laws (otensor laws (oid laws (Lw.map base)) (ocomp laws (otensor laws (otensor laws s
          (W.pathChart Ch Rw)) (oid laws (R.revDual (Lw.map base))))
          (oadj laws (W.passPhysWord (Rw.map Ch.ty) (R.revDual (Lw.map base))))))
        (ocast R rfl (List.append_assoc (Lw.map base) (R.revDual (Lw.map base)) (W.wword (Rw.map Ch.ty)))
          (otensor laws (W.pathChart Ch Lw) (oid laws (W.wword (Rw.map Ch.ty)))))) := by
    refine (heq_ocomp hw0 hv1 hw1 hN1 (pathChart_placeExt hW hC hrb Lw M Rw)).trans ?_
    rw [ocomp_assoc, ← otensor_oid_ocomp _ _ _ hX, ocomp_assoc, ← otensor_ocomp_oid _ _ _ hK]
    exact heq_ocomp rfl rfl (congrArg (Lw.map base ++ ·) hv3) (heq_otensor rfl rfl rfl hv3 HEq.rfl
      (heq_ocomp rfl rfl hv3 (heq_otensor rfl hv5 rfl rfl (stateDual_unitChart hW hC hrb snake M Rw hs hsp)
        HEq.rfl) HEq.rfl)) HEq.rfl
  -- the right side: the state beside the chart of `R`
  have hR : HEq (ocomp laws (otensor laws (ocast R (u' := (Lw ++ Rw).map base) (v' := (Lw ++ M ++ Rw).map base)
        (by simp) (by simp) (otensor laws (otensor laws (oid laws (Lw.map base)) s) (oid laws (Rw.map base))))
        (oid laws (R.revDual ((Lw ++ Rw).map base)))) (W.pathChart Ch (Lw ++ Rw)))
      (ocomp laws (otensor laws (oid laws (Lw.map base)) (ocomp laws (otensor laws (otensor laws s
          (W.pathChart Ch Rw)) (oid laws (R.revDual (Lw.map base))))
          (oadj laws (W.passPhysWord (Rw.map Ch.ty) (R.revDual (Lw.map base))))))
        (ocast R rfl (List.append_assoc (Lw.map base) (R.revDual (Lw.map base)) (W.wword (Rw.map Ch.ty)))
          (otensor laws (W.pathChart Ch Lw) (oid laws (W.wword (Rw.map Ch.ty)))))) := by
    refine (heq_ocomp hw0 hv2 hw2 hN2 (pathChart_append hW hC Lw Rw)).trans ?_
    rw [ocomp_assoc, ← otensor_oid_ocomp _ _ _ hS1, ocomp_assoc, ← otensor_ocomp_oid _ _ _ hPR]
    exact heq_ocomp rfl rfl rfl (heq_otensor rfl rfl rfl rfl HEq.rfl (heq_ocomp rfl rfl rfl
      (heq_otensor rfl rfl rfl rfl (heq_of_eq eSP) HEq.rfl) HEq.rfl)) HEq.rfl
  exact eq_of_heq (hL.trans hR.symm)

omit hW hC hrb in
/-- **The action of a state is the bend of its chart** by the nested cap of the physical word of the path. -/
theorem heq_act_bend (U : List (Fin p)) (x : R.OMap [] (W.wword (U.map Ch.ty))) :
    HEq (W.act Ch U x) (ocomp laws (otensor laws (oid laws (U.map base)) (capWord laws (U.map base)))
      (ocast R rfl (List.append_assoc (U.map base) (R.revDual (U.map base)) (U.map base))
        (otensor laws (ocast R rfl (nflat_map base U).symm (ocomp laws (W.pathChart Ch U) x))
          (oid laws (U.map base))))) := by
  unfold act
  refine (heq_ocast _ _ _).trans (heq_ocomp rfl rfl rfl HEq.rfl ((heq_ocast _ _ _).trans
    ((heq_otensor rfl (nflat_map base U).symm rfl rfl (heq_ocast _ _ _).symm HEq.rfl).trans (heq_ocast _ _ _).symm)))

/-- **The action on a placed exterior state intertwines the insertion of a passing state**: the action of the exterior
state with the unit of `M`, after inserting a state of `M` that every word of whole types passes, is the insertion
after the action of the exterior state. -/
theorem act_placeExt_insert (snake : R.Snake) (Lw M Rw : List (Fin p)) {s : R.OMap [] (M.map base)}
    (hs : R.OBimod laws s)
    (hsp : ∀ U : List W.T, ocomp laws (W.rpassWord rd M U)
      (ocast R (List.append_nil _) rfl (otensor laws (oid laws (W.wword U)) s)) = otensor laws s (W.projWord U))
    {y : R.OMap [] (W.wword ((Lw ++ Rw).map Ch.ty))} (hy : R.OBimod laws y) :
    ocomp laws (W.act Ch (Lw ++ M ++ Rw) (W.placeExtP Ch.ty Lw M Rw y))
        (ocast R (u' := (Lw ++ Rw).map base) (v' := (Lw ++ M ++ Rw).map base) (by simp) (by simp)
          (otensor laws (otensor laws (oid laws (Lw.map base)) s) (oid laws (Rw.map base)))) =
      ocomp laws (ocast R (u' := (Lw ++ Rw).map base) (v' := (Lw ++ M ++ Rw).map base) (by simp) (by simp)
          (otensor laws (otensor laws (oid laws (Lw.map base)) s) (oid laws (Rw.map base))))
        (W.act Ch (Lw ++ Rw) y) := by
  have hPLMR := obimod_pathChart hW hC (Lw ++ M ++ Rw)
  have hPLR := obimod_pathChart hW hC (Lw ++ Rw)
  have hsD := obimod_stateDual hs
  have hE : R.OBimod laws (ocast R (u' := W.wword ((Lw ++ Rw).map Ch.ty))
      (v' := W.wword ((Lw ++ M ++ Rw).map Ch.ty)) (by simp [wword]) (by simp [wword])
      (otensor laws (otensor laws (oid laws (W.wword (Lw.map Ch.ty))) (W.unitWord (M.map Ch.ty)))
        (oid laws (W.wword (Rw.map Ch.ty))))) :=
    obimod_ocast _ _ (obimod_otensor (obimod_otensor (obimod_oid laws _) (obimod_unitWord hW _)) (obimod_oid laws _))
  have hι : R.OBimod laws (ocast R (u' := (Lw ++ Rw).map base) (v' := (Lw ++ M ++ Rw).map base) (by simp) (by simp)
      (otensor laws (otensor laws (oid laws (Lw.map base)) s) (oid laws (Rw.map base)))) :=
    obimod_ocast _ _ (obimod_otensor (obimod_otensor (obimod_oid laws _) hs) (obimod_oid laws _))
  have hXz : R.OBimod laws (ocast R rfl (nflat_map base (Lw ++ M ++ Rw)).symm
      (ocomp laws (W.pathChart Ch (Lw ++ M ++ Rw)) (W.placeExtP Ch.ty Lw M Rw y))) := by
    rw [placeExtP_eq_ocomp]
    exact obimod_ocast _ _ (obimod_ocomp hPLMR (obimod_ocomp hE hy))
  have hXy : R.OBimod laws (ocast R rfl (nflat_map base (Lw ++ Rw)).symm (ocomp laws (W.pathChart Ch (Lw ++ Rw)) y)) :=
    obimod_ocast _ _ (obimod_ocomp hPLR hy)
  -- the inserted state slides along the nested caps to its dual on the dual word
  have hcap : ocomp laws (capWord laws ((Lw ++ M ++ Rw).map base))
        (otensor laws (oid laws (R.revDual ((Lw ++ M ++ Rw).map base))) (ocast R (u' := (Lw ++ Rw).map base)
          (v' := (Lw ++ M ++ Rw).map base) (by simp) (by simp)
          (otensor laws (otensor laws (oid laws (Lw.map base)) s) (oid laws (Rw.map base))))) =
      ocomp laws (capWord laws ((Lw ++ Rw).map base)) (otensor laws (ocast R
        (u' := R.revDual ((Lw ++ M ++ Rw).map base)) (v' := R.revDual ((Lw ++ Rw).map base))
        (by simp [revDual_append]) (by simp [revDual_append])
        (otensor laws (oid laws (R.revDual (Rw.map base))) (otensor laws (stateDual (laws := laws) s)
          (oid laws (R.revDual (Lw.map base)))))) (oid laws ((Lw ++ Rw).map base))) := by
    have hT' : (Lw ++ M ++ Rw).map base = (Lw.map base ++ M.map base) ++ Rw.map base := by simp
    have hT : (Lw ++ Rw).map base = Lw.map base ++ Rw.map base := by simp
    have hrT' := congrArg R.revDual hT'
    have hrT := congrArg R.revDual hT
    have h1 : (Lw ++ Rw).map base = (Lw.map base ++ []) ++ Rw.map base := by simp
    apply eq_of_heq
    refine (heq_ocomp (by rw [hrT', ← h1]) (by rw [hrT', hT']) rfl (congr_arg_heq (capWord laws) hT')
      (heq_otensor hrT' hrT' h1 hT' (heq_oid hrT') (heq_ocast _ _ _))).trans
      ((capWord_insert_state (A := Lw.map base) (B := M.map base) (C := Rw.map base) hs).trans ?_)
    exact HEq.symm (heq_ocomp (by rw [hrT', hT]) (by rw [hrT, hT]) rfl (congr_arg_heq (capWord laws) hT)
      (heq_otensor hrT' hrT hT hT ((heq_ocast _ _ _).trans (heq_ocast _ _ _).symm) (heq_oid hT)))
  -- the chart of the placed state against the dual of the state is the chart of the state after the insertion
  have hSig := pathChart_placeExt_state hW hC hrb snake Lw M Rw hs hsp
  have hSig' : ocomp laws (otensor laws (oid laws ((Lw ++ M ++ Rw).map base)) (ocast R
        (u' := R.revDual ((Lw ++ M ++ Rw).map base)) (v' := R.revDual ((Lw ++ Rw).map base))
        (by simp [revDual_append]) (by simp [revDual_append])
        (otensor laws (oid laws (R.revDual (Rw.map base))) (otensor laws (stateDual (laws := laws) s)
          (oid laws (R.revDual (Lw.map base)))))))
        (ocast R rfl (nflat_map base (Lw ++ M ++ Rw)).symm
          (ocomp laws (W.pathChart Ch (Lw ++ M ++ Rw)) (W.placeExtP Ch.ty Lw M Rw y))) =
      ocomp laws (otensor laws (ocast R (u' := (Lw ++ Rw).map base) (v' := (Lw ++ M ++ Rw).map base) (by simp)
          (by simp) (otensor laws (otensor laws (oid laws (Lw.map base)) s) (oid laws (Rw.map base))))
          (oid laws (R.revDual ((Lw ++ Rw).map base))))
        (ocast R rfl (nflat_map base (Lw ++ Rw)).symm (ocomp laws (W.pathChart Ch (Lw ++ Rw)) y)) := by
    have eP : ocomp laws (W.pathChart Ch (Lw ++ M ++ Rw)) (W.placeExtP Ch.ty Lw M Rw y) =
        ocomp laws (ocomp laws (W.pathChart Ch (Lw ++ M ++ Rw)) (ocast R (u' := W.wword ((Lw ++ Rw).map Ch.ty))
          (v' := W.wword ((Lw ++ M ++ Rw).map Ch.ty)) (by simp [wword]) (by simp [wword])
          (otensor laws (otensor laws (oid laws (W.wword (Lw.map Ch.ty))) (W.unitWord (M.map Ch.ty)))
            (oid laws (W.wword (Rw.map Ch.ty)))))) y := by
      rw [placeExtP_eq_ocomp]
      exact ocomp_assoc laws _ _ _
    apply eq_of_heq
    refine (heq_ocomp rfl rfl rfl HEq.rfl ((heq_ocast _ _ _).trans (heq_of_eq eP))).trans (HEq.trans ?_
      (heq_ocomp rfl rfl rfl HEq.rfl (heq_ocast _ _ _)).symm)
    exact heq_of_eq ((ocomp_assoc laws _ _ _).trans ((congrArg (fun F => ocomp laws F y) hSig).trans
      (ocomp_assoc laws _ _ _).symm))
  apply eq_of_heq
  refine (heq_ocomp rfl rfl (List.append_nil _).symm (heq_act_bend _ _) HEq.rfl).trans ?_
  rw [bend_ocomp_right _ _ _ hXz hι hcap, hSig']
  refine HEq.trans ?_ (heq_ocomp rfl (List.append_nil _).symm (List.append_nil _).symm
    ((heq_of_eq (otensor_oid_nil laws _ hι.1)).trans (heq_ocast _ _ _)).symm (heq_act_bend _ _)).symm
  rw [ocomp_bend_left _ _ hXy hι]

omit hC in
/-- **The mate of a reader passes the inverse passage of a word of whole types back through its dual letter.** -/
theorem oadj_passWord_mate (hR : W.ReaderLaws rd) (a : Fin p) (U : List W.T) :
    ocomp laws (oadj laws (W.passWord (R.dual (base a)) U))
        (otensor laws (mateLetter laws (base a) (rd a)) (oid laws (W.wword U))) =
      ocomp laws (otensor laws (oid laws (W.wword U)) (mateLetter laws (base a) (rd a)))
        (oadj laws (W.passWord (R.dual (base a)) U)) := by
  have hm : R.OBimod laws (mateLetter laws (base a) (rd a)) := obimod_mateLetter (hrb a)
  have hπ := obimod_projWord hW U
  have hmp := passWord_phys hW (R.dual (base a)) (mateLetter laws (base a) (rd a)) hm
    (fun t => pass_phys_of_proj hW _ _ hm t (hR.pass_mateReader t a)) U
  have hout : ocomp laws (oadj laws (W.passWord (R.dual (base a)) U))
      (otensor laws (oid laws [R.dual (base a)]) (W.projWord U)) = oadj laws (W.passWord (R.dual (base a)) U) := by
    have h := congrArg (oadj laws) (passWord_out hW (R.dual (base a)) U)
    rwa [oadj_ocomp, oadj_otensor laws _ _ (olin_oid _) hπ.2.1, oadj_oid, oadj_projWord hW] at h
  have hin : ocomp laws (otensor laws (W.projWord U) (oid laws [R.dual (base a)]))
      (oadj laws (W.passWord (R.dual (base a)) U)) = oadj laws (W.passWord (R.dual (base a)) U) := by
    have h := congrArg (oadj laws) (passWord_in hW (R.dual (base a)) U)
    rwa [oadj_ocomp, oadj_otensor laws _ _ hπ.2.2 (leftComm_oid laws _), oadj_oid, oadj_projWord hW] at h
  have e1 : ocomp laws (otensor laws (oid laws [R.dual (base a)]) (W.projWord U))
      (otensor laws (mateLetter laws (base a) (rd a)) (oid laws (W.wword U))) =
      ocomp laws (otensor laws (mateLetter laws (base a) (rd a)) (oid laws (W.wword U)))
        (otensor laws (oid laws [R.dual (base a)]) (W.projWord U)) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ hm hπ, ocomp_oid_left laws _ hm.1, ocomp_oid_right,
      otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _), ocomp_oid_right,
      ocomp_oid_left laws _ hπ.1]
  have e2 : ocomp laws (otensor laws (W.projWord U) (oid laws [R.dual (base a)]))
      (otensor laws (oid laws (W.wword U)) (mateLetter laws (base a) (rd a))) =
      ocomp laws (otensor laws (oid laws (W.wword U)) (mateLetter laws (base a) (rd a)))
        (otensor laws (W.projWord U) (oid laws [R.dual (base a)])) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _), ocomp_oid_right,
      ocomp_oid_left laws _ hm.1, otensor_ocomp_obimod laws _ _ _ _ hπ hm, ocomp_oid_left laws _ hπ.1,
      ocomp_oid_right]
  calc ocomp laws (oadj laws (W.passWord (R.dual (base a)) U))
        (otensor laws (mateLetter laws (base a) (rd a)) (oid laws (W.wword U)))
      = ocomp laws (oadj laws (W.passWord (R.dual (base a)) U)) (ocomp laws
          (otensor laws (mateLetter laws (base a) (rd a)) (oid laws (W.wword U)))
          (ocomp laws (W.passWord (R.dual (base a)) U) (oadj laws (W.passWord (R.dual (base a)) U)))) := by
        conv_lhs => rw [← hout]
        rw [← ocomp_assoc, e1, passWord_coisom hW]
    _ = ocomp laws (ocomp laws (oadj laws (W.passWord (R.dual (base a)) U)) (W.passWord (R.dual (base a)) U))
          (ocomp laws (otensor laws (oid laws (W.wword U)) (mateLetter laws (base a) (rd a)))
            (oadj laws (W.passWord (R.dual (base a)) U))) := by
        rw [ocomp_assoc laws (otensor laws (mateLetter laws (base a) (rd a)) (oid laws (W.wword U))), hmp,
          ← ocomp_assoc laws (W.passWord (R.dual (base a)) U), ocomp_assoc]
    _ = _ := by
        rw [passWord_isom hW, ocomp_assoc, e2, ← ocomp_assoc, hin]

omit hW in
/-- **The mate of the reader of a piece on the dual leg of its chart**: `(1 ⊗ Θ_a^∨) P_a = P_a`. -/
theorem mate_chart (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a) (snake : R.Snake) (a : Fin p) :
    ocomp laws (otensor laws (oid laws [base a]) (mateLetter laws (base a) (rd a))) (Ch.chart a) = Ch.chart a := by
  have hm : R.OBimod laws (mateLetter laws (base a) (rd a)) := obimod_mateLetter (hrb a)
  conv_lhs => rw [← hC.corner_chart a]
  rw [pieceCorner_eq_otensor_mate snake hrb a, ocomp_assoc, otensor_ocomp_obimod laws _ _ _ _ (hrb a) hm,
    ocomp_oid_left laws _ (hrb a).1, mateLetter_idem laws snake (hrb a) (hri a),
    ← pieceCorner_eq_otensor_mate snake hrb a, hC.corner_chart a]

omit hW hC hrb in
/-- The mates of a path on the dual legs of its nested word. -/
theorem heq_mateNest_cons (a : Fin p) (U : List (Fin p)) :
    HEq (ocast R (nflat_map base (a :: U)) (nflat_map base (a :: U))
        (otensor laws (oid laws ((a :: U).map base)) (mateWord laws rd (a :: U))))
      (otensor laws (oid laws [base a]) (otensor laws (ocast R (nflat_map base U) (nflat_map base U)
        (otensor laws (oid laws (U.map base)) (mateWord laws rd U))) (mateLetter laws (base a) (rd a)))) := by
  refine (heq_ocast _ _ _).trans ?_
  refine (heq_otensor rfl rfl (revDual_cons _ _) (revDual_cons _ _) HEq.rfl (heq_mateWord_cons laws a U)).trans ?_
  refine (heq_otensor rfl rfl rfl rfl (heq_of_eq (otensor_oid_oid laws [base a] (U.map base))).symm HEq.rfl).trans ?_
  refine (heq_otensor_assoc _ _ _).trans ?_
  refine heq_otensor rfl rfl (List.append_assoc _ _ _).symm (List.append_assoc _ _ _).symm HEq.rfl ?_
  exact (heq_otensor_assoc _ _ _).symm.trans (heq_otensor rfl rfl rfl rfl (heq_ocast _ _ _).symm HEq.rfl)

/-- **The mates of the readers of a path on its dual legs absorb the chart of the path**: `(1 ⊗ Θ_U^∨) P_U = P_U`. -/
theorem mateWord_pathChart (hR : W.ReaderLaws rd) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a) (snake : R.Snake) :
    ∀ U : List (Fin p), ocomp laws (ocast R (nflat_map base U) (nflat_map base U)
        (otensor laws (oid laws (U.map base)) (mateWord laws rd U))) (W.pathChart Ch U) = W.pathChart Ch U
  | [] => by
    show ocomp laws (otensor laws (oid laws []) (oid laws [])) (oid laws []) = oid laws []
    rw [otensor_oid_oid, ocomp_oid_right]
    rfl
  | a :: U => by
    have hT := obimod_pathTail hW hC a U
    have hPU := obimod_pathChart hW hC U
    have hmW := obimod_mateWord laws hrb U
    have hm : R.OBimod laws (mateLetter laws (base a) (rd a)) := obimod_mateLetter (hrb a)
    have hN : R.OBimod laws (ocast R (nflat_map base U) (nflat_map base U)
        (otensor laws (oid laws (U.map base)) (mateWord laws rd U))) :=
      obimod_ocast _ _ (obimod_otensor (obimod_oid laws _) hmW)
    have ih := mateWord_pathChart hR hri snake U
    -- the mates pass the tail of the chart
    have eL : ocomp laws (otensor laws (ocast R (nflat_map base U) (nflat_map base U)
          (otensor laws (oid laws (U.map base)) (mateWord laws rd U))) (mateLetter laws (base a) (rd a)))
          (pathTail Ch a U) =
        ocomp laws (otensor laws (W.pathChart Ch U) (mateLetter laws (base a) (rd a)))
          (oadj laws (W.passWord (R.dual (base a)) (U.map Ch.ty))) := by
      unfold pathTail
      rw [ocomp_assoc, otensor_ocomp_obimod laws _ _ _ _ hPU hm, ih, ocomp_oid_right]
    have eR : ocomp laws (pathTail Ch a U)
        (otensor laws (mateLetter laws (base a) (rd a)) (oid laws (W.wword (U.map Ch.ty)))) =
        ocomp laws (otensor laws (W.pathChart Ch U) (mateLetter laws (base a) (rd a)))
          (oadj laws (W.passWord (R.dual (base a)) (U.map Ch.ty))) := by
      unfold pathTail
      rw [← ocomp_assoc, oadj_passWord_mate hW hrb hR a (U.map Ch.ty), ocomp_assoc,
        otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _), ocomp_oid_right,
        ocomp_oid_left laws _ hm.1]
    -- the mate of the first piece on the dual leg of its chart
    have eC : ocomp laws (otensor laws (oid laws [base a]) (otensor laws (mateLetter laws (base a) (rd a))
          (oid laws (W.wword (U.map Ch.ty)))))
          (ocast R rfl (List.append_assoc [base a] [R.dual (base a)] (W.wword (U.map Ch.ty)))
            (otensor laws (Ch.chart a) (oid laws (W.wword (U.map Ch.ty))))) =
        ocast R rfl (List.append_assoc [base a] [R.dual (base a)] (W.wword (U.map Ch.ty)))
          (otensor laws (Ch.chart a) (oid laws (W.wword (U.map Ch.ty)))) := by
      apply eq_of_heq
      refine (heq_ocomp rfl (List.append_assoc _ _ _).symm (List.append_assoc _ _ _).symm
        (heq_otensor_assoc _ _ _).symm (heq_ocast _ _ _)).trans ?_
      rw [otensor_ocomp_obimod laws _ _ _ _ (hC.obimod_chart a) (obimod_oid laws _), mate_chart hC hrb hri snake a,
        ocomp_oid_right]
      exact (heq_ocast _ _ _).symm
    apply eq_of_heq
    refine (heq_ocomp (W.wword_cons _ _) (nflat_cons base a U) (nflat_cons base a U) (heq_mateNest_cons a U)
      (heq_pathChart_cons Ch a U)).trans ?_
    refine HEq.trans ?_ (heq_pathChart_cons Ch a U).symm
    apply heq_of_eq
    rw [ocomp_assoc, ← otensor_oid_ocomp _ _ _ (obimod_otensor hN hm), eL, ← eR, otensor_oid_ocomp _ _ _ hT,
      ← ocomp_assoc, eC]

/-- **The readers of a path absorb the action of a state on the left.** -/
theorem readerWord_act (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a) (snake : R.Snake) (U : List (Fin p))
    {x : R.OMap [] (W.wword (U.map Ch.ty))} (hx : R.OBimod laws x) :
    ocomp laws (readerWord laws rd U) (W.act Ch U x) = W.act Ch U x := by
  have hΘ := obimod_readerWord_of laws hrb U
  have hA := obimod_act hW hC U hx
  have e1 : unbendMap laws (U.map base) (ocomp laws (readerWord laws rd U) (W.act Ch U x)) =
      ocomp laws (otensor laws (readerWord laws rd U) (oid laws (R.revDual (U.map base))))
        (unbendMap laws (U.map base) (W.act Ch U x)) := by
    unfold unbendMap
    rw [otensor_ocomp_oid _ _ _ hA, ocomp_assoc]
  symm
  refine act_eq_of_pathChart snake U (obimod_ocomp hΘ hA) ?_
  rw [e1, ocast_ocomp laws rfl (nflat_map base U) (nflat_map base U), unbendMap_act hW hC snake U hx, ocomp_assoc,
    readerWord_pathChart hW hC hrb snake hri U]

/-- **The readers of a path absorb the action of a right-linear state on the right**: their mates on the dual word
absorb the chart of the path. -/
theorem act_readerWord_of_olin (hR : W.ReaderLaws rd) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a) (snake : R.Snake)
    (U : List (Fin p)) {x : R.OMap [] (W.wword (U.map Ch.ty))} (hx : R.OLin laws x) :
    ocomp laws (W.act Ch U x) (readerWord laws rd U) = W.act Ch U x := by
  have hΘ := obimod_readerWord_of laws hrb U
  have hAl := leftLinear_act (Ch := Ch) U x
  have hAr := olin_act hW hC U hx
  have hmW := obimod_mateWord laws hrb U
  have eInt : ocomp laws (otensor laws (W.act Ch U x) (oid laws (R.revDual (U.map base))))
      (otensor laws (oid laws (U.map base)) (mateWord laws rd U)) =
      ocomp laws (otensor laws (oid laws (U.map base)) (mateWord laws rd U))
        (otensor laws (W.act Ch U x) (oid laws (R.revDual (U.map base)))) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _), ocomp_oid_right,
      ocomp_oid_left laws _ hmW.1, otensor_ocomp laws _ _ _ _ hAr hmW.2.1, ocomp_oid_left laws _ hAl,
      ocomp_oid_right]
  have e2 : unbendMap laws (U.map base) (ocomp laws (W.act Ch U x) (readerWord laws rd U)) =
      ocomp laws (otensor laws (oid laws (U.map base)) (mateWord laws rd U))
        (unbendMap laws (U.map base) (W.act Ch U x)) := by
    unfold unbendMap
    rw [otensor_ocomp_oid _ _ _ hΘ, ← ocomp_assoc, ← mateWord_slide laws hrb snake U, ocomp_assoc, eInt,
      ← ocomp_assoc]
  symm
  refine act_eq_of_pathChart_of_olin snake U ⟨R.leftLinear_compNode laws hAl _, olin_ocomp hAr hΘ.2.2⟩ ?_
  rw [e2, ocast_ocomp laws rfl (nflat_map base U) (nflat_map base U), unbendMap_act_of_olin hW hC snake U hx,
    ocomp_assoc, mateWord_pathChart hW hC hrb hR hri snake U]

/-- **The readers of a path absorb the action of a state on the right**: their mates on the dual word absorb the chart
of the path. -/
theorem act_readerWord (hR : W.ReaderLaws rd) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a) (snake : R.Snake)
    (U : List (Fin p)) {x : R.OMap [] (W.wword (U.map Ch.ty))} (hx : R.OBimod laws x) :
    ocomp laws (W.act Ch U x) (readerWord laws rd U) = W.act Ch U x :=
  act_readerWord_of_olin hW hC hrb hR hri snake U hx.2.2

omit hC in
/-- **A state passed by every word of whole types is fixed by the readers.** -/
theorem readerWord_state_of_pass (M : List (Fin p)) {s : R.OMap [] (M.map base)} (hs : R.OBimod laws s)
    (hsp : ∀ U : List W.T, ocomp laws (W.rpassWord rd M U)
      (ocast R (List.append_nil _) rfl (otensor laws (oid laws (W.wword U)) s)) = otensor laws s (W.projWord U)) :
    ocomp laws (readerWord laws rd M) s = s := by
  have hw : M.map base = M.map base ++ W.wword [] := by simp [wword]
  apply eq_of_heq
  refine (heq_ocomp rfl rfl hw (heq_rpassWord_nil hW hrb M).symm ((heq_of_eq (oid_nil_otensor laws s hs.1)).symm.trans
    (heq_ocast _ _ _).symm)).trans ((heq_of_eq (hsp [])).trans ?_)
  exact (heq_of_eq (otensor_oid_nil laws s hs.1)).trans (heq_ocast _ _ _)

/-- **The exterior gap law**: the action of an exterior state with the unit of the middle word, after the readers of
`L` and `R` around a state of the middle word that every word of whole types passes, is that map after the action of
the exterior state. -/
theorem act_placeExt_comm (hR : W.ReaderLaws rd) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a) (snake : R.Snake)
    (Lw M Rw : List (Fin p)) {s : R.OMap [] (M.map base)} (hs : R.OBimod laws s)
    (hsp : ∀ U : List W.T, ocomp laws (W.rpassWord rd M U)
      (ocast R (List.append_nil _) rfl (otensor laws (oid laws (W.wword U)) s)) = otensor laws s (W.projWord U))
    {y : R.OMap [] (W.wword ((Lw ++ Rw).map Ch.ty))} (hy : R.OBimod laws y) :
    ocomp laws (W.act Ch (Lw ++ M ++ Rw) (W.placeExtP Ch.ty Lw M Rw y))
        (ocast R (u' := (Lw ++ Rw).map base) (v' := (Lw ++ M ++ Rw).map base) (by simp) (by simp)
          (otensor laws (otensor laws (readerWord laws rd Lw) s) (readerWord laws rd Rw))) =
      ocomp laws (ocast R (u' := (Lw ++ Rw).map base) (v' := (Lw ++ M ++ Rw).map base) (by simp) (by simp)
          (otensor laws (otensor laws (readerWord laws rd Lw) s) (readerWord laws rd Rw)))
        (W.act Ch (Lw ++ Rw) y) := by
  have hΘL := obimod_readerWord_of laws hrb Lw
  have hΘM := obimod_readerWord_of laws hrb M
  have hΘR := obimod_readerWord_of laws hrb Rw
  have hE : R.OBimod laws (W.placeExtP Ch.ty Lw M Rw y) := by
    rw [placeExtP_eq_ocomp]
    exact obimod_ocomp (obimod_ocast _ _ (obimod_otensor (obimod_otensor (obimod_oid laws _) (obimod_unitWord hW _))
      (obimod_oid laws _))) hy
  have hu : (Lw.map base ++ []) ++ Rw.map base = (Lw ++ Rw).map base := by simp
  have hv : (Lw.map base ++ M.map base) ++ Rw.map base = (Lw ++ M ++ Rw).map base := by simp
  have hu0 : Lw.map base = Lw.map base ++ [] := by simp
  -- the readers around the state are the readers of `L M R` after the inserted state
  have eS1 : ocast R (u' := (Lw ++ Rw).map base) (v' := (Lw ++ M ++ Rw).map base) (by simp) (by simp)
        (otensor laws (otensor laws (readerWord laws rd Lw) s) (readerWord laws rd Rw)) =
      ocomp laws (readerWord laws rd (Lw ++ M ++ Rw)) (ocast R (u' := (Lw ++ Rw).map base)
        (v' := (Lw ++ M ++ Rw).map base) (by simp) (by simp)
        (otensor laws (otensor laws (oid laws (Lw.map base)) s) (oid laws (Rw.map base)))) := by
    have e : ocomp laws (otensor laws (otensor laws (readerWord laws rd Lw) (readerWord laws rd M))
        (readerWord laws rd Rw)) (otensor laws (otensor laws (oid laws (Lw.map base)) s) (oid laws (Rw.map base))) =
        otensor laws (otensor laws (readerWord laws rd Lw) s) (readerWord laws rd Rw) := by
      rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_otensor (obimod_oid laws _) hs) hΘR,
        otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) hΘM, ocomp_oid_right, ocomp_oid_right,
        readerWord_state_of_pass hW hrb M hs hsp]
    have hΘ : HEq (readerWord laws rd (Lw ++ M ++ Rw))
        (otensor laws (otensor laws (readerWord laws rd Lw) (readerWord laws rd M)) (readerWord laws rd Rw)) :=
      (readerWord_append (laws := laws) rd (Lw ++ M) Rw).trans (heq_otensor (by simp) (by simp) rfl rfl
        (readerWord_append (laws := laws) rd Lw M) HEq.rfl)
    apply eq_of_heq
    exact (heq_ocast _ _ _).trans ((heq_of_eq e).symm.trans (heq_ocomp hu hv hv hΘ.symm (heq_ocast _ _ _).symm))
  -- the readers around the state are the inserted state after the readers of `L R`
  have eS2 : ocast R (u' := (Lw ++ Rw).map base) (v' := (Lw ++ M ++ Rw).map base) (by simp) (by simp)
        (otensor laws (otensor laws (readerWord laws rd Lw) s) (readerWord laws rd Rw)) =
      ocomp laws (ocast R (u' := (Lw ++ Rw).map base) (v' := (Lw ++ M ++ Rw).map base) (by simp) (by simp)
        (otensor laws (otensor laws (oid laws (Lw.map base)) s) (oid laws (Rw.map base))))
        (readerWord laws rd (Lw ++ Rw)) := by
    have e : ocomp laws (otensor laws (otensor laws (oid laws (Lw.map base)) s) (oid laws (Rw.map base)))
        (otensor laws (otensor laws (readerWord laws rd Lw) (oid laws [])) (readerWord laws rd Rw)) =
        otensor laws (otensor laws (readerWord laws rd Lw) s) (readerWord laws rd Rw) := by
      rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_otensor hΘL (obimod_oid laws _)) (obimod_oid laws _),
        otensor_ocomp_obimod laws _ _ _ _ hΘL hs, ocomp_oid_left laws _ hΘL.1, ocomp_oid_right,
        ocomp_oid_left laws _ hΘR.1]
    have hΘ : HEq (readerWord laws rd (Lw ++ Rw))
        (otensor laws (otensor laws (readerWord laws rd Lw) (oid laws [])) (readerWord laws rd Rw)) :=
      (readerWord_append (laws := laws) rd Lw Rw).trans (heq_otensor hu0 hu0 rfl rfl
        ((heq_of_eq (otensor_oid_nil laws _ hΘL.1)).trans (heq_ocast _ _ _)).symm HEq.rfl)
    apply eq_of_heq
    exact (heq_ocast _ _ _).trans ((heq_of_eq e).symm.trans (heq_ocomp hu hu hv (heq_ocast _ _ _).symm hΘ.symm))
  conv_lhs => rw [eS1]
  conv_rhs => rw [eS2]
  rw [ocomp_assoc, act_readerWord hW hC hrb hR hri snake _ hE, act_placeExt_insert hW hC hrb snake Lw M Rw hs hsp hy,
    ← ocomp_assoc, readerWord_act hW hC hrb hri snake _ hy]

end Exterior

end WholeLifts

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
