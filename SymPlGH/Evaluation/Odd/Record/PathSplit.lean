module

public import SymPlGH.Evaluation.Odd.Record.PathAction

@[expose] public section

attribute [local simp] Function.swap

/-!
# The split of the chart of a path

Lemma 15.24 (the endomorphism algebra of a word is the ordered product of the
transported letter algebras), Lemma 15.17 (the passage of a word by cabling).

The passage of a joined word of whole types through a letter is the cable of the passages of the two parts
(`WholeLifts.heq_passWord_append`), the passage of a word of whole types through a joined physical word is the cable of
its passages through the two parts (`WholeLifts.heq_passPhysWord_append`), and the passage of a joined word of whole
types through a physical word is the passage of the second part followed by that of the first
(`WholeLifts.heq_passPhysWord_append_left`).

The chart of a joined path `L M` is the chart of `L`, then the inverse passage of the neutral word of `M` back through
the dual word of `L`, then the chart of `M` between the two legs of `L` (`WholeLifts.pathChart_append`). The induction
peels the first piece of `L`: the tail of the chart of `a (L M)` is the tail of `a L` beside the neutral word of `M`,
followed by the middle of the split of `L M` after the passage back through the dual letter of `a`
(`WholeLifts.heq_pathTail_append`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open Matrix

namespace RecordDatum

namespace WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}

/-! ### Cables -/

section Cables

variable (hW : W.Laws)
include hW

/-- **The passage of a joined word of whole types through a letter** is the cable of the passages of the parts. -/
theorem heq_passWord_append (c : Fin R.letters) : ∀ U V : List W.T,
    HEq (W.passWord c (U ++ V)) (passStep laws (W.passWord c U) (W.passWord c V))
  | [], V => by
    have hq := obimod_passWord hW c V
    have h1 : HEq (otensor laws (W.passWord c []) (oid laws (W.wword V))) (oid laws ([c] ++ W.wword V)) := by
      refine (heq_otensor (by simp [wword]) (by simp [wword]) rfl rfl (W.heq_passWord_nil c) HEq.rfl).trans ?_
      rw [otensor_oid_oid]
    have h2 : HEq (ocast R rfl (List.append_assoc (W.wword []) [c] (W.wword V)).symm
        (otensor laws (oid laws (W.wword [])) (W.passWord c V))) (W.passWord c V) := by
      refine (heq_ocast _ _ _).trans ?_
      show HEq (otensor laws (oid laws []) (W.passWord c V)) (W.passWord c V)
      rw [oid_nil_otensor laws _ hq.1]
    refine HEq.symm ((heq_ocomp (by simp [wword]) (by simp [wword]) (by simp [wword]) h1 h2).trans ?_)
    exact heq_of_eq (ocomp_oid_left laws _ hq.1)
  | t :: U, V => by
    have ih := heq_passWord_append c U V
    have hq1 := obimod_passWord hW c U
    have hq1V : R.OBimod laws (otensor laws (W.passWord c U) (oid laws (W.wword V))) :=
      obimod_otensor hq1 (obimod_oid laws _)
    have htq1 : R.OBimod laws (ocast R rfl (List.append_assoc (W.word t) [c] (W.wword U)).symm
        (otensor laws (oid laws (W.word t)) (W.passWord c U))) :=
      obimod_ocast _ _ (obimod_otensor (obimod_oid laws _) hq1)
    -- the left side: the passage of the joined rest expanded by the cable of its parts
    have hL : HEq (W.passWord c (t :: U ++ V))
        (ocomp laws (otensor laws (W.pass t c) (oid laws (W.wword U ++ W.wword V)))
          (ocast R rfl (by simp)
            (ocomp laws (otensor laws (oid laws (W.word t)) (otensor laws (W.passWord c U) (oid laws (W.wword V))))
              (otensor laws (oid laws (W.word t)) (ocast R rfl (List.append_assoc (W.wword U) [c] (W.wword V)).symm
                (otensor laws (oid laws (W.wword U)) (W.passWord c V))))))) := by
      refine (W.heq_passWord_cons c t (U ++ V)).trans ?_
      refine heq_ocomp (by simp [wword]) (by simp [wword]) (by simp [wword])
        (heq_otensor rfl rfl (W.wword_append U V) (W.wword_append U V) HEq.rfl (heq_oid (W.wword_append U V))) ?_
      refine (heq_ocast _ _ _).trans (HEq.trans ?_ (heq_ocast _ _ _).symm)
      rw [← otensor_oid_ocomp _ _ _ hq1V]
      exact heq_otensor rfl rfl (by simp [wword]) (by simp [wword]) HEq.rfl ih
    -- the right side: the passage of the first part expanded
    have hR : HEq (passStep laws (W.passWord c (t :: U)) (W.passWord c V))
        (ocomp laws (otensor laws (otensor laws (W.pass t c) (oid laws (W.wword U))) (oid laws (W.wword V)))
          (ocomp laws (otensor laws (ocast R rfl (List.append_assoc (W.word t) [c] (W.wword U)).symm
              (otensor laws (oid laws (W.word t)) (W.passWord c U))) (oid laws (W.wword V)))
            (ocast R (v' := (W.word t ++ (W.wword U ++ [c])) ++ W.wword V) rfl (by simp)
              (otensor laws (oid laws (W.word t ++ W.wword U)) (W.passWord c V))))) := by
      have e1 : HEq (otensor laws (W.passWord c (t :: U)) (oid laws (W.wword V)))
          (ocomp laws (otensor laws (otensor laws (W.pass t c) (oid laws (W.wword U))) (oid laws (W.wword V)))
            (otensor laws (ocast R rfl (List.append_assoc (W.word t) [c] (W.wword U)).symm
              (otensor laws (oid laws (W.word t)) (W.passWord c U))) (oid laws (W.wword V)))) := by
        rw [← otensor_ocomp_oid _ _ _ htq1]
        exact heq_otensor (by simp [wword]) (by simp [wword]) rfl rfl (W.heq_passWord_cons c t U) HEq.rfl
      have e2 : HEq (ocast R rfl (List.append_assoc (W.wword (t :: U)) [c] (W.wword V)).symm
            (otensor laws (oid laws (W.wword (t :: U))) (W.passWord c V)))
          (ocast R (v' := (W.word t ++ (W.wword U ++ [c])) ++ W.wword V) rfl (by simp)
            (otensor laws (oid laws (W.word t ++ W.wword U)) (W.passWord c V))) := by
        refine (heq_ocast _ _ _).trans (HEq.trans ?_ (heq_ocast _ _ _).symm)
        exact heq_otensor (W.wword_cons t U) (W.wword_cons t U) rfl rfl (heq_oid (W.wword_cons t U)) HEq.rfl
      refine (heq_ocomp (by simp [wword]) (by simp [wword]) (by simp [wword]) e1 e2).trans ?_
      rw [← ocomp_assoc]
    refine hL.trans (HEq.trans ?_ hR.symm)
    have hA : HEq (otensor laws (W.pass t c) (oid laws (W.wword U ++ W.wword V)))
        (otensor laws (otensor laws (W.pass t c) (oid laws (W.wword U))) (oid laws (W.wword V))) := by
      refine HEq.symm ((heq_otensor_assoc _ _ _).trans ?_)
      rw [otensor_oid_oid]
    have hB : HEq (otensor laws (oid laws (W.word t)) (otensor laws (W.passWord c U) (oid laws (W.wword V))))
        (otensor laws (ocast R rfl (List.append_assoc (W.word t) [c] (W.wword U)).symm
          (otensor laws (oid laws (W.word t)) (W.passWord c U))) (oid laws (W.wword V))) := by
      refine HEq.symm ((heq_otensor rfl (List.append_assoc _ _ _) rfl rfl (heq_ocast _ _ _) HEq.rfl).trans ?_)
      exact heq_otensor_assoc _ _ _
    have hC : HEq (otensor laws (oid laws (W.word t)) (ocast R rfl (List.append_assoc (W.wword U) [c] (W.wword V)).symm
          (otensor laws (oid laws (W.wword U)) (W.passWord c V))))
        (ocast R (v' := (W.word t ++ (W.wword U ++ [c])) ++ W.wword V) rfl (by simp)
          (otensor laws (oid laws (W.word t ++ W.wword U)) (W.passWord c V))) := by
      refine HEq.trans ?_ (heq_ocast _ _ _).symm
      refine (heq_otensor rfl rfl rfl (List.append_assoc _ _ _) HEq.rfl (heq_ocast _ _ _)).trans ?_
      refine (heq_otensor_assoc _ _ _).symm.trans ?_
      rw [otensor_oid_oid]
    exact heq_ocomp (by simp) (by simp) (by simp) hA
      ((heq_ocast _ _ _).trans (heq_ocomp (by simp) (by simp) (by simp) hB hC))

/-- **The passage of a word of whole types through a joined physical word** is the cable of its passages through the
parts. -/
theorem heq_passPhysWord_append (U : List W.T) : ∀ w w' : List (Fin R.letters),
    HEq (W.passPhysWord U (w ++ w'))
      (ocomp laws (otensor laws (oid laws w) (W.passPhysWord U w'))
        (ocast R rfl (List.append_assoc w (W.wword U) w') (otensor laws (W.passPhysWord U w) (oid laws w'))))
  | [], w' => by
    have hp := obimod_passPhysWord hW U w'
    have h1 : HEq (ocast R rfl (List.append_assoc [] (W.wword U) w')
        (otensor laws (W.passPhysWord U []) (oid laws w'))) (oid laws (W.wword U ++ w')) := by
      refine (heq_ocast _ _ _).trans ?_
      refine (heq_otensor (by simp) (by simp) rfl rfl (heq_ocast _ _ _) HEq.rfl).trans ?_
      rw [otensor_oid_oid]
    refine HEq.symm ((heq_ocomp (by simp) rfl rfl (heq_of_eq (oid_nil_otensor laws _ hp.1)) h1).trans ?_)
    exact heq_of_eq (ocomp_oid_right laws _)
  | c :: w0, w' => by
    have ih := heq_passPhysWord_append U w0 w'
    have hq := obimod_passWord hW c U
    have hp' := obimod_passPhysWord hW U w'
    have hX : R.OBimod laws (otensor laws (oid laws w0) (W.passPhysWord U w')) :=
      obimod_otensor (obimod_oid laws _) hp'
    have hB : R.OBimod laws (ocast R (u' := W.wword U ++ (c :: w0)) (v' := [c] ++ (W.wword U ++ w0)) (by simp)
        (by simp) (otensor laws (W.passWord c U) (oid laws w0))) :=
      obimod_ocast _ _ (obimod_otensor hq (obimod_oid laws _))
    -- the left side, in three factors
    have hL : HEq (W.passPhysWord U (c :: w0 ++ w'))
        (ocomp laws (otensor laws (oid laws [c]) (otensor laws (oid laws w0) (W.passPhysWord U w')))
          (ocomp laws (otensor laws (oid laws [c]) (ocast R (List.append_assoc (W.wword U) w0 w')
              (List.append_assoc w0 (W.wword U) w') (otensor laws (W.passPhysWord U w0) (oid laws w'))))
            (ocast R (u' := W.wword U ++ (c :: (w0 ++ w'))) (v' := [c] ++ (W.wword U ++ (w0 ++ w'))) (by simp)
              (by simp) (otensor laws (W.passWord c U) (oid laws (w0 ++ w')))))) := by
      refine (W.heq_passPhysWord_cons U c (w0 ++ w')).trans ?_
      rw [ocomp_assoc, ← otensor_oid_ocomp _ _ _ hX]
      refine heq_ocomp rfl rfl (by simp) (heq_otensor rfl rfl rfl (by simp) HEq.rfl ?_) HEq.rfl
      exact ih.trans (heq_ocomp (by simp) rfl rfl HEq.rfl ((heq_ocast _ _ _).trans (heq_ocast _ _ _).symm))
    -- the right side, in three factors
    have hR : HEq (ocomp laws (otensor laws (oid laws (c :: w0)) (W.passPhysWord U w'))
          (ocast R rfl (List.append_assoc (c :: w0) (W.wword U) w')
            (otensor laws (W.passPhysWord U (c :: w0)) (oid laws w'))))
        (ocomp laws (otensor laws (oid laws (c :: w0)) (W.passPhysWord U w'))
          (ocast R (v' := (c :: w0) ++ (W.wword U ++ w')) rfl (by simp)
            (ocomp laws (otensor laws (otensor laws (oid laws [c]) (W.passPhysWord U w0)) (oid laws w'))
              (otensor laws (ocast R (u' := W.wword U ++ (c :: w0)) (v' := [c] ++ (W.wword U ++ w0)) (by simp)
                (by simp) (otensor laws (W.passWord c U) (oid laws w0))) (oid laws w'))))) := by
      refine heq_ocomp rfl rfl rfl HEq.rfl ?_
      refine (heq_ocast _ _ _).trans (HEq.trans ?_ (heq_ocast _ _ _).symm)
      rw [← otensor_ocomp_oid _ _ _ hB]
      exact heq_otensor rfl (by simp) rfl rfl (W.heq_passPhysWord_cons U c w0) HEq.rfl
    refine hL.trans (HEq.trans ?_ hR.symm)
    have h1 : HEq (otensor laws (oid laws [c]) (otensor laws (oid laws w0) (W.passPhysWord U w')))
        (otensor laws (oid laws (c :: w0)) (W.passPhysWord U w')) := by
      exact (heq_otensor_assoc _ _ _).symm.trans
        (heq_otensor rfl rfl rfl rfl (heq_of_eq (otensor_oid_oid laws [c] w0)) HEq.rfl)
    have h2 : HEq (otensor laws (oid laws [c]) (ocast R (List.append_assoc (W.wword U) w0 w')
          (List.append_assoc w0 (W.wword U) w') (otensor laws (W.passPhysWord U w0) (oid laws w'))))
        (otensor laws (otensor laws (oid laws [c]) (W.passPhysWord U w0)) (oid laws w')) := by
      refine (heq_otensor rfl rfl (List.append_assoc _ _ _).symm (List.append_assoc _ _ _).symm HEq.rfl
        (heq_ocast _ _ _)).trans ?_
      exact (heq_otensor_assoc _ _ _).symm
    have h3 : HEq (ocast R (u' := W.wword U ++ (c :: (w0 ++ w'))) (v' := [c] ++ (W.wword U ++ (w0 ++ w')))
          (by simp) (by simp) (otensor laws (W.passWord c U) (oid laws (w0 ++ w'))))
        (otensor laws (ocast R (u' := W.wword U ++ (c :: w0)) (v' := [c] ++ (W.wword U ++ w0)) (by simp)
          (by simp) (otensor laws (W.passWord c U) (oid laws w0))) (oid laws w')) := by
      refine (heq_ocast _ _ _).trans ?_
      refine HEq.trans ?_ (heq_otensor (by simp) (by simp) rfl rfl (heq_ocast _ _ _) HEq.rfl).symm
      refine HEq.trans ?_ (heq_otensor_assoc _ _ _).symm
      rw [otensor_oid_oid]
    exact heq_ocomp (by simp) (by simp) rfl h1 ((heq_ocomp (by simp) (by simp) (by simp) h2 h3).trans
      (heq_ocast _ _ _).symm)

/-- The passage of a word of whole types through a single letter is its passage through the letter. -/
theorem heq_passPhysWord_single (U : List W.T) (c : Fin R.letters) :
    HEq (W.passPhysWord U [c]) (W.passWord c U) := by
  have hq := obimod_passWord hW c U
  have h1 : HEq (otensor laws (oid laws [c]) (W.passPhysWord U [])) (oid laws ([c] ++ W.wword U)) := by
    refine (heq_otensor rfl rfl (by simp) (by simp) HEq.rfl (heq_ocast _ _ _)).trans ?_
    rw [otensor_oid_oid]
  have h2 : HEq (ocast R (u' := W.wword U ++ [c]) (v' := [c] ++ (W.wword U ++ [])) (by simp) (by simp)
      (otensor laws (W.passWord c U) (oid laws []))) (W.passWord c U) := by
    refine (heq_ocast _ _ _).trans ?_
    rw [otensor_oid_nil laws _ hq.1]
    exact heq_ocast _ _ _
  refine (W.heq_passPhysWord_cons U c []).trans ((heq_ocomp rfl (by simp) (by simp) h1 h2).trans ?_)
  exact heq_of_eq (ocomp_oid_left laws _ hq.1)

/-- **The passage of a joined word of whole types through a physical word** is the passage of the second part, then
of the first. -/
theorem heq_passPhysWord_append_left (U V : List W.T) : ∀ w : List (Fin R.letters),
    HEq (W.passPhysWord (U ++ V) w)
      (ocomp laws (otensor laws (W.passPhysWord U w) (oid laws (W.wword V)))
        (ocast R (u' := W.wword U ++ (W.wword V ++ w)) (v' := (W.wword U ++ w) ++ W.wword V) rfl (by simp)
          (otensor laws (oid laws (W.wword U)) (W.passPhysWord V w))))
  | [] => by
    have hU : HEq (W.passPhysWord U []) (oid laws (W.wword U)) := heq_ocast _ _ _
    have hV : HEq (W.passPhysWord V []) (oid laws (W.wword V)) := heq_ocast _ _ _
    have e1 : HEq (otensor laws (W.passPhysWord U []) (oid laws (W.wword V))) (oid laws (W.wword U ++ W.wword V)) :=
      (heq_otensor (by simp) (by simp) rfl rfl hU HEq.rfl).trans (heq_of_eq (otensor_oid_oid laws _ _))
    have e2 : HEq (ocast R (u' := W.wword U ++ (W.wword V ++ [])) (v' := (W.wword U ++ []) ++ W.wword V) rfl
        (by simp) (otensor laws (oid laws (W.wword U)) (W.passPhysWord V [])))
        (oid laws (W.wword U ++ W.wword V)) :=
      (heq_ocast _ _ _).trans ((heq_otensor rfl rfl (by simp) (by simp) HEq.rfl hV).trans
        (heq_of_eq (otensor_oid_oid laws _ _)))
    refine (heq_ocast _ _ _).trans (HEq.symm ((heq_ocomp (by simp) (by simp) (by simp) e1 e2).trans ?_))
    rw [ocomp_oid_right]
    exact heq_oid (by simp [wword])
  | c :: w => by
    have ih := heq_passPhysWord_append_left U V w
    have hpU := obimod_passPhysWord hW U w
    have hpV := obimod_passPhysWord hW V w
    have hqU := obimod_passWord hW c U
    have hqV := obimod_passWord hW c V
    -- the layers of the left side
    set CI := ocast R (u' := W.wword U ++ (W.wword V ++ w)) (v' := (W.wword U ++ w) ++ W.wword V) rfl (by simp)
      (otensor laws (oid laws (W.wword U)) (W.passPhysWord V w)) with hCI
    set Q := ocast R rfl (List.append_assoc (W.wword U) [c] (W.wword V)).symm
      (otensor laws (oid laws (W.wword U)) (W.passWord c V)) with hQ
    set Λ1 := otensor laws (oid laws [c]) (otensor laws (W.passPhysWord U w) (oid laws (W.wword V))) with hΛ1
    set Λ2 := otensor laws (oid laws [c]) CI with hΛ2
    set Λ3 := ocast R (u' := (W.wword U ++ [c]) ++ (W.wword V ++ w)) (v' := [c] ++ (W.wword U ++ (W.wword V ++ w)))
      (by simp) (by simp) (otensor laws (otensor laws (W.passWord c U) (oid laws (W.wword V))) (oid laws w)) with hΛ3
    set Λ4 := ocast R (u' := W.wword U ++ (W.wword V ++ (c :: w))) (v' := (W.wword U ++ [c]) ++ (W.wword V ++ w))
      (by simp) (by simp) (otensor laws Q (oid laws w)) with hΛ4
    -- the layers of the right side
    set HU := ocast R (u' := W.wword U ++ (c :: w)) (v' := [c] ++ (W.wword U ++ w)) (by simp) (by simp)
      (otensor laws (W.passWord c U) (oid laws w)) with hHU
    set HV := ocast R (u' := W.wword V ++ (c :: w)) (v' := [c] ++ (W.wword V ++ w)) (by simp) (by simp)
      (otensor laws (W.passWord c V) (oid laws w)) with hHV
    set P1 := otensor laws (otensor laws (oid laws [c]) (W.passPhysWord U w)) (oid laws (W.wword V)) with hP1
    set P2 := otensor laws HU (oid laws (W.wword V)) with hP2
    set P3 := ocast R (u' := W.wword U ++ ([c] ++ (W.wword V ++ w))) (v' := (W.wword U ++ (c :: w)) ++ W.wword V) rfl
      (by simp) (otensor laws (oid laws (W.wword U)) (otensor laws (oid laws [c]) (W.passPhysWord V w))) with hP3
    set P4 := otensor laws (oid laws (W.wword U)) HV with hP4
    have hCIb : R.OBimod laws CI := obimod_ocast _ _ (obimod_otensor (obimod_oid laws _) hpV)
    have hQb : R.OBimod laws Q := obimod_ocast _ _ (obimod_otensor (obimod_oid laws _) hqV)
    have hHUb : R.OBimod laws HU := obimod_ocast _ _ (obimod_otensor hqU (obimod_oid laws _))
    have hHVb : R.OBimod laws HV := obimod_ocast _ _ (obimod_otensor hqV (obimod_oid laws _))
    -- the left side in layers
    have hL : HEq (W.passPhysWord (U ++ V) (c :: w)) (ocomp laws Λ1 (ocomp laws (ocomp laws Λ2 Λ3) Λ4)) := by
      have hA : HEq (otensor laws (oid laws [c]) (W.passPhysWord (U ++ V) w)) (ocomp laws Λ1 Λ2) := by
        refine (heq_otensor rfl rfl (by simp [wword]) (by simp [wword]) HEq.rfl ih).trans ?_
        rw [oid_otensor_ocomp _ _ (obimod_otensor hpU (obimod_oid laws _))]
      have hB : HEq (ocast R (u' := W.wword (U ++ V) ++ (c :: w)) (v' := [c] ++ (W.wword (U ++ V) ++ w)) (by simp)
          (by simp) (otensor laws (W.passWord c (U ++ V)) (oid laws w))) (ocomp laws Λ3 Λ4) := by
        refine (heq_ocast _ _ _).trans ?_
        refine (heq_otensor (by simp [wword]) (by simp [wword]) rfl rfl (heq_passWord_append hW c U V) HEq.rfl).trans ?_
        show HEq (otensor laws (ocomp laws (otensor laws (W.passWord c U) (oid laws (W.wword V))) Q) (oid laws w)) _
        rw [otensor_ocomp_oid w _ _ hQb]
        exact heq_ocomp (by simp) (by simp) (by simp) (heq_ocast _ _ _).symm (heq_ocast _ _ _).symm
      refine (W.heq_passPhysWord_cons (U ++ V) c w).trans ?_
      refine (heq_ocomp (by simp [wword]) (by simp [wword]) (by simp [wword]) hA hB).trans (heq_of_eq ?_)
      simp only [ocomp_assoc]
    -- the right side in layers
    have hR : HEq (ocomp laws (otensor laws (W.passPhysWord U (c :: w)) (oid laws (W.wword V)))
        (ocast R (u' := W.wword U ++ (W.wword V ++ (c :: w))) (v' := (W.wword U ++ (c :: w)) ++ W.wword V) rfl
          (by simp) (otensor laws (oid laws (W.wword U)) (W.passPhysWord V (c :: w)))))
        (ocomp laws P1 (ocomp laws (ocomp laws P2 P3) P4)) := by
      have hA : HEq (otensor laws (W.passPhysWord U (c :: w)) (oid laws (W.wword V))) (ocomp laws P1 P2) := by
        refine (heq_otensor (by simp) (by simp) rfl rfl (W.heq_passPhysWord_cons U c w) HEq.rfl).trans ?_
        rw [otensor_ocomp_oid _ _ _ hHUb]
      have hB : HEq (ocast R (u' := W.wword U ++ (W.wword V ++ (c :: w))) (v' := (W.wword U ++ (c :: w)) ++ W.wword V)
          rfl (by simp) (otensor laws (oid laws (W.wword U)) (W.passPhysWord V (c :: w)))) (ocomp laws P3 P4) := by
        refine (heq_ocast _ _ _).trans ?_
        refine (heq_otensor rfl rfl rfl (by simp) HEq.rfl (W.heq_passPhysWord_cons V c w)).trans ?_
        rw [oid_otensor_ocomp _ _ (obimod_otensor (obimod_oid laws _) hpV)]
        exact heq_ocomp rfl rfl (by simp) (heq_ocast _ _ _).symm HEq.rfl
      refine (heq_ocomp rfl (by simp) rfl hA hB).trans (heq_of_eq ?_)
      simp only [ocomp_assoc]
    -- the outer layers agree
    have e1 : HEq Λ1 P1 := (heq_otensor_assoc _ _ _).symm
    have e4 : HEq Λ4 P4 := by
      refine (heq_ocast _ _ _).trans ?_
      refine (heq_otensor rfl (List.append_assoc _ _ _) rfl rfl (heq_ocast _ _ _) HEq.rfl).trans ?_
      refine (heq_otensor_assoc _ _ _).trans ?_
      exact heq_otensor rfl rfl (by simp) (by simp) HEq.rfl (heq_ocast _ _ _).symm
    -- the middle layers are the passage of `U` through `c` beside the passage of `V` through `w`
    have eM1 : HEq (ocomp laws Λ2 Λ3) (otensor laws (W.passWord c U) (W.passPhysWord V w)) := by
      have k2 : HEq Λ2 (otensor laws (oid laws ([c] ++ W.wword U)) (W.passPhysWord V w)) := by
        refine (heq_otensor rfl rfl rfl (by simp) HEq.rfl (heq_ocast _ _ _)).trans ?_
        refine (heq_otensor_assoc _ _ _).symm.trans ?_
        rw [otensor_oid_oid]
      have k3 : HEq Λ3 (otensor laws (W.passWord c U) (oid laws (W.wword V ++ w))) := by
        refine (heq_ocast _ _ _).trans ((heq_otensor_assoc _ _ _).trans ?_)
        rw [otensor_oid_oid]
      refine (heq_ocomp (by simp) (by simp) (by simp) k2 k3).trans ?_
      rw [otensor_ocomp_obimod laws _ _ _ _ hqU hpV, ocomp_oid_left laws _ hqU.1, ocomp_oid_right]
    have eM2 : HEq (ocomp laws P2 P3) (otensor laws (W.passWord c U) (W.passPhysWord V w)) := by
      have k2 : HEq P2 (otensor laws (W.passWord c U) (oid laws (w ++ W.wword V))) := by
        refine (heq_otensor (by simp) (by simp) rfl rfl (heq_ocast _ _ _) HEq.rfl).trans
          ((heq_otensor_assoc _ _ _).trans ?_)
        rw [otensor_oid_oid]
      have k3 : HEq P3 (otensor laws (oid laws (W.wword U ++ [c])) (W.passPhysWord V w)) := by
        refine (heq_ocast _ _ _).trans ((heq_otensor_assoc _ _ _).symm.trans ?_)
        rw [otensor_oid_oid]
      refine (heq_ocomp (by simp) (by simp) (by simp) k2 k3).trans ?_
      rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _), ocomp_oid_right,
        ocomp_oid_left laws _ hpV.1]
    refine hL.trans (HEq.trans ?_ hR.symm)
    exact heq_ocomp (by simp) (by simp) (by simp) e1
      (heq_ocomp (by simp) (by simp) (by simp) (eM1.trans eM2.symm) e4)

end Cables

/-! ### The split of the chart of a path -/

section Split

variable {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base}

variable (Ch : W.LocalCharts rd) in
/-- The middle of the split of the chart of `L M`: the chart of `M` after the inverse passage of the neutral word of
`M` back through the dual word of `L`. -/
abbrev splitMid (Lw M : List (Fin p)) :
    R.OMap (R.revDual (Lw.map base) ++ W.wword (M.map Ch.ty)) (R.nflat base M ++ R.revDual (Lw.map base)) :=
  ocomp laws (otensor laws (W.pathChart Ch M) (oid laws (R.revDual (Lw.map base))))
    (oadj laws (W.passPhysWord (M.map Ch.ty) (R.revDual (Lw.map base))))

variable (Ch : W.LocalCharts rd) in
/-- The middle of the split of the chart of `a L M` after the first piece: the inverse passage of the neutral word of
`M` back through the dual letter of `a`, then the middle of the split of `L M`. -/
abbrev splitDual (a : Fin p) (Lw M : List (Fin p)) :
    R.OMap (R.revDual (Lw.map base) ++ ([R.dual (base a)] ++ W.wword (M.map Ch.ty)))
      ((R.nflat base M ++ R.revDual (Lw.map base)) ++ [R.dual (base a)]) :=
  ocomp laws (otensor laws (splitMid Ch Lw M) (oid laws [R.dual (base a)]))
    (ocast R rfl (List.append_assoc (R.revDual (Lw.map base)) (W.wword (M.map Ch.ty)) [R.dual (base a)]).symm
      (otensor laws (oid laws (R.revDual (Lw.map base))) (oadj laws (W.passWord (R.dual (base a)) (M.map Ch.ty)))))

variable (Ch : W.LocalCharts rd) in
/-- The tail of the chart of `a L` beside the neutral word of `M`. -/
abbrev splitTail (a : Fin p) (Lw M : List (Fin p)) :
    R.OMap ([R.dual (base a)] ++ (W.wword (Lw.map Ch.ty) ++ W.wword (M.map Ch.ty)))
      (Lw.map base ++ (R.revDual (Lw.map base) ++ ([R.dual (base a)] ++ W.wword (M.map Ch.ty)))) :=
  ocast R (List.append_assoc [R.dual (base a)] (W.wword (Lw.map Ch.ty)) (W.wword (M.map Ch.ty))) (by simp [nflat])
    (otensor laws (pathTail Ch a Lw) (oid laws (W.wword (M.map Ch.ty))))

variable {Ch : W.LocalCharts rd} (hW : W.Laws) (hC : Ch.Laws)
include hW hC

/-- The tail of the chart of `a (L M)` is the tail of `a L` beside the neutral word of `M`, followed by the middle of
the split of `L M` after the passage back through the dual letter of `a`. -/
theorem heq_pathTail_append (a : Fin p) (L' M : List (Fin p))
    (ih : HEq (W.pathChart Ch (L' ++ M))
      (ocomp laws (otensor laws (oid laws (L'.map base)) (splitMid Ch L' M))
        (ocast R rfl (List.append_assoc (L'.map base) (R.revDual (L'.map base)) (W.wword (M.map Ch.ty)))
          (otensor laws (W.pathChart Ch L') (oid laws (W.wword (M.map Ch.ty))))))) :
    HEq (pathTail Ch a (L' ++ M))
      (ocomp laws (otensor laws (oid laws (L'.map base)) (splitDual Ch a L' M)) (splitTail Ch a L' M)) := by
  have hPL := obimod_pathChart hW hC L'
  have hrL := obimod_passWord hW (R.dual (base a)) (L'.map Ch.ty)
  have hrM := obimod_passWord hW (R.dual (base a)) (M.map Ch.ty)
  have hrMa := obimod_oadj laws hrM
  have hMid : R.OBimod laws (splitMid Ch L' M) :=
    obimod_ocomp (obimod_otensor (obimod_pathChart hW hC M) (obimod_oid laws _))
      (obimod_oadj laws (obimod_passPhysWord hW _ _))
  have hMd : R.OBimod laws (otensor laws (splitMid Ch L' M) (oid laws [R.dual (base a)])) :=
    obimod_otensor hMid (obimod_oid laws _)
  have hY0 : R.OBimod laws (ocast R rfl (List.append_assoc (L'.map base) (R.revDual (L'.map base))
      (W.wword (M.map Ch.ty))) (otensor laws (W.pathChart Ch L') (oid laws (W.wword (M.map Ch.ty))))) :=
    obimod_ocast _ _ (obimod_otensor hPL (obimod_oid laws _))
  -- the passage of the joined word back through the dual letter
  have hr : HEq (oadj laws (W.passWord (R.dual (base a)) ((L' ++ M).map Ch.ty)))
      (ocomp laws (ocast R (List.append_assoc (W.wword (L'.map Ch.ty)) [R.dual (base a)]
          (W.wword (M.map Ch.ty))).symm rfl (otensor laws (oid laws (W.wword (L'.map Ch.ty)))
            (oadj laws (W.passWord (R.dual (base a)) (M.map Ch.ty)))))
        (otensor laws (oadj laws (W.passWord (R.dual (base a)) (L'.map Ch.ty)))
          (oid laws (W.wword (M.map Ch.ty))))) := by
    rw [← oadj_passStep _ _ hrL hrM]
    exact heq_oadj (by simp [wword]) (by simp [wword])
      ((congr_arg_heq (W.passWord (R.dual (base a))) (List.map_append ..)).trans (heq_passWord_append hW _ _ _))
  -- the tail of the joined path, with the induction
  have hE : HEq (pathTail Ch a (L' ++ M))
      (ocomp laws (otensor laws (ocomp laws (otensor laws (oid laws (L'.map base)) (splitMid Ch L' M))
          (ocast R rfl (List.append_assoc (L'.map base) (R.revDual (L'.map base)) (W.wword (M.map Ch.ty)))
            (otensor laws (W.pathChart Ch L') (oid laws (W.wword (M.map Ch.ty)))))) (oid laws [R.dual (base a)]))
        (ocast R rfl (List.append_assoc (W.wword (L'.map Ch.ty)) (W.wword (M.map Ch.ty)) [R.dual (base a)]).symm
          (ocomp laws (ocast R (List.append_assoc (W.wword (L'.map Ch.ty)) [R.dual (base a)]
              (W.wword (M.map Ch.ty))).symm rfl
              (otensor laws (oid laws (W.wword (L'.map Ch.ty)))
                (oadj laws (W.passWord (R.dual (base a)) (M.map Ch.ty)))))
            (otensor laws (oadj laws (W.passWord (R.dual (base a)) (L'.map Ch.ty)))
              (oid laws (W.wword (M.map Ch.ty))))))) :=
    heq_ocomp (by simp [wword]) (by simp [wword]) (by simp [nflat, revDual])
      (heq_otensor (by simp [wword]) (by simp [nflat, revDual]) rfl rfl ih HEq.rfl) (hr.trans (heq_ocast _ _ _).symm)
  -- three factors on the left
  have eE : ocomp laws (otensor laws (ocomp laws (otensor laws (oid laws (L'.map base)) (splitMid Ch L' M))
        (ocast R rfl (List.append_assoc (L'.map base) (R.revDual (L'.map base)) (W.wword (M.map Ch.ty)))
          (otensor laws (W.pathChart Ch L') (oid laws (W.wword (M.map Ch.ty)))))) (oid laws [R.dual (base a)]))
      (ocast R rfl (List.append_assoc (W.wword (L'.map Ch.ty)) (W.wword (M.map Ch.ty)) [R.dual (base a)]).symm
        (ocomp laws (ocast R (List.append_assoc (W.wword (L'.map Ch.ty)) [R.dual (base a)]
            (W.wword (M.map Ch.ty))).symm rfl
            (otensor laws (oid laws (W.wword (L'.map Ch.ty)))
              (oadj laws (W.passWord (R.dual (base a)) (M.map Ch.ty)))))
          (otensor laws (oadj laws (W.passWord (R.dual (base a)) (L'.map Ch.ty)))
            (oid laws (W.wword (M.map Ch.ty)))))) =
      ocomp laws (otensor laws (otensor laws (oid laws (L'.map base)) (splitMid Ch L' M)) (oid laws [R.dual (base a)]))
        (ocomp laws (ocomp laws (otensor laws (ocast R rfl (List.append_assoc (L'.map base) (R.revDual (L'.map base))
            (W.wword (M.map Ch.ty))) (otensor laws (W.pathChart Ch L') (oid laws (W.wword (M.map Ch.ty)))))
            (oid laws [R.dual (base a)]))
          (ocast R rfl (List.append_assoc (W.wword (L'.map Ch.ty)) (W.wword (M.map Ch.ty)) [R.dual (base a)]).symm
            (ocast R (List.append_assoc (W.wword (L'.map Ch.ty)) [R.dual (base a)] (W.wword (M.map Ch.ty))).symm rfl
              (otensor laws (oid laws (W.wword (L'.map Ch.ty)))
                (oadj laws (W.passWord (R.dual (base a)) (M.map Ch.ty)))))))
          (otensor laws (oadj laws (W.passWord (R.dual (base a)) (L'.map Ch.ty)))
            (oid laws (W.wword (M.map Ch.ty))))) := by
    rw [otensor_ocomp_oid _ _ _ hY0, ← ocomp_ocast_rfl_left, ← ocomp_assoc,
      ocomp_assoc laws (otensor laws (ocast R rfl (List.append_assoc (L'.map base) (R.revDual (L'.map base))
        (W.wword (M.map Ch.ty))) (otensor laws (W.pathChart Ch L') (oid laws (W.wword (M.map Ch.ty)))))
        (oid laws [R.dual (base a)]))]
  -- three factors on the right
  have eX : ocomp laws (otensor laws (oid laws (L'.map base)) (splitDual Ch a L' M)) (splitTail Ch a L' M) =
      ocomp laws (otensor laws (oid laws (L'.map base))
          (otensor laws (splitMid Ch L' M) (oid laws [R.dual (base a)])))
        (ocomp laws (ocomp laws (otensor laws (oid laws (L'.map base))
            (ocast R rfl (List.append_assoc (R.revDual (L'.map base)) (W.wword (M.map Ch.ty)) [R.dual (base a)]).symm
              (otensor laws (oid laws (R.revDual (L'.map base)))
                (oadj laws (W.passWord (R.dual (base a)) (M.map Ch.ty))))))
            (ocast R rfl (by simp [nflat]) (otensor laws (otensor laws (W.pathChart Ch L')
              (oid laws [R.dual (base a)])) (oid laws (W.wword (M.map Ch.ty))))))
          (ocast R (List.append_assoc [R.dual (base a)] (W.wword (L'.map Ch.ty)) (W.wword (M.map Ch.ty))) rfl
            (otensor laws (oadj laws (W.passWord (R.dual (base a)) (L'.map Ch.ty)))
              (oid laws (W.wword (M.map Ch.ty)))))) := by
    show ocomp laws (otensor laws (oid laws (L'.map base))
        (ocomp laws (otensor laws (splitMid Ch L' M) (oid laws [R.dual (base a)]))
          (ocast R rfl (List.append_assoc (R.revDual (L'.map base)) (W.wword (M.map Ch.ty)) [R.dual (base a)]).symm
            (otensor laws (oid laws (R.revDual (L'.map base)))
              (oadj laws (W.passWord (R.dual (base a)) (M.map Ch.ty)))))))
      (ocast R (List.append_assoc [R.dual (base a)] (W.wword (L'.map Ch.ty)) (W.wword (M.map Ch.ty))) (by simp [nflat])
        (otensor laws (ocomp laws (otensor laws (W.pathChart Ch L') (oid laws [R.dual (base a)]))
          (oadj laws (W.passWord (R.dual (base a)) (L'.map Ch.ty)))) (oid laws (W.wword (M.map Ch.ty))))) = _
    rw [otensor_oid_ocomp _ _ _ hMd, otensor_ocomp_oid _ _ _ (obimod_oadj laws hrL), ocast_ocomp laws _ rfl _,
      ← ocomp_assoc, ocomp_assoc laws (otensor laws (oid laws (L'.map base))
        (ocast R rfl (List.append_assoc (R.revDual (L'.map base)) (W.wword (M.map Ch.ty)) [R.dual (base a)]).symm
          (otensor laws (oid laws (R.revDual (L'.map base)))
            (oadj laws (W.passWord (R.dual (base a)) (M.map Ch.ty))))))]
  refine hE.trans ((heq_of_eq eE).trans (HEq.trans ?_ (heq_of_eq eX).symm))
  -- the middle factors are both the chart of `L` beside the inverse passage of `M`
  have hML : HEq (ocomp laws (otensor laws (ocast R rfl (List.append_assoc (L'.map base) (R.revDual (L'.map base))
        (W.wword (M.map Ch.ty))) (otensor laws (W.pathChart Ch L') (oid laws (W.wword (M.map Ch.ty)))))
        (oid laws [R.dual (base a)]))
        (ocast R rfl (List.append_assoc (W.wword (L'.map Ch.ty)) (W.wword (M.map Ch.ty)) [R.dual (base a)]).symm
          (ocast R (List.append_assoc (W.wword (L'.map Ch.ty)) [R.dual (base a)] (W.wword (M.map Ch.ty))).symm rfl
            (otensor laws (oid laws (W.wword (L'.map Ch.ty)))
              (oadj laws (W.passWord (R.dual (base a)) (M.map Ch.ty)))))))
      (otensor laws (W.pathChart Ch L') (oadj laws (W.passWord (R.dual (base a)) (M.map Ch.ty)))) := by
    have e : ocomp laws (otensor laws (W.pathChart Ch L') (oid laws (W.wword (M.map Ch.ty) ++ [R.dual (base a)])))
        (otensor laws (oid laws (W.wword (L'.map Ch.ty))) (oadj laws (W.passWord (R.dual (base a)) (M.map Ch.ty)))) =
        otensor laws (W.pathChart Ch L') (oadj laws (W.passWord (R.dual (base a)) (M.map Ch.ty))) := by
      rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _), ocomp_oid_right,
        ocomp_oid_left laws _ hrMa.1]
    refine HEq.trans ?_ (heq_of_eq e)
    refine heq_ocomp (by simp) (by simp) (by simp [nflat]) ?_ ((heq_ocast _ _ _).trans (heq_ocast _ _ _))
    refine (heq_otensor rfl (List.append_assoc _ _ _).symm rfl rfl (heq_ocast _ _ _) HEq.rfl).trans ?_
    refine (heq_otensor_assoc _ _ _).trans ?_
    exact heq_otensor rfl rfl rfl rfl HEq.rfl (heq_of_eq (otensor_oid_oid laws _ _))
  have hMR : HEq (ocomp laws (otensor laws (oid laws (L'.map base))
        (ocast R rfl (List.append_assoc (R.revDual (L'.map base)) (W.wword (M.map Ch.ty)) [R.dual (base a)]).symm
          (otensor laws (oid laws (R.revDual (L'.map base)))
            (oadj laws (W.passWord (R.dual (base a)) (M.map Ch.ty))))))
        (ocast R rfl (by simp [nflat]) (otensor laws (otensor laws (W.pathChart Ch L') (oid laws [R.dual (base a)]))
          (oid laws (W.wword (M.map Ch.ty))))))
      (otensor laws (W.pathChart Ch L') (oadj laws (W.passWord (R.dual (base a)) (M.map Ch.ty)))) := by
    have e : ocomp laws (otensor laws (oid laws (R.nflat base L')) (oadj laws (W.passWord (R.dual (base a))
        (M.map Ch.ty)))) (otensor laws (W.pathChart Ch L') (oid laws ([R.dual (base a)] ++ W.wword (M.map Ch.ty)))) =
        otensor laws (W.pathChart Ch L') (oadj laws (W.passWord (R.dual (base a)) (M.map Ch.ty))) := by
      rw [otensor_ocomp_obimod laws _ _ _ _ hPL hrMa, ocomp_oid_left laws _ hPL.1, ocomp_oid_right]
    refine HEq.trans ?_ (heq_of_eq e)
    refine heq_ocomp (by simp) (by simp [nflat]) (by simp [nflat]) ?_ ?_
    · refine (heq_otensor rfl rfl rfl (List.append_assoc _ _ _) HEq.rfl (heq_ocast _ _ _)).trans ?_
      refine (heq_otensor_assoc _ _ _).symm.trans ?_
      exact heq_otensor rfl rfl rfl rfl (heq_of_eq (otensor_oid_oid laws _ _)) HEq.rfl
    · refine (heq_ocast _ _ _).trans ((heq_otensor_assoc _ _ _).trans ?_)
      exact heq_otensor rfl rfl rfl rfl HEq.rfl (heq_of_eq (otensor_oid_oid laws _ _))
  exact heq_ocomp (by simp) (by simp) (by simp) (heq_otensor_assoc _ _ _)
    (heq_ocomp (by simp) rfl (by simp) (hML.trans hMR.symm) (heq_ocast _ _ _).symm)

/-- **The split of the chart of a path**: the chart of `L M` is the chart of `L`, the inverse passage of the neutral
word of `M` back through the dual word of `L`, then the chart of `M`. -/
theorem pathChart_append : ∀ Lw M : List (Fin p),
    HEq (W.pathChart Ch (Lw ++ M))
      (ocomp laws (otensor laws (oid laws (Lw.map base))
          (ocomp laws (otensor laws (W.pathChart Ch M) (oid laws (R.revDual (Lw.map base))))
            (oadj laws (W.passPhysWord (M.map Ch.ty) (R.revDual (Lw.map base))))))
        (ocast R rfl (List.append_assoc _ _ _)
          (otensor laws (W.pathChart Ch Lw) (oid laws (W.wword (M.map Ch.ty))))))
  | [], M => by
    have hPM := obimod_pathChart hW hC M
    have h1 : HEq (ocomp laws (otensor laws (W.pathChart Ch M) (oid laws []))
        (oadj laws (W.passPhysWord (M.map Ch.ty) []))) (W.pathChart Ch M) := by
      refine (heq_ocomp (by simp) (by simp) (by simp)
        ((heq_of_eq (otensor_oid_nil laws _ hPM.1)).trans (heq_ocast _ _ _))
        ((heq_oadj (by simp) (by simp) (heq_ocast _ _ _)).trans (heq_of_eq (oadj_oid _)))).trans ?_
      exact heq_of_eq (ocomp_oid_right laws _)
    have hY : R.OBimod laws (ocomp laws (otensor laws (W.pathChart Ch M) (oid laws []))
        (oadj laws (W.passPhysWord (M.map Ch.ty) []))) :=
      obimod_ocomp (obimod_otensor hPM (obimod_oid laws _)) (obimod_oadj laws (obimod_passPhysWord hW _ _))
    show HEq (W.pathChart Ch M) (ocomp laws (otensor laws (oid laws [])
        (ocomp laws (otensor laws (W.pathChart Ch M) (oid laws [])) (oadj laws (W.passPhysWord (M.map Ch.ty) []))))
      (ocast R rfl (List.append_assoc [] [] (W.wword (M.map Ch.ty)))
        (otensor laws (oid laws []) (oid laws (W.wword (M.map Ch.ty))))))
    refine HEq.symm ((heq_ocomp rfl rfl rfl (heq_of_eq (oid_nil_otensor laws _ hY.1))
      ((heq_ocast _ _ _).trans (heq_of_eq (otensor_oid_oid laws [] _)))).trans ?_)
    exact (heq_of_eq (ocomp_oid_right laws _)).trans h1
  | a :: L', M => by
    have ih := pathChart_append L' M
    have hT := heq_pathTail_append hW hC a L' M ih
    have hch := hC.obimod_chart a
    have hrM := obimod_passWord hW (R.dual (base a)) (M.map Ch.ty)
    have hpp := obimod_passPhysWord hW (M.map Ch.ty) (R.revDual (L'.map base))
    have hMid : R.OBimod laws (splitMid Ch L' M) :=
      obimod_ocomp (obimod_otensor (obimod_pathChart hW hC M) (obimod_oid laws _)) (obimod_oadj laws hpp)
    have hXd : R.OBimod laws (otensor laws (oid laws (L'.map base)) (splitDual Ch a L' M)) :=
      obimod_otensor (obimod_oid laws _) (obimod_ocomp (obimod_otensor hMid (obimod_oid laws _))
        (obimod_ocast _ _ (obimod_otensor (obimod_oid laws _) (obimod_oadj laws hrM))))
    have hBL : R.OBimod laws (ocast R rfl (List.append_assoc [base a] [R.dual (base a)] (W.wword (L'.map Ch.ty)))
        (otensor laws (Ch.chart a) (oid laws (W.wword (L'.map Ch.ty))))) :=
      obimod_ocast _ _ (obimod_otensor hch (obimod_oid laws _))
    -- the chart of the first piece beside the joined rest
    have hB : HEq (ocast R rfl (List.append_assoc [base a] [R.dual (base a)] (W.wword ((L' ++ M).map Ch.ty)))
          (otensor laws (Ch.chart a) (oid laws (W.wword ((L' ++ M).map Ch.ty)))))
        (ocast R rfl (List.append_assoc [base a] [R.dual (base a)] (W.wword (L'.map Ch.ty) ++ W.wword (M.map Ch.ty)))
          (otensor laws (Ch.chart a) (oid laws (W.wword (L'.map Ch.ty) ++ W.wword (M.map Ch.ty))))) := by
      refine (heq_ocast _ _ _).trans (HEq.trans ?_ (heq_ocast _ _ _).symm)
      exact heq_otensor rfl rfl (by simp [wword]) (by simp [wword]) HEq.rfl (heq_oid (by simp [wword]))
    refine (heq_pathChart_cons Ch a (L' ++ M)).trans (HEq.trans (heq_ocomp (by simp [wword]) (by simp [wword])
      (by simp [nflat, revDual]) (heq_otensor rfl rfl (by simp [wword]) (by simp [nflat, revDual]) HEq.rfl hT) hB) ?_)
    -- the middle of the right side: the passage back through the dual word of `a L`
    have hA : HEq (oadj laws (W.passPhysWord (M.map Ch.ty) (R.revDual (base a :: L'.map base))))
        (ocomp laws (ocast R (List.append_assoc (R.revDual (L'.map base)) (W.wword (M.map Ch.ty)) [R.dual (base a)])
            rfl (otensor laws (oadj laws (W.passPhysWord (M.map Ch.ty) (R.revDual (L'.map base))))
              (oid laws [R.dual (base a)])))
          (otensor laws (oid laws (R.revDual (L'.map base)))
            (oadj laws (W.passPhysWord (M.map Ch.ty) [R.dual (base a)])))) := by
      refine (heq_oadj (by simp [revDual]) (by simp [revDual])
        ((congr_arg_heq (W.passPhysWord (M.map Ch.ty)) (revDual_cons (base a) (L'.map base))).trans
          (heq_passPhysWord_append hW _ _ _))).trans ?_
      rw [oadj_ocomp, ← ocast_oadj, oadj_otensor laws _ _ hpp.2.2 (leftComm_oid laws _), oadj_oid,
        oadj_otensor laws _ _ (olin_oid _) (obimod_passPhysWord hW (M.map Ch.ty) [R.dual (base a)]).2.1, oadj_oid]
    have hZ1 : HEq (otensor laws (W.pathChart Ch M) (oid laws (R.revDual (base a :: L'.map base))))
        (otensor laws (otensor laws (W.pathChart Ch M) (oid laws (R.revDual (L'.map base))))
          (oid laws [R.dual (base a)])) :=
      (heq_otensor rfl rfl (revDual_cons _ _) (revDual_cons _ _) HEq.rfl (heq_oid (revDual_cons _ _))).trans
        ((heq_otensor rfl rfl rfl rfl HEq.rfl (heq_of_eq (otensor_oid_oid laws _ _)).symm).trans
          (heq_otensor_assoc _ _ _).symm)
    have hZ : HEq (ocomp laws (otensor laws (W.pathChart Ch M) (oid laws (R.revDual (base a :: L'.map base))))
          (oadj laws (W.passPhysWord (M.map Ch.ty) (R.revDual (base a :: L'.map base)))))
        (splitDual Ch a L' M) := by
      refine (heq_ocomp (by simp [revDual]) (by simp [revDual]) (by simp [revDual]) hZ1 hA).trans ?_
      have hsrc : ∀ {u u' v w : List (Fin R.letters)} (hu : u = u') (g : R.OMap v w) (f : R.OMap u v),
          ocomp laws g (ocast R hu rfl f) = ocast R hu rfl (ocomp laws g f) := by
        intro u u' v w hu g f
        subst hu
        rfl
      rw [ocomp_assoc, hsrc, ← otensor_ocomp_oid _ _ _ (obimod_oadj laws hpp)]
      exact heq_ocomp rfl (by simp) rfl (heq_ocast _ _ _)
        ((heq_otensor rfl rfl rfl rfl HEq.rfl (heq_oadj rfl rfl (heq_passPhysWord_single hW _ _))).trans
          (heq_ocast _ _ _).symm)
    have hX : HEq (otensor laws (oid laws (base a :: L'.map base))
          (ocomp laws (otensor laws (W.pathChart Ch M) (oid laws (R.revDual (base a :: L'.map base))))
            (oadj laws (W.passPhysWord (M.map Ch.ty) (R.revDual (base a :: L'.map base))))))
        (otensor laws (oid laws [base a]) (otensor laws (oid laws (L'.map base)) (splitDual Ch a L' M))) :=
      (heq_otensor rfl rfl (by simp [revDual]) (by simp [revDual]) HEq.rfl hZ).trans
        ((heq_otensor rfl rfl rfl rfl (heq_of_eq (otensor_oid_oid laws [base a] (L'.map base))).symm HEq.rfl).trans
          (heq_otensor_assoc _ _ _))
    -- the right side: the chart of `a L` beside the neutral word of `M`
    have hY : HEq (ocast R rfl (List.append_assoc (base a :: L'.map base) (R.revDual (base a :: L'.map base))
          (W.wword (M.map Ch.ty))) (otensor laws (W.pathChart Ch (a :: L')) (oid laws (W.wword (M.map Ch.ty)))))
        (ocomp laws (otensor laws (oid laws [base a]) (splitTail Ch a L' M))
          (ocast R rfl (List.append_assoc [base a] [R.dual (base a)] (W.wword (L'.map Ch.ty) ++ W.wword (M.map Ch.ty)))
            (otensor laws (Ch.chart a) (oid laws (W.wword (L'.map Ch.ty) ++ W.wword (M.map Ch.ty)))))) := by
      refine (heq_ocast _ _ _).trans ?_
      refine (heq_otensor (W.wword_cons _ _) (nflat_cons base a L') rfl rfl (heq_pathChart_cons Ch a L')
        HEq.rfl).trans ?_
      rw [otensor_ocomp_oid _ _ _ hBL]
      refine heq_ocomp (by simp) (by simp) (by simp [nflat]) ?_ ?_
      · refine (heq_otensor_assoc _ _ _).trans ?_
        exact heq_otensor rfl rfl (List.append_assoc _ _ _) (by simp [nflat]) HEq.rfl (heq_ocast _ _ _).symm
      · refine (heq_otensor rfl (List.append_assoc _ _ _).symm rfl rfl (heq_ocast _ _ _) HEq.rfl).trans ?_
        refine (heq_otensor_assoc _ _ _).trans ?_
        rw [otensor_oid_oid]
        exact (heq_ocast _ _ _).symm
    refine HEq.symm ((heq_ocomp (by simp [wword]) (by simp [revDual]) (by simp [revDual]) hX hY).trans ?_)
    rw [ocomp_assoc, ← otensor_oid_ocomp _ _ _ hXd]

end Split

end WholeLifts

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
