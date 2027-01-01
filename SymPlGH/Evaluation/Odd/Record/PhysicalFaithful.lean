module

public import SymPlGH.Evaluation.Odd.Record.PassageRange

/-!
# Faithfulness of the physical action of neutral states

Lemma 15.24 (the endomorphism algebra of a word is identified with the nested
word `T T^v` by the crossing, and a neutral state acts on `F(T)` through the nested cap).

* `VerificationData.nest_isom`: the crossing is an isometry on the neutral range,
  `nest_U^* nest_U P_U = P_U`, from the uncut form `nest_isom_uncut` (induction on `U` from
  `passWord_coisom_uncut` and the naturality of the adjoint passages at the neutral map `⊗Q_U`).
* `RecordDatum.slide_states_right`, `RecordDatum.unbend_bend_right`: a left-linear, right-linear state `n` slides
  past a bimodule state, and `n : [] → T T^v` is recovered from its bending `(1_T ⊗ cap_T)(n ⊗ 1_T)` by tensoring
  with `1_{T^v}` and composing with the nested cup (`snakeWord_right`); `slide_states`, `unbend_bend` are the cases
  of bimodule states.
* `VerificationData.actFaithful` (P5): an actual neutral state acting as zero is zero.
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

/-- Composition with zero on the left is zero. -/
theorem ocomp_zero_left {u v w : List (Fin R.letters)} (f : R.OMap u v) :
    ocomp laws (0 : R.OMap v w) f = 0 := by
  ext p q
  simp [ocomp, compNode]

/-- The zero maps on equal words are heterogeneously equal. -/
theorem heq_zero {u v u' v' : List (Fin R.letters)} (hu : u = u') (hv : v = v') :
    HEq (0 : R.OMap u v) (0 : R.OMap u' v') := by
  subst hu hv
  rfl

/-- **States slide past each other**: `(n ⊗ 1_Y) ∘ D = (1_X ⊗ D) ∘ n` for a left-linear, right-linear state `n` and a
bimodule state `D`. -/
theorem slide_states_right {X Y : List (Fin R.letters)} (n : R.OMap [] X) (D : R.OMap [] Y)
    (hn : R.LeftLinear n ∧ R.OLin laws n) (hD : R.OBimod laws D) :
    ocomp laws (otensor laws n (oid laws Y)) D =
      ocomp laws (ocast R (List.append_nil X) rfl (otensor laws (oid laws X) D)) n := by
  have h1 : ocomp laws (otensor laws n (oid laws Y)) (otensor laws (oid laws []) D) = otensor laws n D := by
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws []) (obimod_oid laws _), ocomp_oid_right,
      ocomp_oid_left laws D hD.1]
  have h2 : ocomp laws (otensor laws (oid laws X) D) (otensor laws n (oid laws [])) = otensor laws n D := by
    rw [otensor_ocomp laws _ _ _ _ hn.2 hD.2.1, ocomp_oid_left laws n hn.1, ocomp_oid_right]
  have h3 : ocast R rfl (List.append_nil X) (otensor laws n (oid laws [])) = n := by
    rw [otensor_oid_nil laws n hn.1, ocast_ocast]
    rfl
  calc ocomp laws (otensor laws n (oid laws Y)) D
      = ocomp laws (otensor laws n (oid laws Y)) (otensor laws (oid laws []) D) := by
        rw [oid_nil_otensor laws D hD.1]
    _ = ocomp laws (otensor laws (oid laws X) D) (otensor laws n (oid laws [])) := by rw [h1, h2]
    _ = ocast R rfl rfl (ocomp laws (otensor laws (oid laws X) D) (otensor laws n (oid laws []))) := rfl
    _ = _ := by rw [ocast_ocomp laws rfl (List.append_nil X) rfl, h3]

variable (laws) in
/-- **A left-linear, right-linear state is recovered from its bending** (Section 15): for such a state
`n : [] → T T^v`, `((1_T ⊗ cap_T)(n ⊗ 1_T) ⊗ 1_{T^v}) ∘ cup_T = n`, by the snake identity on `T^v`. -/
theorem unbend_bend_right (snake : R.Snake) (T : List (Fin R.letters)) (n : R.OMap [] (T ++ R.revDual T))
    (hn : R.LeftLinear n ∧ R.OLin laws n) :
    HEq (ocomp laws (otensor laws (ocomp laws (otensor laws (oid laws T) (capWord laws T))
        (ocast R rfl (List.append_assoc T (R.revDual T) T) (otensor laws n (oid laws T))))
        (oid laws (R.revDual T))) (cupWord laws T)) n := by
  have hC := obimod_capWord laws T
  have hD := obimod_cupWord laws T
  have hNn : R.OLin laws (ocast R rfl (List.append_assoc T (R.revDual T) T) (otensor laws n (oid laws T))) :=
    olin_ocast _ _ (olin_otensor hn.2 (olin_oid T))
  have hW : (T ++ R.revDual T) ++ (T ++ R.revDual T) = (T ++ (R.revDual T ++ T)) ++ R.revDual T := by simp
  have e1 : otensor laws (ocomp laws (otensor laws (oid laws T) (capWord laws T))
        (ocast R rfl (List.append_assoc T (R.revDual T) T) (otensor laws n (oid laws T)))) (oid laws (R.revDual T)) =
      ocomp laws (otensor laws (otensor laws (oid laws T) (capWord laws T)) (oid laws (R.revDual T)))
        (otensor laws (ocast R rfl (List.append_assoc T (R.revDual T) T) (otensor laws n (oid laws T)))
          (oid laws (R.revDual T))) := by
    have L := otensor_ocomp laws (otensor laws (oid laws T) (capWord laws T)) (oid laws (R.revDual T))
      (ocast R rfl (List.append_assoc T (R.revDual T) T) (otensor laws n (oid laws T))) (oid laws (R.revDual T))
      hNn (obimod_oid laws _).2.1
    rw [ocomp_oid_right] at L
    exact L.symm
  have e2 : otensor laws (ocast R rfl (List.append_assoc T (R.revDual T) T) (otensor laws n (oid laws T)))
      (oid laws (R.revDual T)) = ocast R rfl hW (otensor laws n (oid laws (T ++ R.revDual T))) := by
    apply eq_of_heq
    refine HEq.trans ?_ (heq_ocast _ _ _).symm
    refine (heq_otensor rfl (List.append_assoc T (R.revDual T) T).symm rfl rfl (heq_ocast _ _ _) HEq.rfl).trans ?_
    rw [otensor_assoc, otensor_oid_oid]
    exact heq_ocast _ _ _
  have e3 : ocomp laws (ocast R rfl hW (otensor laws n (oid laws (T ++ R.revDual T)))) (cupWord laws T) =
      ocast R rfl hW (ocomp laws (otensor laws n (oid laws (T ++ R.revDual T))) (cupWord laws T)) :=
    (ocast_ocomp laws rfl rfl hW _ _).symm
  rw [e1, ← ocomp_assoc, e2, e3, slide_states_right n (cupWord laws T) hn hD]
  have e4 : ocast R rfl hW (ocomp laws (ocast R (List.append_nil (T ++ R.revDual T)) rfl
        (otensor laws (oid laws (T ++ R.revDual T)) (cupWord laws T))) n) =
      ocomp laws (ocast R (List.append_nil (T ++ R.revDual T)) hW
        (otensor laws (oid laws (T ++ R.revDual T)) (cupWord laws T))) n := by
    rw [ocast_ocomp laws rfl rfl hW, ocast_ocast, ocast_rfl]
  rw [e4, ocomp_assoc]
  -- the head is the identity of `T T^v` by the snake
  have hhead : HEq (ocomp laws (otensor laws (otensor laws (oid laws T) (capWord laws T)) (oid laws (R.revDual T)))
      (ocast R (List.append_nil (T ++ R.revDual T)) hW
        (otensor laws (oid laws (T ++ R.revDual T)) (cupWord laws T)))) (oid laws (T ++ R.revDual T)) := by
    have hs := snakeWord_right laws snake T
    have hCI := obimod_otensor hC (obimod_oid laws (R.revDual T))
    have hmid : HEq (ocast R (List.append_nil (T ++ R.revDual T)) hW
        (otensor laws (oid laws (T ++ R.revDual T)) (cupWord laws T)))
        (otensor laws (oid laws T) (ocast R rfl (List.append_assoc (R.revDual T) T (R.revDual T)).symm
          (otensor laws (oid laws (R.revDual T)) (cupWord laws T)))) := by
      refine (heq_ocast _ _ _).trans ?_
      rw [← otensor_oid_oid]
      refine (heq_otensor_assoc _ _ _).trans ?_
      exact heq_otensor rfl rfl rfl (List.append_assoc _ _ _).symm HEq.rfl (heq_ocast _ _ _).symm
    refine (heq_ocomp (by simp) (by simp) (by simp) (heq_otensor_assoc _ _ _) hmid).trans ?_
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws T) hCI, ocomp_oid_right, hs, ← otensor_oid_oid]
    exact heq_otensor rfl rfl (List.append_nil _) rfl HEq.rfl (heq_ocast _ _ _)
  refine (heq_ocomp rfl rfl (by simp) hhead HEq.rfl).trans ?_
  rw [ocomp_oid_left laws n hn.1]

variable (laws) in
/-- **A state is recovered from its bending** (Section 15): for a bimodule state `n : [] → T T^v`,
`((1_T ⊗ cap_T)(n ⊗ 1_T) ⊗ 1_{T^v}) ∘ cup_T = n`, by the snake identity on `T^v`. -/
theorem unbend_bend (snake : R.Snake) (T : List (Fin R.letters)) (n : R.OMap [] (T ++ R.revDual T))
    (hn : R.OBimod laws n) :
    HEq (ocomp laws (otensor laws (ocomp laws (otensor laws (oid laws T) (capWord laws T))
        (ocast R rfl (List.append_assoc T (R.revDual T) T) (otensor laws n (oid laws T))))
        (oid laws (R.revDual T))) (cupWord laws T)) n :=
  unbend_bend_right laws snake T n ⟨hn.1, hn.2.2⟩

end RecordDatum

namespace VerificationData

open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

/-- The tail of the crossing of `a U`: the dual letter of `a` passes the letter algebras of `U` by the
adjoint passage, then `U` is nested. -/
abbrev nestTail (a : Fin V.pieces) (U : List (Fin V.pieces)) :
    R.OMap ([R.dual (V.base a)] ++ R.jflat V.base U) (R.nflat V.base U ++ [R.dual (V.base a)]) :=
  ocomp laws (otensor laws (nest laws V.pass U) (oid laws [R.dual (V.base a)]))
    (oadj laws (passWord laws V.pass (R.dual (V.base a)) U))

/-- The nested tail is a bimodule map. -/
theorem obimod_nestTail (a : Fin V.pieces) (U : List (Fin V.pieces)) : R.OBimod laws (V.nestTail a U) :=
  obimod_ocomp (obimod_otensor (obimod_nest laws V.pass V.obimod_pass U) (obimod_oid laws _))
    (obimod_oadj laws (obimod_passWord laws V.pass V.obimod_pass _ U))

/-- Given the isometry for `U`, the nested tail of `a` and `U` is an isometry onto the dual letter
beside the word projection. -/
theorem nestTail_isom (a : Fin V.pieces) (U : List (Fin V.pieces))
    (ih : ocomp laws (oadj laws (nest laws V.pass U)) (ocomp laws (nest laws V.pass U) (projWord laws V.proj U)) = projWord laws V.proj U) :
    ocomp laws (oadj laws (V.nestTail a U))
        (ocomp laws (V.nestTail a U) (otensor laws (oid laws [R.dual (V.base a)]) (projWord laws V.proj U))) =
      otensor laws (oid laws [R.dual (V.base a)]) (projWord laws V.proj U) := by
  have hN := obimod_nest laws V.pass V.obimod_pass U
  have hw := obimod_passWord laws V.pass V.obimod_pass (R.dual (V.base a)) U
  have hP := obimod_projWord laws V.proj V.obimod_proj U
  have hnat := V.passWord_adj_natural (projWord laws V.proj U) (R.dual (V.base a)) (V.neutral_id U)
  rw [nestTail, oadj_ocomp, oadj_oadj laws _ hw.1, oadj_otensor laws _ _ hN.2.2 (leftComm_oid laws _), oadj_oid]
  calc _ = ocomp laws (passWord laws V.pass (R.dual (V.base a)) U)
        (ocomp laws (otensor laws (oadj laws (nest laws V.pass U)) (oid laws [R.dual (V.base a)]))
          (ocomp laws (otensor laws (nest laws V.pass U) (oid laws [R.dual (V.base a)]))
            (ocomp laws (oadj laws (passWord laws V.pass (R.dual (V.base a)) U))
              (otensor laws (oid laws [R.dual (V.base a)]) (projWord laws V.proj U))))) := by
        simp only [← ocomp_assoc]
    _ = ocomp laws (passWord laws V.pass (R.dual (V.base a)) U)
        (ocomp laws (otensor laws (projWord laws V.proj U) (oid laws [R.dual (V.base a)]))
          (oadj laws (passWord laws V.pass (R.dual (V.base a)) U))) := by
        rw [hnat, ocomp_assoc laws (otensor laws (nest laws V.pass U) (oid laws _)),
          otensor_ocomp_obimod laws _ _ _ _ hP (obimod_oid laws _), ocomp_oid_right,
          ocomp_assoc laws (otensor laws (oadj laws (nest laws V.pass U)) (oid laws _)),
          otensor_ocomp_obimod laws _ _ _ _ (obimod_ocomp hN hP) (obimod_oid laws _), ocomp_oid_right, ih]
    _ = _ := by rw [← hnat, V.passWord_coisom_uncut]

/-- **The crossing is an isometry on the uncut neutral range** (Section 15): `nest_U^* nest_U ⊗Q_U = ⊗Q_U`. -/
theorem nest_isom_uncut : ∀ U : List (Fin V.pieces),
    ocomp laws (oadj laws (nest laws V.pass U)) (ocomp laws (nest laws V.pass U) (projWord laws V.proj U)) = projWord laws V.proj U
  | [] => oid_sandwich _ (obimod_projWord laws V.proj V.obimod_proj []).1
  | a :: U => by
    have hT := V.obimod_nestTail a U
    have hP := obimod_projWord laws V.proj V.obimod_proj U
    have hQ := V.obimod_proj a
    have hsplit : otensor laws (oid laws [V.base a, R.dual (V.base a)]) (projWord laws V.proj U) =
        otensor laws (oid laws [V.base a]) (otensor laws (oid laws [R.dual (V.base a)]) (projWord laws V.proj U)) := by
      have h := otensor_assoc laws (oid laws [V.base a]) (oid laws [R.dual (V.base a)]) (projWord laws V.proj U)
      rw [otensor_oid_oid] at h
      exact h
    have hX : (otensor laws (V.proj a) (projWord laws V.proj U) :
          R.OMap ([V.base a, R.dual (V.base a)] ++ R.jflat V.base U) ([V.base a, R.dual (V.base a)] ++ R.jflat V.base U)) =
        ocomp laws (otensor laws (oid laws [V.base a]) (otensor laws (oid laws [R.dual (V.base a)]) (projWord laws V.proj U)))
          (otensor laws (V.proj a) (oid laws (R.jflat V.base U)) :
            R.OMap ([V.base a, R.dual (V.base a)] ++ R.jflat V.base U)
              ([V.base a, R.dual (V.base a)] ++ R.jflat V.base U)) := by
      rw [← hsplit, otensor_ocomp_obimod laws _ _ _ _ hQ hP, ocomp_oid_left laws _ hQ.1, ocomp_oid_right]
    have key : ocomp laws (oadj laws (otensor laws (oid laws [V.base a]) (V.nestTail a U)))
        (ocomp laws (otensor laws (oid laws [V.base a]) (V.nestTail a U))
          (otensor laws (V.proj a) (projWord laws V.proj U) :
            R.OMap ([V.base a, R.dual (V.base a)] ++ R.jflat V.base U)
              ([V.base a, R.dual (V.base a)] ++ R.jflat V.base U))) =
        (otensor laws (V.proj a) (projWord laws V.proj U) :
          R.OMap ([V.base a, R.dual (V.base a)] ++ R.jflat V.base U)
            ([V.base a, R.dual (V.base a)] ++ R.jflat V.base U)) := by
      rw [oadj_otensor laws _ _ (olin_oid _) hT.2.1, oadj_oid, hX,
        ocomp_assoc laws (otensor laws (oid laws [V.base a]) (V.nestTail a U)),
        otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) hT, ocomp_oid_right,
        ocomp_assoc laws (otensor laws (oid laws [V.base a]) (oadj laws (V.nestTail a U))),
        otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oadj laws hT), ocomp_oid_right,
        V.nestTail_isom a U (nest_isom_uncut U)]
    have hS : HEq (nest laws V.pass (a :: U)) (otensor laws (oid laws [V.base a]) (V.nestTail a U)) :=
      heq_ocast _ _ _
    apply eq_of_heq
    refine HEq.trans ?_ ((heq_of_eq key).trans (V.heq_projWord_cons a U).symm)
    exact heq_ocomp (by simp [jflat_cons]) (by simp [nflat_cons]) (by simp [jflat_cons])
      (heq_oadj (by simp [jflat_cons]) (by simp [nflat_cons]) hS)
      (heq_ocomp (by simp [jflat_cons]) (by simp [jflat_cons]) (by simp [nflat_cons]) hS (V.heq_projWord_cons a U))

/-- **The crossing is an isometry on the neutral range** (Section 15): `nest_U^* nest_U P_U = P_U`, the uncut
isometry cut by `e` at the left end. -/
theorem nest_isom (U : List (Fin V.pieces)) :
    ocomp laws (oadj laws (nest laws V.pass U)) (ocomp laws (nest laws V.pass U) (V.idCut U)) = V.idCut U := by
  have hN := obimod_nest laws V.pass V.obimod_pass U
  have hNa := obimod_oadj laws hN
  rw [ocomp_ocut_right laws V.comp_central _ _ hN.1 hN.2.1, ocomp_ocut_right laws V.comp_central _ _ hNa.1 hNa.2.1,
    V.nest_isom_uncut]

/-- An actual state is fixed by the neutral identity of its word. -/
theorem idCut_state {U : List (Fin V.pieces)} (y : R.OMap [] (R.jflat V.base U)) (hy : y ∈ V.actual [] U) :
    ocomp laws (V.idCut U) y = y := by
  have h1 := V.actual_proj [] U y hy
  have h2 := V.actual_cut [] U y hy
  change ocomp laws (projWord laws V.proj U) (ocomp laws y (oid laws [])) = y at h1
  rw [ocomp_oid_right] at h1
  rw [idCut, ← ocut_ocomp, h1]
  exact h2

/-- **(P5) Faithfulness of the action on actual states**: a state acting as zero is zero. -/
def ActFaithful : Prop := ∀ (U : List (Fin V.pieces)) (p : V.NMor [] U),
  RecordDatum.act laws V.pass U p.1 = 0 → p.1 = 0

end VerificationData

end SymPlGH.Evaluation.Odd.Record
