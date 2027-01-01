module

public import SymPlGH.Evaluation.Odd.Record.NeutralWord

@[expose] public section

attribute [local simp] Function.swap

/-!
# The product of the neutral algebra of a word acts by composition

Lemma 15.24 (the product of `H_T` is composition; the identifications are nested), Lemma 15.17.

* `VerificationData.bend U : H_U T → T`: the nested cap of `T^v` against `T` after the nesting of `H_U`; the
  action of a state is `act y = bend (y ⊗ 1_T)`.
* `VerificationData.bend_cons`: for `U = a U'`, the dual letter of `a` is bent back past `H_{U'}` and capped
  against the input letter (`capBack`), then `H_{U'}` acts on the rest.
* `VerificationData.BendMul0`: the module identity of the bend on the uncut neutral range; it gives the module
  identity at the component (`bendMul_of_bendMul0`), the cut by `e` standing at the left end.
* `VerificationData.ActMul`, `VerificationData.actMul`: (P1) the product of the neutral algebra of a word
  acts by composition on actual states.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace VerificationData

open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

/-- **The bent nested cap** `H_U T → T`. -/
def bend (U : List (Fin V.pieces)) : R.OMap (R.jflat V.base U ++ U.map V.base) (U.map V.base) :=
  ocast R rfl (List.append_nil _)
    (ocomp laws (otensor laws (oid laws (U.map V.base)) (capWord laws (U.map V.base)))
      (ocast R rfl (by simp [nflat]) (otensor laws (nest laws V.pass U) (oid laws (U.map V.base)))))

/-- The bend of a word of pieces is a bimodule map. -/
theorem obimod_bend (U : List (Fin V.pieces)) : R.OBimod laws (V.bend U) :=
  obimod_ocast _ _ (obimod_ocomp (obimod_otensor (obimod_oid laws _) (obimod_capWord laws _))
    (obimod_ocast _ _ (obimod_otensor (obimod_nest laws V.pass V.obimod_pass U) (obimod_oid laws _))))

/-- The action of a right-linear state is the bend of the state tensored with the identity. -/
theorem act_heq_bend_right (U : List (Fin V.pieces)) (y : R.OMap [] (R.jflat V.base U)) (hy : R.OLin laws y) :
    HEq (RecordDatum.act laws V.pass U y) (ocomp laws (V.bend U) (otensor laws y (oid laws (U.map V.base)))) := by
  refine (act_heq V.pass U y).trans ?_
  rw [tensor_post _ _ hy]
  unfold bend
  refine HEq.symm ((heq_ocomp rfl rfl (List.append_nil _).symm (heq_ocast _ _ _) HEq.rfl).trans ?_)
  rw [← ocomp_assoc]
  refine heq_ocomp rfl rfl rfl HEq.rfl ((heq_ocomp rfl rfl ?w1 (heq_ocast _ _ _) HEq.rfl).trans
    (heq_ocast _ _ _).symm)
  case w1 => simp [nflat]

/-- The action of a bimodule state is the bend of the state tensored with the identity. -/
theorem act_heq_bend (U : List (Fin V.pieces)) (y : R.OMap [] (R.jflat V.base U)) (hy : R.OBimod laws y) :
    HEq (RecordDatum.act laws V.pass U y) (ocomp laws (V.bend U) (otensor laws y (oid laws (U.map V.base)))) :=
  V.act_heq_bend_right U y hy.2.2

/-- **The core of `bend_cons`**: capping the dual letter of `a` against the input letter commutes with the
nesting of the rest of the word. -/
theorem bend_core (a : Fin V.pieces) (U : List (Fin V.pieces)) :
    HEq (ocomp laws (otensor laws (oid laws (U.map V.base)) (otensor laws (oid laws (R.revDual (U.map V.base)))
          (otensor laws (ocap laws (V.base a)) (oid laws (U.map V.base)))))
        (ocast R (v' := U.map V.base ++ (R.revDual (U.map V.base) ++ ([R.dual (V.base a), V.base a] ++
          U.map V.base))) rfl (by simp [nflat])
          (otensor laws (ocomp laws (otensor laws (nest laws V.pass U) (oid laws [R.dual (V.base a)]))
            (oadj laws (passWord laws V.pass (R.dual (V.base a)) U))) (oid laws (V.base a :: U.map V.base)))))
      (ocomp laws (otensor laws (nest laws V.pass U) (oid laws (U.map V.base)))
        (ocast R (v' := R.jflat V.base U ++ U.map V.base) rfl (by simp)
          (otensor laws (V.capBack a U) (oid laws (U.map V.base))))) := by
  have hN := obimod_nest laws V.pass V.obimod_pass U
  have hB := obimod_passWord laws V.pass V.obimod_pass (R.dual (V.base a)) U
  have hcap := obimod_ocap laws (V.base a)
  have hc1 := obimod_otensor hcap (obimod_oid laws (U.map V.base))
  rw [otensor_ocomp_oid _ _ (obimod_oadj laws hB)]
  refine (heq_ocomp_ocast_assoc _ _ _ _).trans ?_
  -- the cap passes the nesting
  have k1 : HEq (ocomp laws (otensor laws (oid laws (U.map V.base)) (otensor laws (oid laws (R.revDual (U.map V.base)))
          (otensor laws (ocap laws (V.base a)) (oid laws (U.map V.base)))))
        (ocast R (v' := U.map V.base ++ (R.revDual (U.map V.base) ++ ([R.dual (V.base a), V.base a] ++
          U.map V.base))) rfl (by simp [nflat])
          (otensor laws (otensor laws (nest laws V.pass U) (oid laws [R.dual (V.base a)]))
            (oid laws (V.base a :: U.map V.base)))))
      (ocomp laws (otensor laws (nest laws V.pass U) (oid laws ([] ++ U.map V.base)))
        (otensor laws (oid laws (R.jflat V.base U)) (otensor laws (ocap laws (V.base a)) (oid laws (U.map V.base))))) := by
    have g1 : HEq (otensor laws (oid laws (U.map V.base)) (otensor laws (oid laws (R.revDual (U.map V.base)))
          (otensor laws (ocap laws (V.base a)) (oid laws (U.map V.base)))))
        (otensor laws (oid laws (R.nflat V.base U)) (otensor laws (ocap laws (V.base a)) (oid laws (U.map V.base)))) :=
      (heq_otensor_assoc _ _ _).symm.trans (heq_otensor rfl rfl rfl rfl (heq_of_eq (otensor_oid_oid laws _ _)) HEq.rfl)
    have f1 : HEq (ocast R (v' := U.map V.base ++ (R.revDual (U.map V.base) ++ ([R.dual (V.base a), V.base a] ++
          U.map V.base))) rfl (by simp [nflat])
          (otensor laws (otensor laws (nest laws V.pass U) (oid laws [R.dual (V.base a)]))
            (oid laws (V.base a :: U.map V.base))))
        (otensor laws (nest laws V.pass U) (oid laws ([R.dual (V.base a), V.base a] ++ U.map V.base))) :=
      (heq_ocast _ _ _).trans ((heq_otensor_assoc _ _ _).trans (heq_otensor rfl rfl rfl rfl HEq.rfl
        ((heq_of_eq (otensor_oid_oid laws _ _)).trans (heq_oid (by simp)))))
    refine (heq_ocomp ?k1u ?k1v ?k1w g1 f1).trans ?_
    case k1u => simp
    case k1v => simp [nflat]
    case k1w => simp [nflat]
    rw [ocomp_oid_otensor_otensor_oid _ _ hN hc1, ← ocomp_otensor_oid_oid_otensor _ _ hc1]
  have hf2 : HEq (otensor laws (oadj laws (passWord laws V.pass (R.dual (V.base a)) U))
        (oid laws (V.base a :: U.map V.base)))
      (ocast R (v' := R.jflat V.base U ++ ([R.dual (V.base a), V.base a] ++ U.map V.base)) rfl (by simp)
        (otensor laws (oadj laws (passWord laws V.pass (R.dual (V.base a)) U)) (oid laws (V.base a :: U.map V.base)))) :=
    (heq_ocast _ _ _).symm
  refine (heq_ocomp rfl ?m1 ?m2 k1 hf2).trans ?_
  case m1 => simp
  case m2 => simp [nflat]
  refine (heq_of_eq (ocomp_assoc laws _ _ _).symm).trans ?_
  -- the cap and the adjoint passage form `capBack`
  have k2 : HEq (ocomp laws (otensor laws (oid laws (R.jflat V.base U)) (otensor laws (ocap laws (V.base a))
        (oid laws (U.map V.base))))
        (ocast R (v' := R.jflat V.base U ++ ([R.dual (V.base a), V.base a] ++ U.map V.base)) rfl (by simp)
          (otensor laws (oadj laws (passWord laws V.pass (R.dual (V.base a)) U)) (oid laws (V.base a :: U.map V.base)))))
      (otensor laws (V.capBack a U) (oid laws (U.map V.base))) := by
    have g2 : HEq (otensor laws (oid laws (R.jflat V.base U)) (otensor laws (ocap laws (V.base a))
        (oid laws (U.map V.base))))
        (otensor laws (otensor laws (oid laws (R.jflat V.base U)) (ocap laws (V.base a))) (oid laws (U.map V.base))) :=
      (heq_otensor_assoc _ _ _).symm
    have f3 : HEq (ocast R (v' := R.jflat V.base U ++ ([R.dual (V.base a), V.base a] ++ U.map V.base)) rfl (by simp)
          (otensor laws (oadj laws (passWord laws V.pass (R.dual (V.base a)) U)) (oid laws (V.base a :: U.map V.base))))
        (otensor laws (ocast R rfl (List.append_assoc _ _ _)
          (otensor laws (oadj laws (passWord laws V.pass (R.dual (V.base a)) U)) (oid laws [V.base a])))
          (oid laws (U.map V.base))) :=
      (heq_ocast _ _ _).trans ((heq_otensor rfl rfl rfl rfl HEq.rfl
        (heq_of_eq (otensor_oid_oid laws [V.base a] (U.map V.base))).symm).trans
        ((heq_otensor_assoc _ _ _).symm.trans (heq_otensor rfl ?m3 rfl rfl (heq_ocast _ _ _).symm HEq.rfl)))
    case m3 => simp
    refine (heq_ocomp ?m4 ?m5 ?m6 g2 f3).trans ?_
    case m4 => simp
    case m5 => simp
    case m6 => simp
    rw [← otensor_ocomp_oid _ _ (obimod_ocast _ _ (obimod_otensor (obimod_oadj laws hB) (obimod_oid laws _)))]
    rfl
  refine heq_ocomp ?m7 ?m8 ?m9 (heq_otensor rfl rfl ?m10 ?m11 HEq.rfl (heq_oid (by simp)))
    (k2.trans (heq_ocast _ _ _).symm)
  all_goals simp

omit V in
/-- The identity of `x` tensored with a composite with a transported factor equals the composite of
the tensored factors. -/
theorem oid_otensor_ocomp_ocast {x u v v' w : List (Fin R.letters)} (W : R.OMap v w) (Z : R.OMap u v')
    (h : v' = v) (hW : R.OBimod laws W) :
    HEq (ocomp laws (otensor laws (oid laws x) W) (ocast R rfl (by rw [h]) (otensor laws (oid laws x) Z)))
      (otensor laws (oid laws x) (ocomp laws W (ocast R rfl h Z))) := by
  subst h
  exact heq_of_eq (oid_otensor_ocomp W Z hW x).symm

/-- **The bend of a word `a U`** (Section 15): the dual letter of `a` is bent back past `H_U` and capped
against the input letter (`capBack`), then `H_U` acts on the rest of the input. -/
theorem bend_cons (a : Fin V.pieces) (U : List (Fin V.pieces)) :
    HEq (V.bend (a :: U))
      (ocomp laws (otensor laws (oid laws [V.base a]) (V.bend U))
        (otensor laws (oid laws [V.base a]) (ocast R (v' := R.jflat V.base U ++ U.map V.base) rfl (by simp)
          (otensor laws (V.capBack a U) (oid laws (U.map V.base)))))) := by
  have hcore := V.bend_core a U
  have hC1 := obimod_capWord laws (U.map V.base)
  -- the right side
  have hR : HEq (ocomp laws (V.bend U) (ocast R (v' := R.jflat V.base U ++ U.map V.base) rfl (by simp)
          (otensor laws (V.capBack a U) (oid laws (U.map V.base)))))
      (ocomp laws (otensor laws (oid laws (U.map V.base)) (capWord laws (U.map V.base)))
        (ocast R (v' := U.map V.base ++ (R.revDual (U.map V.base) ++ U.map V.base)) rfl (by simp)
        (ocomp laws (otensor laws (oid laws (U.map V.base)) (otensor laws (oid laws (R.revDual (U.map V.base)))
          (otensor laws (ocap laws (V.base a)) (oid laws (U.map V.base)))))
        (ocast R (v' := U.map V.base ++ (R.revDual (U.map V.base) ++ ([R.dual (V.base a), V.base a] ++
          U.map V.base))) rfl (by simp [nflat])
          (otensor laws (ocomp laws (otensor laws (nest laws V.pass U) (oid laws [R.dual (V.base a)]))
            (oadj laws (passWord laws V.pass (R.dual (V.base a)) U))) (oid laws (V.base a :: U.map V.base))))))) := by
    unfold bend
    refine (heq_ocomp rfl rfl (List.append_nil _).symm (heq_ocast _ _ _) HEq.rfl).trans ?_
    rw [← ocomp_assoc]
    refine heq_ocomp ?r0 rfl rfl HEq.rfl (HEq.trans ?_ (hcore.symm.trans (heq_ocast _ _ _).symm))
    case r0 => simp
    refine heq_ocomp rfl rfl ?r3 (heq_ocast _ _ _) HEq.rfl
    case r3 => simp [nflat]
  have hNc := obimod_ocomp (obimod_otensor (obimod_nest laws V.pass V.obimod_pass U) (obimod_oid laws
    [R.dual (V.base a)])) (obimod_oadj laws (obimod_passWord laws V.pass V.obimod_pass (R.dual (V.base a)) U))
  have hcast : (R.revDual (U.map V.base) ++ [R.dual (V.base a)]) ++ (V.base a :: U.map V.base) =
      R.revDual (U.map V.base) ++ ([R.dual (V.base a), V.base a] ++ U.map V.base) := by simp
  -- the left side
  have hP : HEq (otensor laws (oid laws (V.base a :: U.map V.base)) (capWord laws (V.base a :: U.map V.base)))
      (otensor laws (oid laws [V.base a]) (ocomp laws (otensor laws (oid laws (U.map V.base))
        (capWord laws (U.map V.base))) (otensor laws (oid laws (U.map V.base))
          (ocast R (u' := R.revDual (V.base a :: U.map V.base) ++ (V.base a :: U.map V.base))
            (by simp [revDual_cons]) rfl
          (otensor laws (oid laws (R.revDual (U.map V.base))) (otensor laws (ocap laws (V.base a))
            (oid laws (U.map V.base)))))))) := by
    refine (heq_otensor rfl rfl rfl rfl (heq_of_eq (otensor_oid_oid laws [V.base a] (U.map V.base))).symm
      HEq.rfl).trans ((heq_otensor_assoc _ _ _).trans ?_)
    refine heq_otensor rfl rfl ?p1 rfl HEq.rfl ?_
    case p1 => simp [revDual_cons]
    exact heq_of_eq (oid_otensor_ocomp (capWord laws (U.map V.base))
          (ocast R (u' := R.revDual (V.base a :: U.map V.base) ++ (V.base a :: U.map V.base))
            (by simp [revDual_cons]) rfl (otensor laws (oid laws (R.revDual (U.map V.base))) (otensor laws (ocap laws (V.base a))
            (oid laws (U.map V.base))))) hC1 (U.map V.base))
  have hQ : HEq (otensor laws (nest laws V.pass (a :: U)) (oid laws (V.base a :: U.map V.base)))
      (otensor laws (oid laws [V.base a]) (otensor laws (ocomp laws (otensor laws (nest laws V.pass U)
        (oid laws [R.dual (V.base a)])) (oadj laws (passWord laws V.pass (R.dual (V.base a)) U)))
        (oid laws (V.base a :: U.map V.base)))) := by
    refine (heq_otensor ?q1 ?q2 rfl rfl (heq_ocast _ _ _) HEq.rfl).trans (heq_otensor_assoc _ _ _)
    case q1 => simp [jflat_cons]
    case q2 => simp [nflat_cons]
  have hW : R.OBimod laws (ocomp laws (otensor laws (oid laws (U.map V.base)) (capWord laws (U.map V.base)))
      (otensor laws (oid laws (U.map V.base))
          (ocast R (u' := R.revDual (V.base a :: U.map V.base) ++ (V.base a :: U.map V.base))
            (by simp [revDual_cons]) rfl
          (otensor laws (oid laws (R.revDual (U.map V.base))) (otensor laws (ocap laws (V.base a))
            (oid laws (U.map V.base))))))) :=
    obimod_ocomp (obimod_otensor (obimod_oid laws _) hC1) (obimod_otensor (obimod_oid laws _)
      (obimod_ocast _ _ (obimod_otensor (obimod_oid laws _) (obimod_otensor (obimod_ocap laws _) (obimod_oid laws _)))))
  have hZ : ((U.map V.base ++ R.revDual (U.map V.base)) ++ [R.dual (V.base a)]) ++ (V.base a :: U.map V.base) =
      U.map V.base ++ (R.revDual (V.base a :: U.map V.base) ++ (V.base a :: U.map V.base)) := by
    simp [revDual_cons]
  rw [← oid_otensor_ocomp _ _ (V.obimod_bend U)]
  refine HEq.trans ?_ (heq_otensor rfl rfl ?z1 ?z2 HEq.rfl hR).symm
  case z1 => simp
  case z2 => simp
  unfold bend
  refine (heq_ocast _ _ _).trans ?_
  refine (heq_ocomp (f' := ocast R (v' := [V.base a] ++ (U.map V.base ++ (R.revDual (V.base a :: U.map V.base) ++
      (V.base a :: U.map V.base)))) rfl (by simp [nflat, revDual_cons]) (otensor laws (oid laws [V.base a])
      (otensor laws (ocomp laws (otensor laws (nest laws V.pass U) (oid laws [R.dual (V.base a)]))
        (oadj laws (passWord laws V.pass (R.dual (V.base a)) U))) (oid laws (V.base a :: U.map V.base)))))
    rfl ?z3 ?z4 hP ((heq_ocast _ _ _).trans (hQ.trans (heq_ocast _ _ _).symm))).trans ?_
  case z3 => simp [revDual_cons]
  case z4 => simp
  refine (oid_otensor_ocomp_ocast _ _ hZ hW).trans ?_
  refine heq_otensor rfl rfl rfl ?z5 HEq.rfl ?_
  case z5 => simp
  rw [← ocomp_assoc]
  refine heq_ocomp rfl rfl rfl HEq.rfl ?_
  refine HEq.trans ?_ (heq_ocast _ _ _).symm
  refine heq_ocomp rfl ?z6 rfl (heq_otensor rfl rfl ?z7 rfl HEq.rfl (heq_ocast _ _ _))
    ((heq_ocast _ _ _).trans (heq_ocast _ _ _).symm)
  case z6 => simp [revDual_cons]
  case z7 => simp [revDual_cons]

/-- **The module identity of a word** (Section 15): the product of `H_U` followed by the bend is the bend
applied twice, on the neutral range. -/
def BendMul (U : List (Fin V.pieces)) : Prop :=
  ocomp laws (V.bend U) (otensor laws (NMor.wordMul V U).1 (oid laws (U.map V.base))) =
    ocomp laws (V.bend U) (ocomp laws (otensor laws (oid laws (R.jflat V.base U)) (V.bend U))
      (ocast R rfl (by simp [jflat_append]) (otensor laws (V.idCut (U ++ U)) (oid laws (U.map V.base)))))

/-- **The module identity of a word on the uncut neutral range**: the neutral product of `H_U` followed by the
bend is the bend applied twice. -/
def BendMul0 (U : List (Fin V.pieces)) : Prop :=
  ocomp laws (V.bend U) (otensor laws (V.wordMul0 U) (oid laws (U.map V.base))) =
    ocomp laws (V.bend U) (ocomp laws (otensor laws (oid laws (R.jflat V.base U)) (V.bend U))
      (ocast R rfl (by simp [jflat_append]) (otensor laws (projWord laws V.proj (U ++ U)) (oid laws (U.map V.base)))))

/-- **The module identity at the component from the uncut one**: both sides are the cuts by `e` of the uncut
sides, the cut standing at the left end. -/
theorem bendMul_of_bendMul0 (U : List (Fin V.pieces)) (h : V.BendMul0 U) : V.BendMul U := by
  have hB := V.obimod_bend U
  have hBB : R.OBimod laws (otensor laws (oid laws (R.jflat V.base U)) (V.bend U)) :=
    obimod_otensor (obimod_oid laws _) hB
  unfold BendMul
  rw [V.wordMul_cut U, otensor_ocut_left laws V.comp_central, ocomp_ocut_right laws V.comp_central _ _ hB.1 hB.2.1,
    otensor_ocut_left laws V.comp_central, ← ocut_ocast, ocomp_ocut_right laws V.comp_central _ _ hBB.1 hBB.2.1,
    ocomp_ocut_right laws V.comp_central _ _ hB.1 hB.2.1]
  exact congrArg (ocut R V.comp) h

/-- **(P1) The product of the neutral algebra of a word acts by composition.** -/
def ActMul : Prop := ∀ (U : List (Fin V.pieces)) (p q : V.NMor [] U),
  RecordDatum.act laws V.pass U (V.wordProd p q).1 =
    ocomp laws (RecordDatum.act laws V.pass U p.1) (RecordDatum.act laws V.pass U q.1)

/-- (P1) from the module identity, for two actual states `x y`. -/
theorem act_wordMul_states (U : List (Fin V.pieces)) (w : R.OMap (R.jflat V.base (U ++ U)) (R.jflat V.base U))
    (hw : w ∈ V.actual (U ++ U) U)
    (hU : ocomp laws (V.bend U) (otensor laws w (oid laws (U.map V.base))) =
      ocomp laws (V.bend U) (ocomp laws (otensor laws (oid laws (R.jflat V.base U)) (V.bend U))
        (ocast R rfl (by simp [jflat_append]) (otensor laws (V.idCut (U ++ U)) (oid laws (U.map V.base))))))
    (x y : R.OMap (R.jflat V.base []) (R.jflat V.base U)) (hx : x ∈ V.actual [] U) (hy : y ∈ V.actual [] U) :
    RecordDatum.act laws V.pass U (ocomp laws w
      (ocast R (jflat_append V.base [] []).symm (jflat_append V.base U U).symm (otensor laws x y))) =
      ocomp laws (RecordDatum.act laws V.pass U x) (RecordDatum.act laws V.pass U y) := by
  have hxb := V.obimod_actual hx
  have hyb := V.obimod_actual hy
  have hxy := V.tensor_mem (U := []) (U' := []) x y hx hy
  have hxyb := V.obimod_actual hxy
  have hwb := V.obimod_actual hw
  have hB := V.obimod_bend U
  -- the neutral identity is absorbed by the tensor product of the states
  have k1 : HEq (ocomp laws (ocast R (v' := R.jflat V.base U ++ (R.jflat V.base U ++ U.map V.base)) rfl
        (by simp [jflat_append]) (otensor laws (V.idCut (U ++ U))
        (oid laws (U.map V.base))))
        (otensor laws (ocast R (jflat_append V.base [] []).symm (jflat_append V.base U U).symm (otensor laws x y))
          (oid laws (U.map V.base))))
      (otensor laws x (otensor laws y (oid laws (U.map V.base)))) := by
    refine (heq_ocomp rfl rfl ?k1a (heq_ocast _ _ _) HEq.rfl).trans ?_
    case k1a => simp [jflat_append]
    rw [otensor_ocomp_obimod laws _ _ _ _ hxyb (obimod_oid laws _), V.idCut_ocomp _ hxy,
      ocomp_oid_left laws _ (leftLinear_oid laws _)]
    refine (heq_otensor ?k1b ?k1c rfl rfl (heq_ocast _ _ _) HEq.rfl).trans (heq_otensor_assoc _ _ _)
    case k1b => simp [jflat]
    case k1c => simp [jflat]
  -- the identity on the states tensored with the bend
  have hBy := obimod_ocomp hB (obimod_otensor hyb (obimod_oid laws (U.map V.base)))
  have k2 : ocomp laws (otensor laws (oid laws (R.jflat V.base U)) (V.bend U))
      (otensor laws x (otensor laws y (oid laws (U.map V.base)))) =
      ocomp laws (otensor laws x (oid laws (U.map V.base)))
        (otensor laws (oid laws (R.jflat V.base [])) (ocomp laws (V.bend U) (otensor laws y (oid laws (U.map V.base))))) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ hxb hB, ocomp_oid_left laws _ hxb.1,
      ocomp_otensor_oid_oid_otensor _ _ hBy]
  have k3 : otensor laws (oid laws (R.jflat V.base [])) (ocomp laws (V.bend U) (otensor laws y (oid laws (U.map V.base)))) =
      ocomp laws (V.bend U) (otensor laws y (oid laws (U.map V.base))) :=
    oid_nil_otensor laws _ hBy.1
  have e1 : otensor laws (ocomp laws w (ocast R (jflat_append V.base [] []).symm (jflat_append V.base U U).symm
        (otensor laws x y))) (oid laws (U.map V.base)) =
      ocomp laws (otensor laws w (oid laws (U.map V.base)))
        (otensor laws (ocast R (jflat_append V.base [] []).symm (jflat_append V.base U U).symm (otensor laws x y))
          (oid laws (U.map V.base))) := otensor_ocomp_oid _ _ hxyb _
  have main : HEq (ocomp laws (V.bend U) (otensor laws (ocomp laws w (ocast R (jflat_append V.base [] []).symm
        (jflat_append V.base U U).symm (otensor laws x y))) (oid laws (U.map V.base))))
      (ocomp laws (ocomp laws (V.bend U) (otensor laws x (oid laws (U.map V.base))))
        (ocomp laws (V.bend U) (otensor laws y (oid laws (U.map V.base))))) := by
    rw [e1, ocomp_assoc, hU, ← ocomp_assoc, ← ocomp_assoc, ← ocomp_assoc]
    refine heq_ocomp ?b0 rfl rfl HEq.rfl ?_
    case b0 => simp [jflat]
    refine (heq_ocomp ?b1 rfl rfl HEq.rfl k1).trans ((heq_of_eq k2).trans ?_)
    case b1 => simp [jflat]
    refine heq_ocomp ?b2 rfl rfl HEq.rfl (heq_of_eq k3)
    case b2 => simp [jflat]
  apply eq_of_heq
  refine (V.act_heq_bend U _ (obimod_ocomp hwb hxyb)).trans ?_
  refine main.trans ?_
  exact heq_ocomp rfl rfl rfl (V.act_heq_bend U x hxb).symm (V.act_heq_bend U y hyb).symm

/-- (P1) from the module identity, for two states `p q`. -/
theorem actMul_of_bendMul (U : List (Fin V.pieces)) (hU : V.BendMul U) (p q : V.NMor [] U) :
    RecordDatum.act laws V.pass U (V.wordProd p q).1 =
      ocomp laws (RecordDatum.act laws V.pass U p.1) (RecordDatum.act laws V.pass U q.1) :=
  V.act_wordMul_states U _ (NMor.wordMul V U).2 hU p.1 q.1 p.2 q.2

end VerificationData

end SymPlGH.Evaluation.Odd.Record
