module

public import SymPlGH.Evaluation.Odd.Record.Cut.CutPassExpands
public import SymPlGH.Evaluation.Odd.Record.NeutralActMul

/-!
# Moving inputs carried along an interval: right-linear maps

Lemma 15.24 (a moving neutral input passes every ordinary letter by a fixed map and meets its action at its
letter; a value at a cut is represented by the right module map `r ↦ x r`).

The splitting of the action with moving inputs at a cut, the action of a state as its action on the whole word, and
the action of the right placement hold for right-linear maps and states: each interchange law used needs only the
right-linearity of its lower factor (`tensor_post`).

* `wireOp_append_right`: `wireOp W₁ (I₁ I₂) W₂ ((1_{H_{I₁}} ⊗ z₂) z₁) = (1_{T₁} ⊗ wireOp W I₂ W₂ z₂)(wireOp W₁ I₁ W z₁ ⊗
  1_{T₂})` for a right-linear `z₁` and a neutral `z₂`.
* `act_heq_wireOp_right`: `act U y = wireOp [] U [] y` for a right-linear state `y`.
* `wireOp_unitLeft_state_right`, `act_rightPlaced_heq_right`: for a right-linear state `y` of `H_μ`, the action of
  `unitLeft ν μ ∘ y` on `ν μ` is `(1_{T_ν} ⊗ bend_μ)((passN ν μ ∘ (y ⊗ 1_{T_ν})) ⊗ 1_{T_μ})`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace VerificationData

open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

/-- **The action with moving inputs splits at a cut** (Section 15), for a right-linear map
`z₁ : H_{W₁} → H_{I₁} H_W` and a neutral uncut map `z₂ : H_W → H_{I₂} H_{W₂}`:
`wireOp W₁ (I₁ I₂) W₂ ((1_{H_{I₁}} ⊗ z₂) z₁) = (1_{T₁} ⊗ wireOp W I₂ W₂ z₂)(wireOp W₁ I₁ W z₁ ⊗ 1_{T₂})`. -/
theorem wireOp_append_right {W I₂ W₂ : List (Fin V.pieces)}
    {z : R.OMap (R.jflat V.base W) (R.jflat V.base (I₂ ++ W₂))} (hz : z ∈ V.neutral W (I₂ ++ W₂))
    (W₁ I₁ : List (Fin V.pieces)) (z₁ : R.OMap (R.jflat V.base W₁) (R.jflat V.base (I₁ ++ W)))
    (hz₁ : R.OLin laws z₁) :
    HEq (V.wireOp W₁ (I₁ ++ I₂) W₂ (ocast R (v' := R.jflat V.base ((I₁ ++ I₂) ++ W₂)) rfl (by rw [List.append_assoc])
          (ocomp laws (V.idTensor I₁ z) z₁)))
      (ocomp laws (ocast R (by simp) rfl (otensor laws (oid laws (I₁.map V.base)) (V.wireOp W I₂ W₂ z)))
        (ocast R rfl (List.append_assoc _ _ _) (otensor laws (V.wireOp W₁ I₁ W z₁) (oid laws (I₂.map V.base))))) := by
  have hzt : R.OLin laws (ocast R (v' := (R.jflat V.base I₁ ++ R.jflat V.base W) ++ I₁.map V.base) rfl (by jsimp)
      (otensor laws z₁ (oid laws (I₁.map V.base)))) := olin_ocast _ _ (olin_otensor hz₁ (olin_oid _))
  have hA := V.bendW_append W I₂ W₂ z hz I₁
  unfold appendLHS appendRHS at hA
  -- the left side
  have l1 : HEq (ocast R (v' := (R.jflat V.base (I₁ ++ I₂) ++ R.jflat V.base W₂) ++ (I₁ ++ I₂).map V.base) rfl
        (by jsimp) (otensor laws (ocast R (v' := R.jflat V.base ((I₁ ++ I₂) ++ W₂)) rfl (by rw [List.append_assoc])
          (ocomp laws (V.idTensor I₁ z) z₁))
          (oid laws ((I₁ ++ I₂).map V.base))))
      (ocomp laws (ocast R (v' := (R.jflat V.base (I₁ ++ I₂) ++ R.jflat V.base W₂) ++ (I₁ ++ I₂).map V.base) rfl
        (by jsimp) (otensor laws (V.idTensor I₁ z) (oid laws ((I₁ ++ I₂).map V.base))))
        (otensor laws z₁ (oid laws ((I₁ ++ I₂).map V.base)))) := by
    rw [ocomp_ocast_left']
    refine ((heq_ocast _ _ _).trans ((heq_otensor rfl ?e0 rfl rfl (heq_ocast _ _ _) HEq.rfl).trans
      (heq_of_eq (tensor_post _ _ hz₁ _)))).trans (heq_ocast _ _ _).symm
    all_goals jsimp
  unfold wireOp
  refine (heq_ocomp ?a0 ?a1 ?a2 HEq.rfl l1).trans ?am
  case am =>
    rw [ocomp_assoc]
    refine (heq_ocomp ?b0 ?b1 ?b2 hA (heq_ocast rfl ?b3 _).symm).trans ?bm
    case bm =>
      rw [← ocomp_assoc]
      refine heq_ocomp ?c0 ?c1 ?c2 HEq.rfl ?cm
      case cm =>
        rw [tensor_post _ _ hzt, ← ocomp_ocast_left']
        refine heq_ocomp ?k0 ?k1 ?k2 HEq.rfl ?km
        case km =>
          refine (heq_ocast _ _ _).trans <| HEq.symm ((heq_otensor ?k3 ?k4 rfl rfl (heq_ocast _ _ _) HEq.rfl).trans
            ((heq_otensor_assoc _ _ _).trans (heq_otensor rfl rfl ?k5 ?k6 HEq.rfl
              ((heq_of_eq (otensor_oid_oid laws _ _)).trans (heq_oid (List.map_append ..).symm)))))
          all_goals jsimp
        all_goals jsimp
      all_goals jsimp
    all_goals jsimp
  all_goals jsimp

/-- **The action of a right-linear state is its action on the whole word without moving inputs** (Section 15):
`act U y = wireOp [] U [] y`. -/
theorem act_heq_wireOp_right (U : List (Fin V.pieces)) (y : R.OMap [] (R.jflat V.base U)) (hy : R.OLin laws y) :
    HEq (RecordDatum.act laws V.pass U y)
      (V.wireOp [] U [] (ocast R rfl (by simp [jflat_nil, jflat_append]) y)) := by
  refine (V.act_heq_bend_right U y hy).trans ?_
  unfold wireOp
  refine heq_ocomp (by simp [jflat_nil, jflat_append]) (by simp [jflat_nil, jflat_append])
    (by simp [jflat_nil, jflat_append]) (V.bendW_nil_right U).symm ?_
  refine HEq.trans ?_ (heq_ocast _ _ _).symm
  exact heq_otensor rfl (by simp [jflat_nil, jflat_append]) rfl rfl (heq_ocast _ _ _).symm HEq.rfl

/-- **The action of the right placement of a right-linear state on the receiving word** with the moving word leaving:
`wireOp [] ν μ (unitLeft ν μ ∘ y) = passN ν μ ∘ (y ⊗ 1_{T_ν})`. -/
theorem wireOp_unitLeft_state_right (ν μ : List (Fin V.pieces)) (y : R.OMap [] (R.jflat V.base μ))
    (hy : R.OLin laws y) :
    HEq (V.wireOp [] ν μ (ocomp laws (V.unitLeft ν μ) y))
      (ocomp laws (V.passN ν μ) (otensor laws y (oid laws (ν.map V.base)))) := by
  unfold passN wireOp
  rw [← ocomp_assoc, ocomp_ocast_left', ← tensor_post _ _ hy]
  exact HEq.rfl

/-- **The action of the right placement of a right-linear state** (Lemma 15.24, the restricted action): the action of
`unitLeft ν μ ∘ y` on `ν μ` is `(1_{T_ν} ⊗ bend_μ)((passN ν μ ∘ (y ⊗ 1_{T_ν})) ⊗ 1_{T_μ})`. -/
theorem act_rightPlaced_heq_right (ν μ : List (Fin V.pieces)) (y : R.OMap [] (R.jflat V.base μ))
    (hy : R.OLin laws y) :
    HEq (RecordDatum.act laws V.pass (ν ++ μ) (ocomp laws (V.unitLeft ν μ) y))
      (ocomp laws (otensor laws (oid laws (ν.map V.base)) (V.bend μ))
        (ocast R rfl (List.append_assoc _ _ _)
          (otensor laws (ocomp laws (V.passN ν μ) (otensor laws y (oid laws (ν.map V.base))) :
              R.OMap (ν.map V.base) (ν.map V.base ++ R.jflat V.base μ))
            (oid laws (μ.map V.base))))) := by
  have hL := V.obimod_neutral (V.unitLeft_neutral ν μ)
  have hY : R.OLin laws (ocomp laws (V.unitLeft ν μ) y) := olin_ocomp hL.2.2 hy
  -- the wire `H_μ` crossing the cut carries the neutral projection on the right half
  have hT : HEq (V.idTensor ν (V.projNil μ)) (V.idTensor ν (projWord laws V.proj μ)) :=
    (heq_ocast _ _ _).trans ((heq_otensor rfl rfl rfl (by simp) HEq.rfl (heq_ocast _ _ _)).trans
      (heq_ocast _ _ _).symm)
  have hz1 : ocast R (v' := R.jflat V.base ((ν ++ μ) ++ [])) rfl (by rw [List.append_assoc])
      (ocomp laws (V.idTensor ν (V.projNil μ)) (ocomp laws (V.unitLeft ν μ) y)) =
      ocast R rfl (by simp [jflat_append]) (ocomp laws (V.unitLeft ν μ) y) := by
    apply eq_of_heq
    refine (heq_ocast _ _ _).trans (HEq.trans ?_ (heq_ocast _ _ _).symm)
    refine (heq_ocomp rfl rfl (by simp) hT HEq.rfl).trans ?_
    rw [ocomp_assoc, V.idTensor_projWord_unitLeft]
  have hA := V.wireOp_append_right (V.projNil_neutral μ) [] ν (ocomp laws (V.unitLeft ν μ) y) hY
  refine (V.act_heq_wireOp_right (ν ++ μ) _ hY).trans
    ((heq_of_eq (congrArg (V.wireOp [] (ν ++ μ) []) hz1)).symm.trans (hA.trans ?_))
  -- the right half: the bend after the neutral projection
  have hB : HEq (V.wireOp μ μ [] (V.projNil μ))
      (ocomp laws (V.bend μ) (otensor laws (projWord laws V.proj μ) (oid laws (μ.map V.base)))) := by
    unfold wireOp
    refine heq_ocomp rfl (by simp [jflat_nil]) (by simp [jflat_nil]) (V.bendW_nil_right μ) ?_
    exact (heq_ocast _ _ _).trans (heq_otensor rfl (by simp) rfl rfl (heq_ocast _ _ _) HEq.rfl)
  have hW := V.wireOp_unitLeft_state_right ν μ y hy
  have hR : HEq (ocomp laws (otensor laws (oid laws (ν.map V.base))
        (ocomp laws (V.bend μ) (otensor laws (projWord laws V.proj μ) (oid laws (μ.map V.base)))))
        (ocast R rfl (List.append_assoc _ _ _)
          (otensor laws (ocomp laws (V.passN ν μ) (otensor laws y (oid laws (ν.map V.base))))
            (oid laws (μ.map V.base)))))
      (ocomp laws (otensor laws (oid laws (ν.map V.base)) (V.bend μ))
        (ocast R rfl (List.append_assoc _ _ _)
          (otensor laws (ocomp laws (V.passN ν μ) (otensor laws y (oid laws (ν.map V.base))))
            (oid laws (μ.map V.base))))) := by
    rw [oid_otensor_ocomp _ _ (V.obimod_bend μ), ← ocomp_assoc]
    refine heq_ocomp rfl rfl rfl HEq.rfl ?_
    have hWb : R.OLin laws (ocomp laws (V.passN ν μ) (otensor laws y (oid laws (ν.map V.base)))) :=
      olin_ocomp (V.obimod_passN ν μ).2.2 (olin_otensor hy (olin_oid _))
    have e : ocomp laws (otensor laws (otensor laws (oid laws (ν.map V.base)) (projWord laws V.proj μ))
          (oid laws (μ.map V.base)))
        (otensor laws (ocomp laws (V.passN ν μ) (otensor laws y (oid laws (ν.map V.base))))
          (oid laws (μ.map V.base))) =
        otensor laws (ocomp laws (V.passN ν μ) (otensor laws y (oid laws (ν.map V.base))))
          (oid laws (μ.map V.base)) := by
      rw [← tensor_post _ _ hWb, ocomp_assoc, V.passN_projWord_out]
    refine (heq_ocomp rfl (List.append_assoc _ _ _).symm (List.append_assoc _ _ _).symm
      (heq_otensor_assoc _ _ _).symm (heq_ocast _ _ _)).trans ?_
    exact (heq_of_eq e).trans (heq_ocast _ _ _).symm
  refine HEq.trans ?_ hR
  exact heq_ocomp rfl rfl (by simp [jflat_nil])
    ((heq_ocast _ _ _).trans (heq_otensor rfl rfl rfl (by simp [jflat_nil]) HEq.rfl hB))
    ((heq_ocast _ _ _).trans ((heq_otensor rfl rfl rfl rfl hW HEq.rfl).trans (heq_ocast _ _ _).symm))

end VerificationData

end SymPlGH.Evaluation.Odd.Record
