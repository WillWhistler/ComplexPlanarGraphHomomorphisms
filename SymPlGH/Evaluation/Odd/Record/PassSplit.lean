module

public import SymPlGH.Evaluation.Odd.Record.PassCabling
public import SymPlGH.Evaluation.Odd.Record.Wire.WireRight
/-!
# The action of an element tensored with a mover, on chain composites

Lemma 15.24 (the parent corner and word are included in their child products, the restricted passage is used
and then the child actions; with the passage coefficients this is the action calculation after applying the two child
actions to the reconstructed output).

For an open-end element `y` of the prefix `A` and an open-end mover `g` of the letter `b`, under the unit laws of `A`
and of `b`, the action of `y ⊗ g` on a chain composite `X₁ ⋆ X₂` with a right-linear first factor is
`∑_t (act y N(Π_t X₁)) ⋆ (act g'_t X₂)` (`sAct_sTen_chainOn`, the split law). The steps:

* `act_placed_mul_right`: the action of `y ⊗ g` is that of `y ⊗ u_b` after that of `u_A ⊗ g`;
* `act_rightPlaced_tensor`: the right placement `u_A ⊗ g` passes `g` across `A`, reconstructs in the outgoing frame
  `g'_t` (`passN_state_frame`) and bends each frame vector against `b` (`act_ocomp_heq_bend`);
* `act_leftPlaced_tensor`: the left placement `y ⊗ u_b` acts factorwise (`act_tensor_core_right`);
* `act_unitState_ocomp`: the unit state of `b` acts trivially after the action of the frame vector.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum
open scoped BigOperators Kronecker

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

/-- The action of a right-linear state `g` after a state `x` is the bend of `g ⊗ x`. -/
theorem act_ocomp_heq_bend (U : List (Fin V.pieces)) {g : R.OMap [] (R.jflat V.base U)} (hg : R.OLin laws g)
    {x : R.OMap [] (U.map V.base)} (hx : R.LeftLinear x) :
    HEq (ocomp laws (RecordDatum.act laws V.pass U g) x) (ocomp laws (V.bend U) (otensor laws g x)) := by
  have e : ocomp laws (otensor laws g (oid laws (U.map V.base))) (otensor laws (oid laws []) x) =
      otensor laws g x := by
    rw [otensor_ocomp laws _ _ _ _ (olin_oid _) (leftComm_oid laws _), ocomp_oid_right, ocomp_oid_left laws _ hx]
  refine (heq_ocomp (by simp) (by simp) (by simp) (V.act_heq_bend_right U g hg)
    (heq_of_eq (oid_nil_otensor laws x hx).symm)).trans ?_
  rw [← ocomp_assoc, e]

/-- **The right placement of an open-end mover on a tensor of two states** (Lemma 15.24, the restricted passage
followed by the action of the reconstructed output): for a right-linear column `X₁` of `A`,
`act (u_A ⊗ g) (x₁ ⊗ x₂) = ∑_t y_t ⊗ act g'_t x₂`, with `y_t` the left extension of `N(Π_t X₁)` and `g'_t` the
outgoing frame. -/
theorem act_rightPlaced_tensor (A : List (Fin V.pieces)) (b : Fin V.pieces) {g : R.OMap [] (R.jflat V.base [b])}
    (hg : V.IsOE [b] g) (X₁ : Matrix (R.Reg × WordIdx R.letterDim (A.map V.base)) (R.Reg × Unit) L.K)
    (h₁ : R.RightLinVec laws X₁) {x₂ : R.OMap [] ([b].map V.base)} (hx₂ : R.LeftLinear x₂) :
    HEq (ocomp laws (RecordDatum.act laws V.pass (A ++ [b]) (ocomp laws (V.unitLeft A [b]) g))
        (ocast R rfl (V.mapAppend A [b]).symm
          (otensor laws (leftExtend (R.regAlgebra laws) X₁ : R.OMap [] (A.map V.base)) x₂)))
      (∑ t, otensor laws (leftExtend (R.regAlgebra laws) (renew laws (A.map V.base) (V.passCoeff A b g t * X₁)) :
          R.OMap [] (A.map V.base))
        (ocomp laws (RecordDatum.act laws V.pass [b] (V.frameSt b t)) x₂)) := by
  have hx₁l := R.leftLinear_leftExtend laws X₁
  have hx₁o : R.OLin laws (leftExtend (R.regAlgebra laws) X₁ : R.OMap [] (A.map V.base)) := olin_leftExtend_state h₁
  have hgo : R.OLin laws g := hg.2.1
  have hB := V.obimod_bend [b]
  have hy₁ : ∀ t, R.LeftLinear (leftExtend (R.regAlgebra laws) (renew laws (A.map V.base)
      (V.passCoeff A b g t * X₁)) : R.OMap [] (A.map V.base)) ∧
      R.OLin laws (leftExtend (R.regAlgebra laws) (renew laws (A.map V.base)
        (V.passCoeff A b g t * X₁)) : R.OMap [] (A.map V.base)) :=
    fun t => ⟨R.leftLinear_leftExtend laws _, olin_leftExtend_state (rightLinVec_renew laws _ _)⟩
  -- the passage of the mover across `A`, reconstructed in the outgoing frame
  have hP : ocomp laws (ocomp laws (V.passN A [b]) (otensor laws g (oid laws (A.map V.base))) :
        R.OMap (A.map V.base) (A.map V.base ++ R.jflat V.base [b]))
        (leftExtend (R.regAlgebra laws) X₁ : R.OMap [] (A.map V.base)) =
      ∑ t, otensor laws (leftExtend (R.regAlgebra laws) (renew laws (A.map V.base) (V.passCoeff A b g t * X₁)) :
        R.OMap [] (A.map V.base)) (V.frameSt b t) := by
    have e : ocomp laws (otensor laws g (oid laws (A.map V.base)))
        (otensor laws (oid laws []) (leftExtend (R.regAlgebra laws) X₁ : R.OMap [] (A.map V.base))) =
        otensor laws g (leftExtend (R.regAlgebra laws) X₁ : R.OMap [] (A.map V.base)) := by
      rw [otensor_ocomp laws _ _ _ _ (olin_oid _) (leftComm_oid laws _), ocomp_oid_right,
        ocomp_oid_left laws _ hx₁l]
    rw [← V.passN_state_frame A b hg X₁ h₁, ← e, oid_nil_otensor laws _ hx₁l, ocomp_assoc]
  -- the passage tensored with the identity of `b`, on the two states
  have e1 : ocomp laws (ocast R rfl (List.append_assoc _ _ _)
        (otensor laws (ocomp laws (V.passN A [b]) (otensor laws g (oid laws (A.map V.base))) :
          R.OMap (A.map V.base) (A.map V.base ++ R.jflat V.base [b])) (oid laws ([b].map V.base))))
        (otensor laws (leftExtend (R.regAlgebra laws) X₁ : R.OMap [] (A.map V.base)) x₂) =
      ∑ t, otensor laws (leftExtend (R.regAlgebra laws) (renew laws (A.map V.base) (V.passCoeff A b g t * X₁)) :
          R.OMap [] (A.map V.base)) (otensor laws (V.frameSt b t) x₂) := by
    rw [ocomp_ocast_left', otensor_ocomp laws _ _ _ _ hx₁o (leftComm_oid laws _), ocomp_oid_left laws _ hx₂, hP,
      otensor_sum_left, ocast_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    exact eq_of_heq ((heq_ocast _ _ _).trans (heq_otensor_assoc _ _ _))
  -- the bend of each frame vector against `b`
  have e2 : ocomp laws (otensor laws (oid laws (A.map V.base)) (V.bend [b]))
      (∑ t, otensor laws (leftExtend (R.regAlgebra laws) (renew laws (A.map V.base) (V.passCoeff A b g t * X₁)) :
          R.OMap [] (A.map V.base)) (otensor laws (V.frameSt b t) x₂)) =
      ∑ t, otensor laws (leftExtend (R.regAlgebra laws) (renew laws (A.map V.base) (V.passCoeff A b g t * X₁)) :
          R.OMap [] (A.map V.base)) (ocomp laws (V.bend [b]) (otensor laws (V.frameSt b t) x₂)) := by
    rw [ocomp_sum_right]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [otensor_ocomp laws _ _ _ _ (hy₁ t).2 hB.2.1, ocomp_oid_left laws _ (hy₁ t).1]
  refine (heq_ocomp (by simp) (V.mapAppend A [b]) (V.mapAppend A [b])
    (V.act_rightPlaced_heq_right A [b] g hgo) (heq_ocast _ _ _)).trans ?_
  refine (heq_of_eq (ocomp_assoc laws _ _ _).symm).trans ?_
  refine (heq_of_eq (congrArg (ocomp laws (otensor laws (oid laws (A.map V.base)) (V.bend [b]))) e1)).trans ?_
  refine (heq_of_eq e2).trans ?_
  refine heq_sum (by simp) (by simp) _ fun t => ?_
  exact heq_otensor rfl rfl (by simp) rfl HEq.rfl
    (V.act_ocomp_heq_bend [b] (V.isOE_frameSt b t).2.1 hx₂).symm

/-- **The left placement of an open-end element on a tensor of two states** (Section 15): for an open-end element
`y` of `A`, a left-linear, right-linear state `y₁` of `A` and a left-linear state `z` of `b`,
`act (y ⊗ u_b) (y₁ ⊗ z) = act y y₁ ⊗ act u_b z`. -/
theorem act_leftPlaced_tensor (A : List (Fin V.pieces)) (b : Fin V.pieces) {y : V.St laws A} (hy : V.IsOE A y)
    {y₁ : R.OMap [] (A.map V.base)} (hy₁ : R.LeftLinear y₁ ∧ R.OLin laws y₁) (z : R.OMap [] ([b].map V.base)) :
    ocomp laws (RecordDatum.act laws V.pass (A ++ [b]) (V.sTen y (RecordDatum.unitState laws V.proj [b])))
        (ocast R rfl (V.mapAppend A [b]).symm (otensor laws y₁ z)) =
      ocast R rfl (V.mapAppend A [b]).symm (otensor laws (ocomp laws (RecordDatum.act laws V.pass A y) y₁)
        (ocomp laws (RecordDatum.act laws V.pass [b] (RecordDatum.unitState laws V.proj [b])) z)) := by
  have hu := V.unitJ_neutral [b]
  have hθ := V.obimod_act_neutral [b] hu
  apply eq_of_heq
  refine (heq_ocomp (by simp) (V.mapAppend A [b]) (V.mapAppend A [b])
    (V.act_tensor_core_right y ⟨hy.1, hy.2.1⟩ _ hu) (heq_ocast _ _ _)).trans ?_
  rw [otensor_ocomp laws _ _ _ _ hy₁.2 hθ.2.1]
  exact (heq_ocast _ _ _).symm

/-- **The unit state acts trivially after an open-end element** (Lemma 15.24: `u_U` is the unit of `H_U`): under the
unit laws of `U`, `act u_U ∘ act x = act x`. -/
theorem act_unitState_ocomp (snake : R.Snake) (U : List (Fin V.pieces)) (hU : V.UnitLaws U) {x : V.St laws U}
    (hx : V.IsOE U x) :
    ocomp laws (RecordDatum.act laws V.pass U (RecordDatum.unitState laws V.proj U))
      (RecordDatum.act laws V.pass U x) = RecordDatum.act laws V.pass U x := by
  have hm : V.sMul U (V.unitJ U) x = x := by
    have e : V.sTen (V.unitJ U) x = V.tensJ (X := [] ++ []) (Y := U ++ U) rfl rfl (V.unitJ U) x :=
      eq_of_heq ((heq_ocast _ _ _).trans (V.heq_tensJ (U := []) (W := U) (U' := []) (W' := U) _ _ _ _).symm)
    unfold sMul
    rw [e]
    exact UnitLaws.unit_mul V hU hx
  exact (V.act_wordMul0_right snake U (V.unitJ U) x (V.isOE_unitJ U) hx).symm.trans
    (congrArg (RecordDatum.act laws V.pass U) hm)

/-- **The split law on states** (Section 15): for open-end elements `y` of `A` and `g` of `b`, under the unit
laws of `A` and `b`, and a right-linear column `X₁` of `A`,
`act (y ⊗ g) (x₁ ⊗ x₂) = ∑_t act y y_t ⊗ act g'_t x₂`, with `y_t` the left extension of `N(Π_t X₁)`. -/
theorem act_sTen_tensor (snake : R.Snake) (A : List (Fin V.pieces)) (b : Fin V.pieces) {y : V.St laws A}
    (hy : V.IsOE A y) {g : V.St laws [b]} (hg : V.IsOE [b] g) (hA : V.UnitLaws A) (hb : V.UnitLaws [b])
    (X₁ : Matrix (R.Reg × WordIdx R.letterDim (A.map V.base)) (R.Reg × Unit) L.K)
    (h₁ : R.RightLinVec laws X₁) {x₂ : R.OMap [] ([b].map V.base)} (hx₂ : R.LeftLinear x₂) :
    ocomp laws (RecordDatum.act laws V.pass (A ++ [b]) (V.sTen y g))
        (ocast R rfl (V.mapAppend A [b]).symm
          (otensor laws (leftExtend (R.regAlgebra laws) X₁ : R.OMap [] (A.map V.base)) x₂)) =
      ∑ t, ocast R rfl (V.mapAppend A [b]).symm
        (otensor laws (ocomp laws (RecordDatum.act laws V.pass A y)
            (leftExtend (R.regAlgebra laws) (renew laws (A.map V.base) (V.passCoeff A b g t * X₁)) :
              R.OMap [] (A.map V.base)))
          (ocomp laws (RecordDatum.act laws V.pass [b] (V.frameSt b t)) x₂)) := by
  have hy₁ : ∀ t, R.LeftLinear (leftExtend (R.regAlgebra laws) (renew laws (A.map V.base)
      (V.passCoeff A b g t * X₁)) : R.OMap [] (A.map V.base)) ∧
      R.OLin laws (leftExtend (R.regAlgebra laws) (renew laws (A.map V.base)
        (V.passCoeff A b g t * X₁)) : R.OMap [] (A.map V.base)) :=
    fun t => ⟨R.leftLinear_leftExtend laws _, olin_leftExtend_state (rightLinVec_renew laws _ _)⟩
  have e1 : ocomp laws (RecordDatum.act laws V.pass (A ++ [b]) (ocomp laws (V.unitLeft A [b]) g))
      (ocast R rfl (V.mapAppend A [b]).symm
        (otensor laws (leftExtend (R.regAlgebra laws) X₁ : R.OMap [] (A.map V.base)) x₂)) =
      ∑ t, ocast R rfl (V.mapAppend A [b]).symm
        (otensor laws (leftExtend (R.regAlgebra laws) (renew laws (A.map V.base) (V.passCoeff A b g t * X₁)) :
          R.OMap [] (A.map V.base)) (ocomp laws (RecordDatum.act laws V.pass [b] (V.frameSt b t)) x₂)) := by
    rw [← ocast_sum]
    exact eq_of_heq ((V.act_rightPlaced_tensor A b hg X₁ h₁ hx₂).trans (heq_ocast _ _ _).symm)
  rw [V.act_placed_mul_right snake A [b] y hy g hg hA hb, ← ocomp_assoc, e1, ocomp_sum_right]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [V.act_leftPlaced_tensor A b hy (hy₁ t), ocomp_assoc, V.act_unitState_ocomp snake [b] hb (V.isOE_frameSt b t)]

/-- **The split law** (Lemma 15.24, the passage coefficients: the action calculation after applying the two child
actions to the reconstructed output): for open-end elements `y` of `A` and `g` of `b`, under the unit
laws of `A` and `b`, and a right-linear column `X₁` of `A`,
`act (y ⊗ g) (X₁ ⋆ X₂) = ∑_t (act y N(Π_t X₁)) ⋆ (act g'_t X₂)`, with `Π_t` the passage coefficients of `g` across
`A` and `g'_t` the outgoing frame of `b`. -/
theorem sAct_sTen_chainOn (snake : R.Snake) (A : List (Fin V.pieces)) (b : Fin V.pieces) {y : V.St laws A}
    (hy : V.IsOE A y) {g : V.St laws [b]} (hg : V.IsOE [b] g) (hA : V.UnitLaws A) (hb : V.UnitLaws [b])
    (X₁ : Matrix (R.Reg × WordIdx R.letterDim (A.map V.base)) (R.Reg × Unit) L.K)
    (X₂ : Matrix (R.Reg × WordIdx R.letterDim ([b].map V.base)) (R.Reg × Unit) L.K)
    (h₁ : R.RightLinVec laws X₁) :
    V.sAct (A ++ [b]) (V.sTen y g) * V.chainOn A [b] X₁ X₂ =
      ∑ t, V.chainOn A [b] (V.sAct A y * renew laws (A.map V.base) (V.passCoeff A b g t * X₁))
        (V.sAct [b] (V.frameSt b t) * X₂) := by
  have hcomp : ∀ {u v w : List (Fin R.letters)} (g : R.OMap v w) (f : R.OMap u v),
      atUnit (R.regAlgebra laws) (ocomp laws g f) = atUnit (R.regAlgebra laws) g * atUnit (R.regAlgebra laws) f :=
    fun g f => atUnit_compNode _ g f
  have hX : ∀ (Z₁ : Matrix (R.Reg × WordIdx R.letterDim (A.map V.base)) (R.Reg × Unit) L.K)
      (Z₂ : Matrix (R.Reg × WordIdx R.letterDim ([b].map V.base)) (R.Reg × Unit) L.K),
      atUnit (R.regAlgebra laws) (ocast R rfl (V.mapAppend A [b]).symm
        (otensor laws (leftExtend (R.regAlgebra laws) Z₁ : R.OMap [] (A.map V.base))
          (leftExtend (R.regAlgebra laws) Z₂ : R.OMap [] ([b].map V.base)))) = V.chainOn A [b] Z₁ Z₂ := by
    intro Z₁ Z₂
    rw [atUnit_ocast_right, ← chainComp_eq_atUnit]
    rfl
  have hAy : R.LeftLinear (RecordDatum.act laws V.pass A y) :=
    leftLinear_ocast _ _ (R.leftLinear_compNode laws (leftLinear_otensor laws _ _) _)
  have hAF : ∀ t, R.LeftLinear (RecordDatum.act laws V.pass [b] (V.frameSt b t)) :=
    fun t => leftLinear_ocast _ _ (R.leftLinear_compNode laws (leftLinear_otensor laws _ _) _)
  have key := congrArg (atUnit (R.regAlgebra laws))
    (V.act_sTen_tensor snake A b hy hg hA hb X₁ h₁ (R.leftLinear_leftExtend laws X₂))
  rw [hcomp, hX, atUnit_sum] at key
  refine key.trans (Finset.sum_congr rfl fun t _ => ?_)
  rw [ocomp_leftExtend_state _ hAy, ocomp_leftExtend_state _ (hAF t), hX]

end VerificationData

end SymPlGH.Evaluation.Odd.Record
