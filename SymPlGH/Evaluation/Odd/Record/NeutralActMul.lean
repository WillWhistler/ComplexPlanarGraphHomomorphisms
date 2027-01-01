module

public import SymPlGH.Evaluation.Odd.Record.PhysicalActionMulStep
public import SymPlGH.Evaluation.Odd.Record.ElemOpenEnd

/-!
# The product of the neutral algebra of a word acts by composition on open-end elements

Lemma 15.24 (the endomorphism algebra of a word is the ordered product of the letter algebras, and the product
of `H_T` is composition; at a cut a value `x` is represented by the right module map `r ↦ x r`).

* `act_wordMul0_right`: **the product of two open-end elements `x y` of a word `U` acts as the composite of the
  actions of `x` and `y`.** The neutral projection of `U ++ U` fixes `x ⊗ y` (`isOE_sTen`), and the uncut module
  identity `bend_mul0` splits the bend; each interchange law used needs only the right-linearity of the lower factor.
* `act_wordMul0`: the case of two neutral states.
* `sAct_sMul_right` (L1): at the unit, `sAct (x y) = sAct x * sAct y` for open-end elements.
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

/-- **The neutral product acts by composition on open-end elements** (Section 15): for open-end elements `x y` of
`H_U`, `act (x y) = act x ∘ act y`. -/
theorem act_wordMul0_right (snake : R.Snake) (U : List (Fin V.pieces)) (x y : V.St laws U)
    (hx : V.IsOE U x) (hy : V.IsOE U y) :
    RecordDatum.act laws V.pass U (V.sMul U x y) =
      ocomp laws (RecordDatum.act laws V.pass U x) (RecordDatum.act laws V.pass U y) := by
  have hU := V.bend_mul0 snake U
  unfold BendMul0 at hU
  have hxy := V.isOE_sTen U U x y hx hy
  have hxyb := hxy.2.1
  have hp := hxy.2.2
  unfold sTen at hp hxyb
  show RecordDatum.act laws V.pass U (ocomp laws (V.wordMul0 U)
    (ocast R rfl (jflat_append V.base U U).symm (otensor laws x y))) = _
  have hwb := V.obimod_neutral (V.wordMul0_mem U)
  have hB := V.obimod_bend U
  have k1 : HEq (ocomp laws (ocast R (v' := R.jflat V.base U ++ (R.jflat V.base U ++ U.map V.base)) rfl
        (by simp [jflat_append]) (otensor laws (projWord laws V.proj (U ++ U))
        (oid laws (U.map V.base))))
        (otensor laws (ocast R rfl (jflat_append V.base U U).symm (otensor laws x y))
          (oid laws (U.map V.base))))
      (otensor laws x (otensor laws y (oid laws (U.map V.base)))) := by
    refine (heq_ocomp rfl rfl ?k1a (heq_ocast _ _ _) HEq.rfl).trans ?_
    case k1a => simp [jflat_append]
    rw [otensor_ocomp laws _ _ _ _ hxyb (obimod_oid laws _).2.1, hp,
      ocomp_oid_left laws _ (leftLinear_oid laws _)]
    refine (heq_otensor ?k1b ?k1c rfl rfl (heq_ocast _ _ _) HEq.rfl).trans (heq_otensor_assoc _ _ _)
    case k1b => simp
    case k1c => simp [jflat]
  -- the two interchanges: the first needs the right-linearity of `x`, the second that of the identity
  have hBy : R.LeftLinear (ocomp laws (V.bend U) (otensor laws y (oid laws (U.map V.base)))) :=
    R.leftLinear_compNode laws hB.1 (otensor laws y (oid laws (U.map V.base)))
  have k2 : ocomp laws (otensor laws (oid laws (R.jflat V.base U)) (V.bend U))
      (otensor laws x (otensor laws y (oid laws (U.map V.base)))) =
      ocomp laws (otensor laws x (oid laws (U.map V.base)))
        (otensor laws (oid laws []) (ocomp laws (V.bend U) (otensor laws y (oid laws (U.map V.base))))) := by
    rw [otensor_ocomp laws _ _ _ _ hx.2.1 hB.2.1, ocomp_oid_left laws _ hx.1,
      otensor_ocomp laws _ _ _ _ (olin_oid _) (obimod_oid laws _).2.1,
      ocomp_oid_right, ocomp_oid_left laws _ hBy]
  have k3 : otensor laws (oid laws []) (ocomp laws (V.bend U) (otensor laws y (oid laws (U.map V.base)))) =
      ocomp laws (V.bend U) (otensor laws y (oid laws (U.map V.base))) :=
    oid_nil_otensor laws _ hBy
  have e1 : otensor laws (ocomp laws (V.wordMul0 U) (ocast R rfl
        (jflat_append V.base U U).symm (otensor laws x y))) (oid laws (U.map V.base)) =
      ocomp laws (otensor laws (V.wordMul0 U) (oid laws (U.map V.base)))
        (otensor laws (ocast R rfl (jflat_append V.base U U).symm (otensor laws x y))
          (oid laws (U.map V.base))) := tensor_post _ _ hxyb _
  have hBX : HEq (ocomp laws (V.bend U) (otensor laws (ocomp laws (V.wordMul0 U) (ocast R
        rfl (jflat_append V.base U U).symm (otensor laws x y))) (oid laws (U.map V.base))))
      (ocomp laws (ocomp laws (V.bend U) (otensor laws x (oid laws (U.map V.base))))
        (ocomp laws (V.bend U) (otensor laws y (oid laws (U.map V.base))))) := by
    rw [e1, ocomp_assoc, hU, ← ocomp_assoc, ← ocomp_assoc, ← ocomp_assoc]
    refine heq_ocomp ?b0 rfl rfl HEq.rfl ?_
    case b0 => simp
    refine (heq_ocomp ?b1 rfl rfl HEq.rfl k1).trans ((heq_of_eq k2).trans ?_)
    case b1 => simp
    refine heq_ocomp ?b2 rfl rfl HEq.rfl (heq_of_eq k3)
    case b2 => simp
  apply eq_of_heq
  refine (V.act_heq_bend_right U _ (olin_ocomp hwb.2.2 hxyb)).trans ?_
  refine hBX.trans ?_
  exact heq_ocomp rfl rfl rfl (V.act_heq_bend_right U x hx.2.1).symm (V.act_heq_bend_right U y hy.2.1).symm

/-- **(L1) The action of a product of open-end elements is the product of their actions** (Section 15). -/
theorem sAct_sMul_right (snake : R.Snake) (U : List (Fin V.pieces)) (x y : V.St laws U) (hx : V.IsOE U x)
    (hy : V.IsOE U y) : V.sAct U (V.sMul U x y) = V.sAct U x * V.sAct U y := by
  unfold sAct
  rw [V.act_wordMul0_right snake U x y hx hy]
  exact atUnit_compNode _ _ _

end VerificationData

end SymPlGH.Evaluation.Odd.Record
