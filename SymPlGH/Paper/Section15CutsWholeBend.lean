module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeChartLaws
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeTransportSquare

/-!
# Section 15.4: bending a letter of a whole type through its cup

The cup `w = m^† u` of a whole type and its adjoint satisfy the snake identity `(P ⊗ w^†)(w ⊗ P) = P`
(`cupW_snake`, from the Frobenius law and the unit law). Hence bending the last letter of the source of a map to the end
of its target through the cup, `g ↦ (g ⊗ P)(1 ⊗ w)`, is undone by bending it back through the adjoint cup
(`unbendT_bendT`), and is injective on the maps that absorb the range projection of that letter (`bendT_injective`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum
  SymPlGH.Evaluation.Odd.Record.RecordDatum.WholeLifts
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}

theorem oadj_ocast_eq {u v u' v' : List (Fin R.letters)} (hu : u = u') (hv : v = v') (f : R.OMap u v) :
    oadj laws (ocast R hu hv f) = ocast R hv hu (oadj laws f) := by
  subst hu hv
  rfl

section Snake

variable (hW : W.Laws) (t : W.T)
include hW

theorem obimod_cupW : R.OBimod laws (W.cupW t) :=
  obimod_ocomp (obimod_oadj laws (hW.obimod_mul t)) (hW.obimod_unit t)

/-- **The snake identity of the cup of a whole type**: `(P ⊗ w^†)(w ⊗ P) = P`. -/
theorem cupW_snake :
    ocomp laws (ocast R (List.append_assoc _ _ _).symm (List.append_nil _)
      (otensor laws (W.proj t) (oadj laws (W.cupW t)))) (otensor laws (W.cupW t) (W.proj t)) = W.proj t := by
  have hP := hW.obimod_proj t
  have hm := hW.obimod_mul t
  have hu := hW.obimod_unit t
  have hw := obimod_cupW hW t
  have h1 := oadj_mul_ocomp hW t (W.proj t) hP (hW.proj_idem t)
  have h2 := congrArg (oadj laws) h1
  rw [oadj_ocomp, oadj_ocomp, hW.proj_adj, oadj_oadj laws _ hm.1, cupRight, oadj_ocast_eq,
    oadj_otensor laws _ _ hP.2.2 hw.2.1, hW.proj_adj, oadj_otensor laws _ _ hm.2.2 hP.2.1, hW.proj_adj] at h2
  have h3 := congrArg (fun F => ocomp laws F (otensor laws (W.unit t) (W.proj t))) h2
  rw [← ocomp_assoc, hW.unit_mul t, hW.proj_idem t, ← ocomp_assoc,
    otensor_ocomp_obimod laws _ _ _ _ hu hP, hW.proj_idem t] at h3
  exact h3.symm

/-- The adjoint cup absorbs the range projections. -/
theorem oadj_cupW_proj :
    ocomp laws (oadj laws (W.cupW t)) (otensor laws (W.proj t) (W.proj t)) = oadj laws (W.cupW t) := by
  have h := congrArg (oadj laws) (proj_proj_cup hW t)
  rw [oadj_ocomp, oadj_otensor_proj hW] at h
  exact h

/-- **The snake identity with the identity on the first leg**: `(1 ⊗ w^†)(w ⊗ P) = P`. -/
theorem cupW_snake_oid :
    ocomp laws (ocast R (List.append_assoc _ _ _).symm (List.append_nil _)
      (otensor laws (oid laws (W.word t)) (oadj laws (W.cupW t)))) (otensor laws (W.cupW t) (W.proj t)) =
      W.proj t := by
  have hP := hW.obimod_proj t
  have hw := obimod_cupW hW t
  have hwa := obimod_oadj laws hw
  have e1 : otensor laws (W.cupW t) (W.proj t) =
      ocomp laws (otensor laws (otensor laws (W.proj t) (W.proj t)) (W.proj t)) (otensor laws (W.cupW t) (W.proj t)) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ hw hP, hW.proj_idem,
      show ocomp laws (otensor laws (W.proj t) (W.proj t)) (W.cupW t) = W.cupW t from proj_proj_cup hW t]
  have e2 : HEq (ocomp laws (ocast R (List.append_assoc _ _ _).symm (List.append_nil _)
        (otensor laws (oid laws (W.word t)) (oadj laws (W.cupW t))))
          (otensor laws (otensor laws (W.proj t) (W.proj t)) (W.proj t)))
      (ocast R (List.append_assoc _ _ _).symm (List.append_nil _)
        (otensor laws (W.proj t) (oadj laws (W.cupW t)))) := by
    refine (heq_ocomp (List.append_assoc _ _ _) (List.append_assoc _ _ _) (List.append_nil _).symm (heq_ocast _ _ _) (RecordDatum.heq_otensor_assoc (laws := laws) _ _ _)).trans ?_
    refine HEq.trans ?_ (heq_ocast _ _ _).symm
    apply heq_of_eq
    rw [otensor_ocomp_obimod laws _ _ _ _ hP hwa, ocomp_oid_left laws _ hP.1, oadj_cupW_proj hW t]
  conv_lhs => rw [e1, ocomp_assoc]
  rw [eq_of_heq e2]
  exact cupW_snake hW t

end Snake

variable (t : W.T)

variable (W) in
/-- **The bend of the last letter of the source to the end of the target**: `g ↦ (g ⊗ P)(1 ⊗ w)`. -/
def bendT (X Y : List (Fin R.letters)) (g : R.OMap (X ++ W.word t) Y) : R.OMap X (Y ++ W.word t) :=
  ocomp laws (otensor laws g (W.proj t))
    (ocast R (List.append_nil X) (List.append_assoc X (W.word t) (W.word t)).symm
      (otensor laws (oid laws X) (W.cupW t)))

variable (W) in
/-- **The bend back**: `h ↦ (1 ⊗ w^†)(h ⊗ P)`. -/
def unbendT (X Y : List (Fin R.letters)) (h : R.OMap X (Y ++ W.word t)) : R.OMap (X ++ W.word t) Y :=
  ocomp laws (ocast R (List.append_assoc Y (W.word t) (W.word t)).symm (List.append_nil Y)
      (otensor laws (oid laws Y) (oadj laws (W.cupW t))))
    (otensor laws h (W.proj t))

section Bend

variable (hW : W.Laws)
include hW

/-- **Bending back undoes the bend**, up to the range projection of the bent letter. -/
theorem unbendT_bendT (X Y : List (Fin R.letters)) (g : R.OMap (X ++ W.word t) Y) (hg : R.OBimod laws g) :
    unbendT W t X Y (bendT W t X Y g) = ocomp laws g (otensor laws (oid laws X) (W.proj t)) := by
  have hP := hW.obimod_proj t
  have hw := obimod_cupW hW t
  have hwa := obimod_oadj laws hw
  have hB : R.OBimod laws (ocast R (List.append_nil X) (List.append_assoc X (W.word t) (W.word t)).symm
      (otensor laws (oid laws X) (W.cupW t))) := obimod_ocast _ _ (obimod_otensor (obimod_oid laws _) hw)
  unfold unbendT bendT
  -- the bend tensored with `P` is the composite of the tensored factors
  have ea : otensor laws (ocomp laws (otensor laws g (W.proj t))
      (ocast R (List.append_nil X) (List.append_assoc X (W.word t) (W.word t)).symm
        (otensor laws (oid laws X) (W.cupW t)))) (W.proj t) =
      ocomp laws (otensor laws (otensor laws g (W.proj t)) (W.proj t))
        (otensor laws (ocast R (List.append_nil X) (List.append_assoc X (W.word t) (W.word t)).symm
          (otensor laws (oid laws X) (W.cupW t))) (W.proj t)) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ hB hP, hW.proj_idem]
  rw [ea, ocomp_assoc]
  -- `(1 ⊗ w^†)((g ⊗ P) ⊗ P) = g ⊗ w^†`
  have eb : HEq (ocomp laws (ocast R (List.append_assoc Y (W.word t) (W.word t)).symm (List.append_nil Y)
        (otensor laws (oid laws Y) (oadj laws (W.cupW t)))) (otensor laws (otensor laws g (W.proj t)) (W.proj t)))
      (otensor laws g (oadj laws (W.cupW t))) := by
    refine (heq_ocomp (List.append_assoc _ _ _) (List.append_assoc _ _ _) (List.append_nil _).symm (heq_ocast _ _ _)
      (RecordDatum.heq_otensor_assoc (laws := laws) _ _ _)).trans ?_
    apply heq_of_eq
    rw [otensor_ocomp_obimod laws _ _ _ _ hg hwa, ocomp_oid_left laws _ hg.1, oadj_cupW_proj hW t]
  -- `g ⊗ w^† = (g ⊗ 1)(1 ⊗ w^†)`
  have ec : otensor laws g (oadj laws (W.cupW t)) =
      ocomp laws (otensor laws g (oid laws [])) (otensor laws (oid laws (X ++ W.word t)) (oadj laws (W.cupW t))) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _), ocomp_oid_right,
      ocomp_oid_left laws _ hwa.1]
  -- the inner composite is `1 ⊗ P`, by the snake identity
  set Bc := ocast R (List.append_nil X) (List.append_assoc X (W.word t) (W.word t)).symm
    (otensor laws (oid laws X) (W.cupW t)) with hBc
  have hsn : R.OBimod laws (ocast R (List.append_assoc (W.word t) (W.word t) (W.word t)).symm
      (List.append_nil (W.word t)) (otensor laws (oid laws (W.word t)) (oadj laws (W.cupW t)))) :=
    obimod_ocast _ _ (obimod_otensor (obimod_oid laws _) hwa)
  have ed : HEq (ocomp laws (otensor laws (oid laws (X ++ W.word t)) (oadj laws (W.cupW t)))
        (ocast R rfl (List.append_assoc _ _ _) (otensor laws Bc (W.proj t))))
      (otensor laws (oid laws X) (W.proj t)) := by
    have hf : HEq (ocast R rfl (List.append_assoc (X ++ W.word t) (W.word t) (W.word t))
        (otensor laws Bc (W.proj t))) (otensor laws (oid laws X) (otensor laws (W.cupW t) (W.proj t))) :=
      (heq_ocast _ _ _).trans ((heq_otensor (List.append_nil X).symm (List.append_assoc _ _ _) rfl rfl
        (heq_ocast _ _ _) HEq.rfl).trans (RecordDatum.heq_otensor_assoc (laws := laws) _ _ _))
    have hgg : HEq (otensor laws (oid laws (X ++ W.word t)) (oadj laws (W.cupW t)))
        (otensor laws (oid laws X) (ocast R (List.append_assoc (W.word t) (W.word t) (W.word t)).symm
          (List.append_nil (W.word t)) (otensor laws (oid laws (W.word t)) (oadj laws (W.cupW t))))) :=
      (heq_otensor rfl rfl rfl rfl (heq_oid_append _ _) HEq.rfl).trans
        ((RecordDatum.heq_otensor_assoc (laws := laws) _ _ _).trans
          (heq_otensor rfl rfl (List.append_assoc _ _ _).symm (List.append_nil _) HEq.rfl (heq_ocast _ _ _).symm))
    refine (heq_ocomp rfl (by simp) (by simp) hgg hf).trans ?_
    apply heq_of_eq
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) hsn, ocomp_oid_right, cupW_snake_oid hW t]
  apply eq_of_heq
  refine (heq_ocomp rfl (List.append_assoc _ _ _) (List.append_nil _).symm eb
    (heq_ocast rfl (List.append_assoc (X ++ W.word t) (W.word t) (W.word t)) (otensor laws Bc (W.proj t))).symm).trans ?_
  rw [ec, ← ocomp_assoc]
  have hg0 : HEq (otensor laws g (oid laws [])) g := by
    rw [otensor_oid_nil laws g hg.1]
    exact heq_ocast _ _ _
  exact heq_ocomp rfl (List.append_nil _) (List.append_nil _) hg0 ed

/-- **The bend is injective on the maps absorbing the range projection of the bent letter.** -/
theorem bendT_injective (X Y : List (Fin R.letters)) (g : R.OMap (X ++ W.word t) Y) (hg : R.OBimod laws g)
    (hgP : ocomp laws g (otensor laws (oid laws X) (W.proj t)) = g) (h0 : bendT W t X Y g = 0) : g = 0 := by
  have h := unbendT_bendT t hW X Y g hg
  rw [hgP, h0] at h
  rw [← h]
  unfold unbendT
  rw [otensor_zero_left, ocomp_zero_right]

/-- **The bend through a projection of the source**: for `g` absorbing `Q ⊗ 1`, the bend is `(g ⊗ P)(Q ⊗ w)`. -/
theorem bendT_eq_of_proj (X Y : List (Fin R.letters)) (g : R.OMap (X ++ W.word t) Y) (hg : R.OBimod laws g)
    (Q : R.OMap X X) (hQ : R.OBimod laws Q) (hgQ : ocomp laws g (otensor laws Q (oid laws (W.word t))) = g) :
    bendT W t X Y g = ocomp laws (otensor laws g (W.proj t))
      (ocast R (List.append_nil X) (List.append_assoc X (W.word t) (W.word t)).symm
        (otensor laws Q (W.cupW t))) := by
  have hP := hW.obimod_proj t
  have hw := obimod_cupW hW t
  have e1 : otensor laws Q (W.cupW t) =
      ocomp laws (otensor laws Q (oid laws (W.word t ++ W.word t))) (otensor laws (oid laws X) (W.cupW t)) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _), ocomp_oid_right,
      ocomp_oid_left laws _ hw.1]
  have e2 : HEq (ocomp laws (otensor laws g (W.proj t))
        (ocast R (List.append_assoc X (W.word t) (W.word t)).symm (List.append_assoc X (W.word t) (W.word t)).symm
          (otensor laws Q (oid laws (W.word t ++ W.word t)))))
      (otensor laws g (W.proj t)) := by
    have hq : HEq (ocast R (List.append_assoc X (W.word t) (W.word t)).symm (List.append_assoc X (W.word t) (W.word t)).symm
        (otensor laws Q (oid laws (W.word t ++ W.word t))))
        (otensor laws (otensor laws Q (oid laws (W.word t))) (oid laws (W.word t))) :=
      (heq_ocast _ _ _).trans ((heq_otensor rfl rfl rfl rfl HEq.rfl (heq_oid_append _ _)).trans
        (RecordDatum.heq_otensor_assoc (laws := laws) _ _ _).symm)
    refine (heq_ocomp rfl rfl rfl HEq.rfl hq).trans ?_
    apply heq_of_eq
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_otensor hQ (obimod_oid laws _)) hP, hgQ, ocomp_oid_right]
  unfold bendT
  apply eq_of_heq
  symm
  rw [e1]
  have e3 : ocast R (List.append_nil X) (List.append_assoc X (W.word t) (W.word t)).symm
      (ocomp laws (otensor laws Q (oid laws (W.word t ++ W.word t))) (otensor laws (oid laws X) (W.cupW t))) =
      ocomp laws (ocast R (List.append_assoc X (W.word t) (W.word t)).symm
          (List.append_assoc X (W.word t) (W.word t)).symm (otensor laws Q (oid laws (W.word t ++ W.word t))))
        (ocast R (List.append_nil X) (List.append_assoc X (W.word t) (W.word t)).symm
          (otensor laws (oid laws X) (W.cupW t))) := by
    apply eq_of_heq
    refine (heq_ocast _ _ _).trans ?_
    exact heq_ocomp (List.append_nil X) (List.append_assoc _ _ _).symm (List.append_assoc _ _ _).symm
      (heq_ocast _ _ _).symm (heq_ocast _ _ _).symm
  rw [e3, ocomp_assoc]
  exact heq_ocomp rfl rfl rfl (heq_of_eq (eq_of_heq e2)) HEq.rfl

end Bend

end SymPlGH.Paper.Section15Steps
