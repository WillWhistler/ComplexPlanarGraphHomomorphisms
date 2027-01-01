module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeTensor

/-!
# The structural maps of the whole lifts are neutral

Lemma 15.16 (the structure maps are neutral; the symmetry by cabling; the lifted products, units and crossings
pass the whole lifts).

The range projections of the words (`neutralMap_projWord`) and the units of the whole types (`neutralMap_unitW`) are
neutral maps.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open Matrix

namespace RecordDatum

namespace WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}

/-- **The range projection of a word of whole types is neutral.** -/
theorem neutralMap_projWord (hW : W.Laws) (U : List W.T) : W.NeutralMap (W.projWord U) := by
  refine ⟨obimod_projWord hW U, by rw [projWord_idem hW, projWord_idem hW], fun t => ?_⟩
  rw [← (crossT_unitary hW t U).1, ocomp_assoc, (crossT_unitary hW t U).2]

/-- The word of a single type is its word. -/
theorem wword_single (t : W.T) : W.wword [t] = W.word t := by simp [wword]

/-- **The crossing with a one-letter word is the crossing of the two types.** -/
theorem heq_crossT_single (hW : W.Laws) (t t' : W.T) : HEq (W.crossT t [t']) (W.cross t t') := by
  rw [crossT_cons]
  refine (heq_ocast _ _ _).trans ?_
  have e1 : HEq (otensor laws (oid laws (W.word t')) (W.crossT t [])) (otensor laws (oid laws (W.word t')) (W.proj
      t)) :=
    heq_otensor rfl rfl (by simp [wword]) (by simp [wword]) HEq.rfl (W.heq_crossT_nil t)
  have e2 : HEq (W.crossHead t t' []) (W.cross t t') := by
    refine (W.heq_crossHead t t' []).trans ?_
    show HEq (otensor laws (W.cross t t') (oid laws [])) (W.cross t t')
    rw [otensor_oid_nil laws _ (hW.obimod_cross t t').1]
    exact heq_ocast _ _ _
  refine (heq_ocomp (by simp [wword]) (by simp [wword]) (by simp [wword]) e1 e2).trans ?_
  rw [proj_right_cross hW]

/-- A type projection beside the empty identity is heterogeneously the projection. -/
theorem heq_proj_oid_nil (hW : W.Laws) (t : W.T) : HEq (otensor laws (W.proj t) (oid laws [])) (W.proj t) := by
  rw [otensor_oid_nil laws _ (hW.obimod_proj t).1]
  exact heq_ocast _ _ _

/-- The empty identity beside a type projection is heterogeneously the projection. -/
theorem heq_oid_nil_proj (hW : W.Laws) (t : W.T) : HEq (otensor laws (oid laws []) (W.proj t)) (W.proj t) := by
  rw [oid_nil_otensor laws _ (hW.obimod_proj t).1]

/-! ### The units -/

/-- **The unit of a word of whole types**: the tensor product of the units of its types. -/
def unitWord : ∀ U : List W.T, R.OMap [] (W.wword U)
  | [] => oid laws []
  | t :: U => ocast R rfl (W.wword_cons t U).symm (otensor laws (W.unit t) (unitWord U))

/-- The unit word of every word of types is a bimodule map. -/
theorem obimod_unitWord (hW : W.Laws) : ∀ U : List W.T, R.OBimod laws (W.unitWord U)
  | [] => obimod_oid laws []
  | t :: U => obimod_ocast _ _ (obimod_otensor (hW.obimod_unit t) (obimod_unitWord hW U))

/-- The unit word of `t :: U` is the unit of `t` tensored with the unit word of `U`. -/
theorem heq_unitWord_cons (t : W.T) (U : List W.T) :
    HEq (W.unitWord (t :: U)) (otensor laws (W.unit t) (W.unitWord U)) := heq_ocast _ _ _

/-- The unit word of a single type is its unit. -/
theorem heq_unitWord_single (hW : W.Laws) (t : W.T) : HEq (W.unitWord [t]) (W.unit t) := by
  refine (W.heq_unitWord_cons t []).trans ?_
  show HEq (otensor laws (W.unit t) (oid laws [])) (W.unit t)
  rw [otensor_oid_nil laws _ (hW.obimod_unit t).1]
  exact heq_ocast _ _ _

/-- The crossing carries the unit of the second type through the ambient word. -/
theorem cross_unit_eq (hW : W.Laws) (t t' : W.T) :
    ocomp laws (W.cross t t') (otensor laws (W.proj t) (W.unit t')) =
      ocomp laws (W.passPhys t (W.word t')) (ocomp laws (otensor laws (oid laws (W.word t)) (W.unit t'))
        (otensor laws (W.proj t) (oid laws []))) := by
  have hs : otensor laws (W.proj t) (W.unit t') =
      ocomp laws (otensor laws (oid laws (W.word t)) (W.unit t')) (otensor laws (W.proj t) (oid laws [])) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ (hW.obimod_proj t) (hW.obimod_unit t'), ocomp_oid_left laws _
      (hW.obimod_proj t).1, ocomp_oid_right]
  rw [cross_eq_pass hW, ← ocomp_assoc, otensor_ocomp_obimod laws _ _ _ _ (hW.obimod_proj t) (hW.obimod_proj t'),
    hW.proj_idem, hW.proj_unit, hs]

/-- **The unit of a whole type is neutral.** -/
theorem neutralMap_unitWord_single (hW : W.Laws) (t' : W.T) : W.NeutralMap (U := []) (U' := [t']) (W.unitWord [t'])
    := by
  refine ⟨obimod_unitWord hW [t'], ?_, fun t => ?_⟩
  · apply eq_of_heq
    have e0 : ocomp laws (W.unitWord [t']) (W.projWord []) = W.unitWord [t'] := ocomp_oid_right laws _
    have e1 : HEq (W.projWord [t']) (W.proj t') := (W.heq_projWord_cons t' []).trans (heq_proj_oid_nil hW t')
    have e2 : HEq (ocomp laws (W.unitWord [t']) (W.projWord [])) (W.unit t') := by
      rw [e0]
      exact heq_unitWord_single hW t'
    refine (heq_ocomp W.wword_nil (W.wword_single t') (W.wword_single t') e1 e2).trans ?_
    rw [hW.proj_unit]
    exact (heq_unitWord_single hW t').symm
  · apply eq_of_heq
    have hL : HEq (ocomp laws (W.crossT t [t']) (otensor laws (W.proj t) (W.unitWord [t'])))
        (ocomp laws (W.cross t t') (otensor laws (W.proj t) (W.unit t'))) :=
      heq_ocomp rfl (by simp [wword]) (by simp [wword]) (heq_crossT_single hW t t')
        (heq_otensor rfl rfl rfl (W.wword_single t') HEq.rfl (heq_unitWord_single hW t'))
    have hR : HEq (ocomp laws (otensor laws (W.unitWord [t']) (W.proj t)) (W.crossT t []))
        (ocomp laws (otensor laws (W.unit t') (W.proj t)) (otensor laws (oid laws []) (W.proj t))) :=
      heq_ocomp (by rw [W.wword_nil, List.append_nil]; rfl) rfl (by rw [W.wword_single])
        (heq_otensor rfl (W.wword_single t') rfl rfl (heq_unitWord_single hW t') HEq.rfl)
        ((W.heq_crossT_nil t).trans (heq_oid_nil_proj hW t).symm)
    refine hL.trans (HEq.trans ?_ hR.symm)
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (hW.obimod_proj t), ocomp_oid_right, hW.proj_idem,
      cross_unit_eq hW, ocomp_assoc, hW.pass_natural_unit]
    have e3 : HEq (ocomp laws (ocast R (by simp) rfl (otensor laws (W.unit t') (W.proj t)))
        (otensor laws (W.proj t) (oid laws [])))
        (ocomp laws (otensor laws (W.unit t') (W.proj t)) (otensor laws (oid laws []) (W.proj t))) :=
      heq_ocomp (by simp) (by simp) rfl (heq_ocast _ _ _)
        ((heq_proj_oid_nil hW t).trans (heq_oid_nil_proj hW t).symm)
    refine e3.trans ?_
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (hW.obimod_proj t), ocomp_oid_right, hW.proj_idem]

/-- The identity of the empty word is neutral. -/
theorem neutralMap_oid_nil (hW : W.Laws) : W.NeutralMap (U := []) (U' := []) (oid laws []) := by
  refine ⟨obimod_oid laws [], ?_, fun t => ?_⟩
  · change ocomp laws (oid laws []) (ocomp laws (oid laws []) (oid laws [])) = oid laws []
    rw [ocomp_oid_right, ocomp_oid_right]
  apply eq_of_heq
  have h1 : W.word t ++ W.wword [] = W.word t := by rw [W.wword_nil, List.append_nil]
  refine (heq_ocomp h1 h1 rfl (W.heq_crossT_nil t) (heq_proj_oid_nil hW t)).trans ?_
  refine HEq.trans ?_ (heq_ocomp h1 rfl rfl (heq_oid_nil_proj hW t) (W.heq_crossT_nil t)).symm
  exact HEq.rfl

/-- **The unit of a word of whole types is neutral.** -/
theorem neutralMap_unitWord (hW : W.Laws) : ∀ U : List W.T, W.NeutralMap (U := []) (W.unitWord U)
  | [] => neutralMap_oid_nil hW
  | t :: U => by
    have h := neutralMap_otensor hW (neutralMap_unitWord_single hW t) (neutralMap_unitWord hW U)
    have e : ocast R (W.wword_append [] []).symm (W.wword_append [t] U).symm
        (otensor laws (W.unitWord [t]) (W.unitWord U)) = W.unitWord (t :: U) := by
      apply eq_of_heq
      refine (heq_ocast _ _ _).trans (HEq.trans ?_ (W.heq_unitWord_cons t U).symm)
      refine (heq_otensor rfl rfl rfl rfl (W.heq_unitWord_cons t []) HEq.rfl).trans ?_
      refine (heq_otensor_assoc (W.unit t) (oid laws []) (W.unitWord U)).trans ?_
      rw [oid_nil_otensor laws _ (obimod_unitWord hW U).1]
    rwa [e] at h

end WholeLifts

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
