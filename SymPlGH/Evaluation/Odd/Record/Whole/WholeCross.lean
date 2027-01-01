module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeNeutral

@[expose] public section

attribute [local simp] Function.swap

/-!
# The crossings of the whole lifts are unitary

Lemma 15.16 (the crossings of the lifts are unitary with inverse the opposite crossing).

The passage of a whole type through a physical word is unitary on the ranges (`passPhys_unitary`), so the crossing
of two whole types, the compressed passage of the first through the ambient word of the second, is unitary on the
ranges with adjoint the opposite crossing (`cross_unitary`, `oadj_cross`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open Matrix

namespace RecordDatum

namespace WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}

/-- **The passage through a physical word is unitary on the ranges.** -/
theorem passPhys_unitary (hW : W.Laws) (t : W.T) : ∀ w : List (Fin R.letters),
    ocomp laws (oadj laws (W.passPhys t w)) (W.passPhys t w) = otensor laws (W.proj t) (oid laws w) ∧
      ocomp laws (W.passPhys t w) (oadj laws (W.passPhys t w)) = otensor laws (oid laws w) (W.proj t)
  | [] => by
    constructor
    · apply eq_of_heq
      refine HEq.trans (heq_ocomp (List.append_nil _) (List.nil_append _) (List.append_nil _)
        (heq_oadj (List.append_nil _) (List.nil_append _) (W.heq_passPhys_nil t)) (W.heq_passPhys_nil t)) ?_
      rw [hW.proj_adj, hW.proj_idem, otensor_oid_nil laws _ (hW.obimod_proj t).1]
      exact (heq_ocast _ _ _).symm
    · apply eq_of_heq
      refine HEq.trans (heq_ocomp (List.nil_append _) (List.append_nil _) (List.nil_append _)
        (W.heq_passPhys_nil t) (heq_oadj (List.append_nil _) (List.nil_append _) (W.heq_passPhys_nil t))) ?_
      rw [hW.proj_adj, hW.proj_idem, oid_nil_otensor laws _ (hW.obimod_proj t).1]
  | c :: w => by
    have ih := passPhys_unitary hW t w
    set X := ocast R (u' := (W.word t ++ [c]) ++ w) (v' := [c] ++ (W.word t ++ w)) rfl (by simp)
      (otensor laws (W.pass t c) (oid laws w)) with hX
    set Y := otensor laws (oid laws [c]) (W.passPhys t w) with hY
    have hYY : ocomp laws (oadj laws Y) Y = otensor laws (oid laws [c]) (otensor laws (W.proj t) (oid laws w)) := by
      rw [hY, oadj_otensor laws _ _ (obimod_oid laws _).2.2 (obimod_passPhys hW t w).2.1,
        otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oadj laws (obimod_passPhys hW t w)), ih.1,
        oadj_oid, ocomp_oid_right]
    have hYY' : ocomp laws Y (ocomp laws (otensor laws (oid laws [c]) (otensor laws (W.proj t) (oid laws w)))
        (oadj laws Y)) = otensor laws (oid laws [c]) (otensor laws (oid laws w) (W.proj t)) := by
      rw [hY, oadj_otensor laws _ _ (obimod_oid laws _).2.2 (obimod_passPhys hW t w).2.1, oadj_oid,
        otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _)
          (obimod_otensor (hW.obimod_proj t) (obimod_oid laws _)),
        otensor_ocomp_obimod laws _ _ _ _ (obimod_ocomp (obimod_oid laws _) (obimod_oid laws _))
          (obimod_passPhys hW t w),
        ocomp_assoc laws (W.passPhys t w), passPhys_proj hW t w, ih.2]
      simp only [ocomp_oid_right]
    have hXX : ocomp laws (oadj laws X)
        (ocomp laws (otensor laws (oid laws [c]) (otensor laws (W.proj t) (oid laws w))) X) =
        otensor laws (otensor laws (W.proj t) (oid laws [c])) (oid laws w) := by
      apply eq_of_heq
      refine HEq.trans (heq_ocomp rfl (by simp) rfl (heq_oadj rfl (by simp) (heq_ocast _ _ _))
        (heq_ocomp rfl (by simp) (by simp) (heq_otensor_assoc (oid laws [c]) (W.proj t) (oid laws w)).symm
          (heq_ocast _ _ _))) ?_
      rw [otensor_ocomp_obimod laws _ _ _ _ (hW.obimod_pass t c) (obimod_oid laws _), pass_range hW t c,
        oadj_otensor laws _ _ (hW.obimod_pass t c).2.2 (obimod_oid laws _).2.1,
        otensor_ocomp_obimod laws _ _ _ _ (hW.obimod_pass t c) (obimod_oadj laws (obimod_oid laws _)),
        (hW.pass_unitary t c).1, oadj_oid]
      simp only [ocomp_oid_right, heq_eq_eq]
    have hXX' : ocomp laws X (oadj laws X) = otensor laws (oid laws [c]) (otensor laws (W.proj t) (oid laws w)) := by
      apply eq_of_heq
      refine HEq.trans (heq_ocomp rfl (by simp) (by simp) (heq_ocast _ _ _) (heq_oadj rfl (by simp) (heq_ocast _ _ _)))
        ?_
      refine HEq.trans ?_ (heq_otensor_assoc (oid laws [c]) (W.proj t) (oid laws w))
      rw [oadj_otensor laws _ _ (hW.obimod_pass t c).2.2 (obimod_oid laws _).2.1,
        otensor_ocomp_obimod laws _ _ _ _ (obimod_oadj laws (hW.obimod_pass t c)) (obimod_oid laws _),
        (hW.pass_unitary t c).2, oadj_oid, ocomp_oid_right]
    constructor
    · apply eq_of_heq
      refine HEq.trans (heq_ocomp (by simp) (by simp) (by simp)
        (heq_oadj (by simp) (by simp) (W.heq_passPhys_cons t c w)) (W.heq_passPhys_cons t c w)) ?_
      refine HEq.trans ?_ (heq_otensor_oid_cons (W.proj t) c w).symm
      rw [oadj_ocomp, ← ocomp_assoc, ocomp_assoc laws (oadj laws Y), hYY, hXX]
    · apply eq_of_heq
      refine HEq.trans (heq_ocomp (by simp) (by simp) (by simp) (W.heq_passPhys_cons t c w)
        (heq_oadj (by simp) (by simp) (W.heq_passPhys_cons t c w))) ?_
      refine HEq.trans ?_ (heq_otensor_cons_oid (W.proj t) c w).symm
      rw [oadj_ocomp, ← ocomp_assoc, ocomp_assoc laws X, hXX', hYY']

/-! ### Splitting a tensor product of maps -/

/-- A tensor product is the composite of the left factor beside the identity and the identity beside
the right factor. -/
theorem otensor_eq_ocomp_left {u v : List (Fin R.letters)} (f : R.OMap u u) (g : R.OMap v v) (hg : R.LeftLinear g) :
    otensor laws f g = ocomp laws (otensor laws f (oid laws v)) (otensor laws (oid laws u) g) := by
  rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _), ocomp_oid_right,
    ocomp_oid_left laws _ hg]

/-- The tensor of two type projections is idempotent. -/
theorem otensor_proj_proj_idem (hW : W.Laws) (t t' : W.T) :
    ocomp laws (otensor laws (W.proj t) (W.proj t')) (otensor laws (W.proj t) (W.proj t')) =
      otensor laws (W.proj t) (W.proj t') := by
  rw [otensor_ocomp_obimod laws _ _ _ _ (hW.obimod_proj t) (hW.obimod_proj t'), hW.proj_idem, hW.proj_idem]

/-! ### The crossings -/

/-- The passage through the ambient word of a type, on the two ranges, is natural for the second range. -/
theorem passPhys_proj_both (hW : W.Laws) (t t' : W.T) :
    ocomp laws (W.passPhys t (W.word t')) (otensor laws (W.proj t) (W.proj t')) =
      ocomp laws (otensor laws (W.proj t') (oid laws (W.word t))) (W.passPhys t (W.word t')) := by
  rw [otensor_eq_ocomp_left (W.proj t) (W.proj t') (hW.obimod_proj t').1, ocomp_assoc, passPhys_proj hW,
    hW.pass_natural_proj]

/-- **The crossing is the passage of the first type through the ambient word of the second, on the source ranges.** -/
theorem cross_eq_pass (hW : W.Laws) (t t' : W.T) :
    W.cross t t' = ocomp laws (W.passPhys t (W.word t')) (otensor laws (W.proj t) (W.proj t')) := by
  rw [hW.cross_eq, passPhys_proj_both hW, ocomp_assoc,
    otensor_ocomp_obimod laws _ _ _ _ (hW.obimod_proj t') (hW.obimod_proj t), hW.proj_idem, ocomp_oid_right,
    otensor_eq_ocomp_left (W.proj t') (W.proj t) (hW.obimod_proj t).1, ← ocomp_assoc, passPhys_range hW]

/-- The crossing of two types is the passage of the second word past the first. -/
theorem cross_eq_pass' (hW : W.Laws) (t t' : W.T) :
    W.cross t t' = ocomp laws (otensor laws (W.proj t') (oid laws (W.word t))) (W.passPhys t (W.word t')) := by
  rw [cross_eq_pass hW, passPhys_proj_both hW]

/-- The crossing absorbs the type projections on its source. -/
theorem cross_proj (hW : W.Laws) (t t' : W.T) :
    ocomp laws (W.cross t t') (otensor laws (W.proj t) (W.proj t')) = W.cross t t' := by
  rw [cross_eq_pass hW, ← ocomp_assoc, otensor_proj_proj_idem hW]

/-- The crossing absorbs the type projections on its target. -/
theorem proj_cross (hW : W.Laws) (t t' : W.T) :
    ocomp laws (otensor laws (W.proj t') (W.proj t)) (W.cross t t') = W.cross t t' := by
  rw [hW.cross_eq, ocomp_assoc, otensor_proj_proj_idem hW]

/-- The tensor of two type projections is self-adjoint. -/
theorem oadj_otensor_proj (hW : W.Laws) (t t' : W.T) :
    oadj laws (otensor laws (W.proj t) (W.proj t')) = otensor laws (W.proj t) (W.proj t') := by
  rw [oadj_otensor laws _ _ (hW.obimod_proj t).2.2 (hW.obimod_proj t').2.1, hW.proj_adj, hW.proj_adj]

/-- **The crossing of two whole types is unitary on the ranges.** -/
theorem cross_unitary (hW : W.Laws) (t t' : W.T) :
    ocomp laws (oadj laws (W.cross t t')) (W.cross t t') = otensor laws (W.proj t) (W.proj t') ∧
      ocomp laws (W.cross t t') (oadj laws (W.cross t t')) = otensor laws (W.proj t') (W.proj t) := by
  have hc := cross_eq_pass hW t t'
  constructor
  · rw [hc, oadj_ocomp, oadj_otensor_proj hW, ← ocomp_assoc, ocomp_assoc laws (oadj laws (W.passPhys t _)),
      (passPhys_unitary hW t _).1, ocomp_assoc,
      otensor_ocomp_obimod laws _ _ _ _ (hW.obimod_proj t) (hW.obimod_proj t'), hW.proj_idem, ocomp_oid_right,
      otensor_proj_proj_idem hW]
  · rw [hc, oadj_ocomp, oadj_otensor_proj hW, ocomp_assoc, ← ocomp_assoc laws (W.passPhys t _),
      otensor_proj_proj_idem hW, passPhys_proj_both hW, ← ocomp_assoc, (passPhys_unitary hW t _).2,
      otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _), ocomp_oid_right,
      ocomp_oid_left laws _ (hW.obimod_proj t).1]

/-- The crossing absorbs the left type projection on its source. -/
theorem cross_proj_left (hW : W.Laws) (t t' : W.T) :
    ocomp laws (W.cross t t') (otensor laws (W.proj t) (oid laws (W.word t'))) = W.cross t t' := by
  rw [cross_eq_pass hW, ← ocomp_assoc, otensor_ocomp_obimod laws _ _ _ _ (hW.obimod_proj t) (hW.obimod_proj t'),
    hW.proj_idem, ocomp_oid_right]

/-- The crossing absorbs the right type projection on its source. -/
theorem cross_proj_right (hW : W.Laws) (t t' : W.T) :
    ocomp laws (W.cross t t') (otensor laws (oid laws (W.word t)) (W.proj t')) = W.cross t t' := by
  rw [cross_eq_pass hW, ← ocomp_assoc, otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (hW.obimod_proj t'),
    hW.proj_idem, ocomp_oid_right]

/-- The crossing absorbs the left type projection on its target. -/
theorem proj_left_cross (hW : W.Laws) (t t' : W.T) :
    ocomp laws (otensor laws (W.proj t') (oid laws (W.word t))) (W.cross t t') = W.cross t t' := by
  rw [cross_eq_pass' hW, ocomp_assoc, otensor_ocomp_obimod laws _ _ _ _ (hW.obimod_proj t') (obimod_oid laws _),
    hW.proj_idem, ocomp_oid_right]

/-- The crossing absorbs the right type projection on its target. -/
theorem proj_right_cross (hW : W.Laws) (t t' : W.T) :
    ocomp laws (otensor laws (oid laws (W.word t')) (W.proj t)) (W.cross t t') = W.cross t t' := by
  conv_lhs => rw [← proj_cross hW t t']
  rw [ocomp_assoc, otensor_ocomp_obimod laws _ _ _ _ (hW.obimod_proj t') (hW.obimod_proj t), hW.proj_idem,
    ocomp_oid_left laws _ (hW.obimod_proj t').1, proj_cross hW]

/-! ### The crossing of a type with a word of types -/

/-- The crossing of a type past the empty word is its projection. -/
theorem heq_crossT_nil (t : W.T) : HEq (W.crossT t []) (W.proj t) := heq_ocast _ _ _

/-- The crossing of a type past `t' :: U` is the crossing past `t'` followed by the crossing past
`U`. -/
theorem heq_crossT_cons (t t' : W.T) (U : List W.T) :
    HEq (W.crossT t (t' :: U)) (ocomp laws (otensor laws (oid laws (W.word t')) (W.crossT t U))
      (ocast R (u' := W.word t ++ (W.word t' ++ W.wword U)) (v' := W.word t' ++ (W.word t ++ W.wword U))
        (by simp) (by simp) (otensor laws (W.cross t t') (oid laws (W.wword U))))) :=
  heq_ocast _ _ _

/-- The word projection of `t :: U` is the projection of `t` tensored with that of `U`. -/
theorem heq_projWord_cons (t : W.T) (U : List W.T) :
    HEq (W.projWord (t :: U)) (otensor laws (W.proj t) (W.projWord U)) := heq_ocast _ _ _

/-- The crossing of a type past a word is left linear. -/
theorem leftLinear_crossT (hW : W.Laws) (t : W.T) (U : List W.T) : R.LeftLinear (W.crossT t U) :=
  (obimod_crossT hW t U).1

/-- **The crossing of a type with the first type of a word**, on the whole word. -/
def crossHead (t t' : W.T) (U : List W.T) :
    R.OMap (W.word t ++ (W.word t' ++ W.wword U)) (W.word t' ++ (W.word t ++ W.wword U)) :=
  ocast R (List.append_assoc _ _ _) (List.append_assoc _ _ _) (otensor laws (W.cross t t') (oid laws (W.wword U)))

/-- The crossing of a type past `t' :: U`, in terms of the head crossing. -/
theorem crossT_cons (t t' : W.T) (U : List W.T) :
    W.crossT t (t' :: U) = ocast R (by simp [wword]) (by simp [wword])
      (ocomp laws (otensor laws (oid laws (W.word t')) (W.crossT t U)) (W.crossHead t t' U)) := rfl

/-- Tensoring with two identities is tensoring with the identity of the concatenation. -/
theorem otensor_oid_append_eq {u v : List (Fin R.letters)} (f : R.OMap u v) (w w' : List (Fin R.letters)) :
    otensor laws f (oid laws (w ++ w')) =
      ocast R (List.append_assoc _ _ _) (List.append_assoc _ _ _)
        (otensor laws (otensor laws f (oid laws w)) (oid laws w')) := by
  rw [otensor_assoc, ocast_ocast, otensor_oid_oid]
  rfl

/-- The crossing with the first type absorbs the range projection of the crossing type. -/
theorem crossHead_proj_left (hW : W.Laws) (t t' : W.T) (U : List W.T) :
    ocomp laws (W.crossHead t t' U) (otensor laws (W.proj t) (oid laws (W.word t' ++ W.wword U))) =
      W.crossHead t t' U := by
  rw [otensor_oid_append_eq, crossHead, ← ocast_ocomp, otensor_ocomp_obimod laws _ _ _ _
    (obimod_otensor (hW.obimod_proj t) (obimod_oid laws _)) (obimod_oid laws _), cross_proj_left hW, ocomp_oid_right]

/-- **The crossing with a word absorbs the range projection of the type on its source.** -/
theorem crossT_proj_left (hW : W.Laws) (t : W.T) : ∀ U : List W.T,
    ocomp laws (W.crossT t U) (otensor laws (W.proj t) (oid laws (W.wword U))) = W.crossT t U
  | [] => by
    apply eq_of_heq
    have e1 : HEq (otensor laws (W.proj t) (oid laws (W.wword []))) (W.proj t) := by
      show HEq (otensor laws (W.proj t) (oid laws [])) (W.proj t)
      rw [otensor_oid_nil laws _ (hW.obimod_proj t).1]
      exact heq_ocast _ _ _
    have e2 : HEq (ocomp laws (W.crossT t []) (otensor laws (W.proj t) (oid laws (W.wword []))))
        (ocomp laws (W.proj t) (W.proj t)) :=
      heq_ocomp (by simp [wword]) (by simp [wword]) (by simp [wword]) (W.heq_crossT_nil t) e1
    rw [hW.proj_idem] at e2
    exact e2.trans (W.heq_crossT_nil t).symm
  | t' :: U => by
    have hX : ocomp laws (ocomp laws (otensor laws (oid laws (W.word t')) (W.crossT t U)) (W.crossHead t t' U))
        (otensor laws (W.proj t) (oid laws (W.word t' ++ W.wword U))) =
        ocomp laws (otensor laws (oid laws (W.word t')) (W.crossT t U)) (W.crossHead t t' U) := by
      rw [← ocomp_assoc, crossHead_proj_left hW]
    apply eq_of_heq
    rw [crossT_cons]
    refine HEq.trans (heq_ocomp (by simp [wword]) (by simp [wword]) (by simp [wword]) (heq_ocast _ _ _)
      (heq_otensor rfl rfl (W.wword_cons t' U) (W.wword_cons t' U) HEq.rfl (heq_oid (W.wword_cons t' U)))) ?_
    rw [hX]
    exact (heq_ocast _ _ _).symm

/-- The head crossing is heterogeneously the crossing beside the identity of the word. -/
theorem heq_crossHead (t t' : W.T) (U : List W.T) :
    HEq (W.crossHead t t' U) (otensor laws (W.cross t t') (oid laws (W.wword U))) := heq_ocast _ _ _

/-- The head crossing is a bimodule map. -/
theorem obimod_crossHead (hW : W.Laws) (t t' : W.T) (U : List W.T) : R.OBimod laws (W.crossHead t t' U) :=
  obimod_ocast _ _ (obimod_otensor (hW.obimod_cross t t') (obimod_oid laws _))

/-- The head crossing conjugates a projection of the tail into the tensor product of the two ranges. -/
theorem crossHead_conj (hW : W.Laws) (t t' : W.T) (U : List W.T) (G : R.OMap (W.wword U) (W.wword U))
    (hG : R.OBimod laws G) :
    ocomp laws (oadj laws (W.crossHead t t' U))
        (ocomp laws (otensor laws (oid laws (W.word t')) (otensor laws (W.proj t) G)) (W.crossHead t t' U)) =
      otensor laws (W.proj t) (otensor laws (W.proj t') G) := by
  apply eq_of_heq
  refine HEq.trans (heq_ocomp (List.append_assoc _ _ _).symm (List.append_assoc _ _ _).symm
    (List.append_assoc _ _ _).symm
    (heq_oadj (List.append_assoc _ _ _).symm (List.append_assoc _ _ _).symm (W.heq_crossHead t t' U))
    (heq_ocomp (List.append_assoc _ _ _).symm (List.append_assoc _ _ _).symm (List.append_assoc _ _ _).symm
      (heq_otensor_assoc (oid laws (W.word t')) (W.proj t) G).symm (W.heq_crossHead t t' U))) ?_
  refine HEq.trans ?_ (heq_otensor_assoc (W.proj t) (W.proj t') G)
  rw [otensor_ocomp_obimod laws _ _ _ _ (hW.obimod_cross t t') hG,
    oadj_otensor laws _ _ (hW.obimod_cross t t').2.2 (obimod_oid laws _).2.1, oadj_oid,
    otensor_ocomp_obimod laws _ _ _ _ (obimod_ocomp (obimod_otensor (obimod_oid laws _) (hW.obimod_proj t))
      (hW.obimod_cross t t')) (obimod_oid laws _), proj_right_cross hW, (cross_unitary hW t t').1,
    ocomp_oid_right, ocomp_oid_left laws _ hG.1]

/-- The head crossing conjugates back into the tensor product of the two ranges and the tail. -/
theorem crossHead_conj' (hW : W.Laws) (t t' : W.T) (U : List W.T) :
    ocomp laws (W.crossHead t t' U) (oadj laws (W.crossHead t t' U)) =
      otensor laws (W.proj t') (otensor laws (W.proj t) (oid laws (W.wword U))) := by
  apply eq_of_heq
  refine HEq.trans (heq_ocomp (List.append_assoc _ _ _).symm (List.append_assoc _ _ _).symm
    (List.append_assoc _ _ _).symm (W.heq_crossHead t t' U)
    (heq_oadj (List.append_assoc _ _ _).symm (List.append_assoc _ _ _).symm (W.heq_crossHead t t' U))) ?_
  refine HEq.trans ?_ (heq_otensor_assoc (W.proj t') (W.proj t) (oid laws (W.wword U)))
  rw [oadj_otensor laws _ _ (hW.obimod_cross t t').2.2 (obimod_oid laws _).2.1, oadj_oid,
    otensor_ocomp_obimod laws _ _ _ _ (obimod_oadj laws (hW.obimod_cross t t')) (obimod_oid laws _),
    (cross_unitary hW t t').2, ocomp_oid_right]

/-- **The crossing with a word is unitary on the ranges.** -/
theorem crossT_unitary (hW : W.Laws) (t : W.T) : ∀ U : List W.T,
    ocomp laws (oadj laws (W.crossT t U)) (W.crossT t U) = otensor laws (W.proj t) (W.projWord U) ∧
      ocomp laws (W.crossT t U) (oadj laws (W.crossT t U)) = otensor laws (W.projWord U) (W.proj t)
  | [] => by
    constructor
    · apply eq_of_heq
      refine HEq.trans (heq_ocomp (by simp [wword]) (by simp [wword]) (by simp [wword])
        (heq_oadj (by simp [wword]) (by simp [wword]) (W.heq_crossT_nil t)) (W.heq_crossT_nil t)) ?_
      rw [hW.proj_adj, hW.proj_idem]
      show HEq (W.proj t) (otensor laws (W.proj t) (oid laws []))
      rw [otensor_oid_nil laws _ (hW.obimod_proj t).1]
      exact (heq_ocast _ _ _).symm
    · apply eq_of_heq
      refine HEq.trans (heq_ocomp (by simp [wword]) (by simp [wword]) (by simp [wword])
        (W.heq_crossT_nil t) (heq_oadj (by simp [wword]) (by simp [wword]) (W.heq_crossT_nil t))) ?_
      rw [hW.proj_adj, hW.proj_idem]
      show HEq (W.proj t) (otensor laws (oid laws []) (W.proj t))
      rw [oid_nil_otensor laws _ (hW.obimod_proj t).1]
  | t' :: U => by
    have ih := crossT_unitary hW t U
    have hA1 : ocomp laws (oadj laws (otensor laws (oid laws (W.word t')) (W.crossT t U)))
        (otensor laws (oid laws (W.word t')) (W.crossT t U)) =
        otensor laws (oid laws (W.word t')) (otensor laws (W.proj t) (W.projWord U)) := by
      rw [oadj_otensor laws _ _ (obimod_oid laws _).2.2 (obimod_crossT hW t U).2.1, oadj_oid,
        otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oadj laws (obimod_crossT hW t U)), ih.1,
        ocomp_oid_right]
    have hA2 : ocomp laws (otensor laws (oid laws (W.word t')) (W.crossT t U))
        (ocomp laws (otensor laws (W.proj t') (otensor laws (W.proj t) (oid laws (W.wword U))))
          (oadj laws (otensor laws (oid laws (W.word t')) (W.crossT t U)))) =
        otensor laws (W.proj t') (otensor laws (W.projWord U) (W.proj t)) := by
      rw [oadj_otensor laws _ _ (obimod_oid laws _).2.2 (obimod_crossT hW t U).2.1, oadj_oid,
        otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_otensor (hW.obimod_proj t) (obimod_oid laws _)),
        otensor_ocomp_obimod laws _ _ _ _ (obimod_ocomp (hW.obimod_proj t') (obimod_oid laws _))
          (obimod_crossT hW t U), ocomp_assoc laws (W.crossT t U), crossT_proj_left hW, ih.2, ocomp_oid_right,
        ocomp_oid_left laws _ (hW.obimod_proj t').1]
    constructor
    · apply eq_of_heq
      rw [crossT_cons]
      refine HEq.trans (heq_ocomp (by simp [wword]) (by simp [wword]) (by simp [wword])
        (heq_oadj (by simp [wword]) (by simp [wword]) (heq_ocast _ _ _)) (heq_ocast _ _ _)) ?_
      refine HEq.trans ?_ (heq_otensor rfl rfl (W.wword_cons t' U).symm (W.wword_cons t' U).symm HEq.rfl
        (W.heq_projWord_cons t' U).symm)
      rw [oadj_ocomp, ← ocomp_assoc, ocomp_assoc laws (oadj laws (otensor laws (oid laws (W.word t')) (W.crossT t U))),
        hA1, crossHead_conj hW t t' U _ (obimod_projWord hW U)]
    · apply eq_of_heq
      rw [crossT_cons]
      refine HEq.trans (heq_ocomp (by simp [wword]) (by simp [wword]) (by simp [wword])
        (heq_ocast _ _ _) (heq_oadj (by simp [wword]) (by simp [wword]) (heq_ocast _ _ _))) ?_
      refine HEq.trans ?_ (heq_otensor (W.wword_cons t' U).symm (W.wword_cons t' U).symm rfl rfl
        (W.heq_projWord_cons t' U).symm HEq.rfl)
      refine HEq.trans ?_ (heq_otensor_assoc (W.proj t') (W.projWord U) (W.proj t)).symm
      rw [oadj_ocomp, ← ocomp_assoc, ocomp_assoc laws (W.crossHead t t' U), crossHead_conj' hW, hA2]

/-- **The neutral maps are closed under adjoints.** -/
theorem neutralMap_oadj (hW : W.Laws) {U U' : List W.T} {f : R.OMap (W.wword U) (W.wword U')}
    (hf : W.NeutralMap f) : W.NeutralMap (oadj laws f) := by
  have hfl : ocomp laws (W.projWord U') f = f := projWord_ocomp_of_neutral hW hf
  have hfr : ocomp laws f (W.projWord U) = f := ocomp_projWord_of_neutral hW hf
  have hal : ocomp laws (W.projWord U) (oadj laws f) = oadj laws f := by
    rw [← oadj_projWord hW U, ← oadj_ocomp, hfr]
  have har : ocomp laws (oadj laws f) (W.projWord U') = oadj laws f := by
    rw [← oadj_projWord hW U', ← oadj_ocomp, hfl]
  refine ⟨obimod_oadj laws hf.1, ?_, fun t => ?_⟩
  · rw [har, hal]
  · have h5a : ocomp laws (otensor laws (W.proj t) (oadj laws f)) (oadj laws (W.crossT t U')) =
        ocomp laws (oadj laws (W.crossT t U)) (otensor laws (oadj laws f) (W.proj t)) := by
      have h := congrArg (oadj laws) (hf.2.2 t)
      rwa [oadj_ocomp, oadj_ocomp, oadj_otensor laws _ _ (hW.obimod_proj t).2.2 hf.1.2.1,
        oadj_otensor laws _ _ hf.1.2.2 (hW.obimod_proj t).2.1, hW.proj_adj] at h
    calc ocomp laws (W.crossT t U) (otensor laws (W.proj t) (oadj laws f))
        = ocomp laws (W.crossT t U) (ocomp laws (otensor laws (W.proj t) (oadj laws f))
            (otensor laws (W.proj t) (W.projWord U'))) := by
          rw [otensor_ocomp_obimod laws _ _ _ _ (hW.obimod_proj t) (obimod_oadj laws hf.1), hW.proj_idem, har]
      _ = ocomp laws (W.crossT t U) (ocomp laws (otensor laws (W.proj t) (oadj laws f))
            (ocomp laws (oadj laws (W.crossT t U')) (W.crossT t U'))) := by
          rw [(crossT_unitary hW t U').1]
      _ = ocomp laws (ocomp laws (W.crossT t U) (oadj laws (W.crossT t U)))
            (ocomp laws (otensor laws (oadj laws f) (W.proj t)) (W.crossT t U')) := by
          rw [ocomp_assoc laws (otensor laws (W.proj t) (oadj laws f)), h5a,
            ← ocomp_assoc laws (oadj laws (W.crossT t U)), ocomp_assoc laws (W.crossT t U)]
      _ = ocomp laws (otensor laws (W.projWord U) (W.proj t))
            (ocomp laws (otensor laws (oadj laws f) (W.proj t)) (W.crossT t U')) := by
          rw [(crossT_unitary hW t U).2]
      _ = ocomp laws (otensor laws (oadj laws f) (W.proj t)) (W.crossT t U') := by
          rw [ocomp_assoc, otensor_ocomp_obimod laws _ _ _ _ (obimod_oadj laws hf.1) (hW.obimod_proj t), hal,
            hW.proj_idem]

end WholeLifts

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
