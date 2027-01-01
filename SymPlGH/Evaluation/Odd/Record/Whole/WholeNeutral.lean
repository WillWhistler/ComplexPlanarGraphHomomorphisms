module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeLifts
public import SymPlGH.Evaluation.Odd.Record.VerificationInvariants
public import SymPlGH.Evaluation.Odd.Record.PassageWord

@[expose] public section

attribute [local simp] Function.swap

/-!
# The neutral maps of the whole lifts

Lemma 15.16 (the neutral maps: their structure maps, the actual projections thus natural,
adjoints, tensor products, dualities, composites, linear spans and subobjects, with the symmetry by cabling).

The cables of the passages and crossings of the whole types, and the range projections of the words, are bimodule maps;
the projections are self-adjoint idempotents. The neutral maps form a linear space closed under composition.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open Matrix

namespace RecordDatum

namespace WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}

/-! ### The cables are bimodule maps -/

/-- The passage of every word past a letter is a bimodule map. -/
theorem obimod_passWord (hW : W.Laws) (c : Fin R.letters) : ∀ U : List W.T, R.OBimod laws (W.passWord c U)
  | [] => obimod_ocast _ _ (obimod_oid laws [c])
  | t :: U => obimod_ocast _ _ (obimod_ocomp (obimod_otensor (hW.obimod_pass t c) (obimod_oid laws _))
      (obimod_ocast _ _ (obimod_otensor (obimod_oid laws _) (obimod_passWord hW c U))))

/-- The physical passage of a type past every word is a bimodule map. -/
theorem obimod_passPhys (hW : W.Laws) (t : W.T) : ∀ w : List (Fin R.letters), R.OBimod laws (W.passPhys t w)
  | [] => obimod_ocast _ _ (hW.obimod_proj t)
  | c :: w => obimod_ocast _ _ (obimod_ocomp (obimod_otensor (obimod_oid laws _) (obimod_passPhys hW t w))
      (obimod_ocast _ _ (obimod_otensor (hW.obimod_pass t c) (obimod_oid laws _))))

/-- The crossing of a type past every word is a bimodule map. -/
theorem obimod_crossT (hW : W.Laws) (t : W.T) : ∀ U : List W.T, R.OBimod laws (W.crossT t U)
  | [] => obimod_ocast _ _ (hW.obimod_proj t)
  | t' :: U => obimod_ocast _ _ (obimod_ocomp (obimod_otensor (obimod_oid laws _) (obimod_crossT hW t U))
      (obimod_ocast _ _ (obimod_otensor (hW.obimod_cross t t') (obimod_oid laws _))))

/-- The word projection of every word of types is a bimodule map. -/
theorem obimod_projWord (hW : W.Laws) : ∀ U : List W.T, R.OBimod laws (W.projWord U)
  | [] => obimod_oid laws []
  | t :: U => obimod_ocast _ _ (obimod_otensor (hW.obimod_proj t) (obimod_projWord hW U))

/-- The word projection is left linear. -/
theorem leftLinear_projWord (hW : W.Laws) (U : List W.T) : R.LeftLinear (W.projWord U) :=
  (obimod_projWord hW U).1

/-! ### Opened maps up to equalities of words -/

/-- The tensor product of opened maps is associative up to heterogeneous equality. -/
theorem heq_otensor_assoc {u v u' v' u'' v'' : List (Fin R.letters)} (f : R.OMap u v) (g : R.OMap u' v')
    (h : R.OMap u'' v'') : HEq (otensor laws (otensor laws f g) h) (otensor laws f (otensor laws g h)) := by
  rw [otensor_assoc]
  exact heq_ocast _ _ _

/-! ### The passages of the whole types through physical words -/

/-- The physical passage of a type past the empty word is its projection. -/
theorem heq_passPhys_nil (t : W.T) : HEq (W.passPhys t []) (W.proj t) := heq_ocast _ _ _

/-- The physical passage of a type past `c :: w` is the passage past `c` followed by the passage
past `w`. -/
theorem heq_passPhys_cons (t : W.T) (c : Fin R.letters) (w : List (Fin R.letters)) :
    HEq (W.passPhys t (c :: w)) (ocomp laws (otensor laws (oid laws [c]) (W.passPhys t w))
      (ocast R (u' := (W.word t ++ [c]) ++ w) (v' := [c] ++ (W.word t ++ w)) rfl (by simp)
        (otensor laws (W.pass t c) (oid laws w)))) :=
  heq_ocast _ _ _

/-- The passage of a type past a letter absorbs the projection on its target. -/
theorem pass_range (hW : W.Laws) (t : W.T) (c : Fin R.letters) :
    ocomp laws (otensor laws (oid laws [c]) (W.proj t)) (W.pass t c) = W.pass t c := by
  rw [← (hW.pass_unitary t c).2, ← ocomp_assoc, (hW.pass_unitary t c).1, hW.pass_proj]

/-- Tensoring with the identity of `c :: w` reassociates. -/
theorem heq_otensor_oid_cons {u v : List (Fin R.letters)} (f : R.OMap u v) (c : Fin R.letters)
    (w : List (Fin R.letters)) :
    HEq (otensor laws f (oid laws (c :: w))) (otensor laws (otensor laws f (oid laws [c])) (oid laws w)) := by
  refine HEq.trans ?_ (heq_otensor_assoc f (oid laws [c]) (oid laws w)).symm
  rw [otensor_oid_oid]
  exact HEq.rfl

/-- Tensoring the identity of `c :: w` on the left reassociates. -/
theorem heq_otensor_cons_oid {u v : List (Fin R.letters)} (f : R.OMap u v) (c : Fin R.letters)
    (w : List (Fin R.letters)) :
    HEq (otensor laws (oid laws (c :: w)) f) (otensor laws (oid laws [c]) (otensor laws (oid laws w) f)) := by
  refine HEq.trans ?_ (heq_otensor_assoc (oid laws [c]) (oid laws w) f)
  rw [otensor_oid_oid]
  exact HEq.rfl

/-- **The passage through a physical word absorbs the range projection on its source.** -/
theorem passPhys_proj (hW : W.Laws) (t : W.T) : ∀ w : List (Fin R.letters),
    ocomp laws (W.passPhys t w) (otensor laws (W.proj t) (oid laws w)) = W.passPhys t w
  | [] => by
    apply eq_of_heq
    refine HEq.trans (heq_ocomp (List.append_nil _) (List.append_nil _) (by simp) (W.heq_passPhys_nil t) ?_)
      ((congrArg (fun x => HEq x (W.proj t)) (hW.proj_idem t)).mpr HEq.rfl) |>.trans (W.heq_passPhys_nil t).symm
    rw [otensor_oid_nil laws _ (hW.obimod_proj t).1]
    exact heq_ocast _ _ _
  | c :: w => by
    apply eq_of_heq
    refine HEq.trans (heq_ocomp (by simp) (by simp) (by simp) (W.heq_passPhys_cons t c w)
      (heq_otensor_oid_cons (W.proj t) c w)) ?_
    refine HEq.trans ?_ (W.heq_passPhys_cons t c w).symm
    rw [← ocomp_assoc]
    refine heq_ocomp rfl rfl rfl HEq.rfl ?_
    refine HEq.trans (heq_ocomp rfl (by simp) rfl (heq_ocast _ _ _) HEq.rfl) ?_
    refine HEq.trans ?_ (heq_ocast _ _ _).symm
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_otensor (hW.obimod_proj t) (obimod_oid laws _))
      (obimod_oid laws _), hW.pass_proj, ocomp_oid_right]

/-- **The passage through a physical word lands in the range of the projection.** -/
theorem passPhys_range (hW : W.Laws) (t : W.T) : ∀ w : List (Fin R.letters),
    ocomp laws (otensor laws (oid laws w) (W.proj t)) (W.passPhys t w) = W.passPhys t w
  | [] => by
    apply eq_of_heq
    refine HEq.trans (heq_ocomp (List.append_nil _) (by simp) (by simp) ?_ (W.heq_passPhys_nil t))
      ((congrArg (fun x => HEq x (W.proj t)) (hW.proj_idem t)).mpr HEq.rfl) |>.trans (W.heq_passPhys_nil t).symm
    rw [oid_nil_otensor laws _ (hW.obimod_proj t).1]
  | c :: w => by
    apply eq_of_heq
    refine HEq.trans (heq_ocomp (by simp) (by simp) (by simp) (heq_otensor_cons_oid (W.proj t) c w)
      (W.heq_passPhys_cons t c w)) ?_
    refine HEq.trans ?_ (W.heq_passPhys_cons t c w).symm
    rw [ocomp_assoc, otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _)
      (obimod_otensor (obimod_oid laws _) (hW.obimod_proj t)), ocomp_oid_right, passPhys_range hW t w]

/-! ### The range projections of the words -/

/-- The word projection is idempotent. -/
theorem projWord_idem (hW : W.Laws) : ∀ U : List W.T,
    ocomp laws (W.projWord U) (W.projWord U) = W.projWord U
  | [] => ocomp_oid_right laws _
  | t :: U => by
    show ocomp laws (ocast R (W.wword_cons t U).symm (W.wword_cons t U).symm (otensor laws (W.proj t) (W.projWord U)))
        (ocast R (W.wword_cons t U).symm (W.wword_cons t U).symm (otensor laws (W.proj t) (W.projWord U))) =
      ocast R (W.wword_cons t U).symm (W.wword_cons t U).symm (otensor laws (W.proj t) (W.projWord U))
    rw [← ocast_ocomp, otensor_ocomp_obimod laws _ _ _ _ (hW.obimod_proj t) (obimod_projWord hW U),
      hW.proj_idem t, projWord_idem hW U]

/-- The word projection is self-adjoint. -/
theorem oadj_projWord (hW : W.Laws) : ∀ U : List W.T, oadj laws (W.projWord U) = W.projWord U
  | [] => by
    show oadj laws (oid laws []) = oid laws []
    rw [oid_eq_leftExtend, oadj, atUnit_leftExtend, R.adj_one]
  | t :: U => by
    show oadj laws (ocast R (W.wword_cons t U).symm (W.wword_cons t U).symm (otensor laws (W.proj t) (W.projWord U))) =
      ocast R (W.wword_cons t U).symm (W.wword_cons t U).symm (otensor laws (W.proj t) (W.projWord U))
    rw [← ocast_oadj, oadj_otensor laws _ _ (hW.obimod_proj t).2.2 (obimod_projWord hW U).2.1, hW.proj_adj t,
      oadj_projWord hW U]

/-! ### The neutral maps form a linear space closed under composition -/

/-- Zero is neutral. -/
theorem neutralMap_zero {U U' : List W.T} : W.NeutralMap (0 : R.OMap (W.wword U) (W.wword U')) := by
  refine ⟨obimod_zero, ?_, fun t => ?_⟩
  · rw [ocomp_zero_left, ocomp_zero_right]
  · rw [otensor_zero_right, otensor_zero_left, ocomp_zero_right, ocomp_zero_left]

/-- Neutral maps are closed under addition. -/
theorem neutralMap_add {U U' : List W.T} {f g : R.OMap (W.wword U) (W.wword U')} (hf : W.NeutralMap f)
    (hg : W.NeutralMap g) : W.NeutralMap (f + g) := by
  refine ⟨obimod_add hf.1 hg.1, ?_, fun t => ?_⟩
  · rw [ocomp_add_left, ocomp_add_right, hf.2.1, hg.2.1]
  · rw [otensor_add_right, ocomp_add_right, hf.2.2 t, hg.2.2 t, otensor_add_left, ocomp_add_left]

/-- Neutral maps are closed under scalar multiplication. -/
theorem neutralMap_smul {U U' : List W.T} (c : L.K) {f : R.OMap (W.wword U) (W.wword U')} (hf : W.NeutralMap f) :
    W.NeutralMap (c • f) := by
  refine ⟨obimod_smul c hf.1, ?_, fun t => ?_⟩
  · rw [ocomp_smul_left, ocomp_smul_right, hf.2.1]
  · rw [otensor_smul_right, ocomp_smul_right, hf.2.2 t, otensor_smul_left, ocomp_smul_left]

/-- **The neutral maps between two words of whole types**, as a linear space. -/
def neutralSpace (U U' : List W.T) : Submodule L.K (R.OMap (W.wword U) (W.wword U')) where
  carrier := {f | W.NeutralMap f}
  add_mem' := neutralMap_add
  zero_mem' := neutralMap_zero
  smul_mem' := neutralMap_smul

/-- A neutral map absorbs the word projection on the left. -/
theorem projWord_ocomp_of_neutral (hW : W.Laws) {U U' : List W.T} {f : R.OMap (W.wword U) (W.wword U')}
    (hf : W.NeutralMap f) : ocomp laws (W.projWord U') f = f := by
  conv_lhs => rw [← hf.2.1]
  rw [ocomp_assoc, projWord_idem hW]
  exact hf.2.1

/-- A neutral map absorbs the word projection on the right. -/
theorem ocomp_projWord_of_neutral (hW : W.Laws) {U U' : List W.T} {f : R.OMap (W.wword U) (W.wword U')}
    (hf : W.NeutralMap f) : ocomp laws f (W.projWord U) = f := by
  conv_lhs => rw [← hf.2.1]
  rw [← ocomp_assoc, ← ocomp_assoc, projWord_idem hW]
  exact hf.2.1

/-- Tensoring with a type projection on the left is compatible with composition. -/
theorem otensor_proj_ocomp (hW : W.Laws) (t : W.T) {u v w : List (Fin R.letters)} (g : R.OMap v w) (f : R.OMap u v)
    (hg : R.OBimod laws g) :
    otensor laws (W.proj t) (ocomp laws g f) = ocomp laws (otensor laws (W.proj t) g) (otensor laws (W.proj t) f) := by
  rw [otensor_ocomp_obimod laws _ _ _ _ (hW.obimod_proj t) hg, hW.proj_idem t]

/-- Tensoring with a type projection on the right is compatible with composition. -/
theorem otensor_ocomp_proj (hW : W.Laws) (t : W.T) {u v w : List (Fin R.letters)} (g : R.OMap v w) (f : R.OMap u v)
    (hf : R.OBimod laws f) :
    otensor laws (ocomp laws g f) (W.proj t) = ocomp laws (otensor laws g (W.proj t)) (otensor laws f (W.proj t)) := by
  rw [otensor_ocomp_obimod laws _ _ _ _ hf (hW.obimod_proj t), hW.proj_idem t]

/-- **The neutral maps are closed under composition.** -/
theorem neutralMap_ocomp (hW : W.Laws) {U U' U'' : List W.T} {f : R.OMap (W.wword U) (W.wword U')}
    {g : R.OMap (W.wword U') (W.wword U'')} (hf : W.NeutralMap f) (hg : W.NeutralMap g) :
    W.NeutralMap (ocomp laws g f) := by
  refine ⟨obimod_ocomp hg.1 hf.1, ?_, fun t => ?_⟩
  · rw [← ocomp_assoc laws g f, ocomp_projWord_of_neutral hW hf, ocomp_assoc, projWord_ocomp_of_neutral hW hg]
  · rw [otensor_proj_ocomp hW t g f hg.1, ocomp_assoc, hg.2.2 t, ← ocomp_assoc, hf.2.2 t, ocomp_assoc,
      ← otensor_ocomp_proj hW t g f hf.1]

end WholeLifts

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
