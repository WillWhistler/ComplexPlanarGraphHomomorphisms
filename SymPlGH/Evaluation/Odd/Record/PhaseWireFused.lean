module

public import SymPlGH.Evaluation.Odd.Record.PhaseWireAction
public import SymPlGH.Evaluation.Odd.Record.PhaseActionWhole

/-!
# The opened action of moving wires at the whole lifts

Lemma 15.24 (a moving neutral input passes every ordinary letter by a fixed map and meets its action at its
letter; for a physical test the three inputs run along the interval by the specified passages and act at their
destinations; the restricted passage of a moving word), Lemma 15.17.

* `WholeLifts.wactW`: for whole words `A` entering at the left end of a path `I` and `B` leaving at its right end, a map
  `z : H_A → H_I H_B` acts on `H_A T_I`: the chart of `I` on the `H_I` part of `z`, the wires `B` passing the physical
  letters of `I` by their cabled passages, and the dual letters of the chart capped against the physical letters.
* `WholeLifts.phaseWire`: the opened action at the neutral side of the whole lifts; `WholeLifts.phaseWire_laws`: its
  laws.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace RecordDatum.WholeLifts

variable {W : R.WholeLifts laws}

section Path

variable {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base}

variable (W base) in
/-- **The cap of a path with the leaving wires passing it**: `(1_I ⊗ cap_I ⊗ 1_B) (1_{nflat I} ⊗ pass_B^I)`, from the
nested word of `I` beside the wires `B`, followed by the physical letters of `I`, to the physical letters of `I`
followed by the wires. -/
def wcap (I : List (Fin p)) (B : List W.T) :
    R.OMap ((R.nflat base I ++ W.wword B) ++ I.map base) (I.map base ++ W.wword B) :=
  ocast R (List.append_assoc _ _ _).symm (by simp)
    (ocomp laws (otensor laws (oid laws (I.map base))
        (otensor laws (capWord laws (I.map base)) (oid laws (W.wword B))))
      (ocast R rfl (by simp [nflat])
        (otensor laws (oid laws (R.nflat base I)) (W.passPhysWord B (I.map base)))))

variable (W) in
/-- **The opened action of moving wires along a path** (Section 15): for whole words `A` entering at the left end
of the path `I` and `B` leaving at its right end, a map `z : H_A → H_I H_B` acts as
`(1_I ⊗ cap_I ⊗ 1_B) (1 ⊗ pass_B^I) (((P_I ⊗ 1_B) z) ⊗ 1_I) : H_A T_I → T_I H_B`. -/
def wactW (Ch : W.LocalCharts rd) (A : List W.T) (I : List (Fin p)) (B : List W.T)
    (z : R.OMap (W.wword A) (W.wword (I.map Ch.ty) ++ W.wword B)) :
    R.OMap (W.wword A ++ I.map base) (I.map base ++ W.wword B) :=
  ocomp laws (W.wcap base I B)
    (otensor laws (ocomp laws (otensor laws (W.pathChart Ch I) (oid laws (W.wword B))) z) (oid laws (I.map base)))

/-- The whole-lift wire action is additive. -/
theorem wactW_add (Ch : W.LocalCharts rd) (A : List W.T) (I : List (Fin p)) (B : List W.T)
    (z z' : R.OMap (W.wword A) (W.wword (I.map Ch.ty) ++ W.wword B)) :
    W.wactW Ch A I B (z + z') = W.wactW Ch A I B z + W.wactW Ch A I B z' := by
  unfold wactW
  rw [ocomp_add_right, otensor_add_left, ocomp_add_right]

/-- The whole-lift wire action commutes with scalar multiplication. -/
theorem wactW_smul (Ch : W.LocalCharts rd) (A : List W.T) (I : List (Fin p)) (B : List W.T) (c : L.K)
    (z : R.OMap (W.wword A) (W.wword (I.map Ch.ty) ++ W.wword B)) :
    W.wactW Ch A I B (c • z) = c • W.wactW Ch A I B z := by
  unfold wactW
  rw [ocomp_smul_right, otensor_smul_left, ocomp_smul_right]

/-! ### The laws at the whole lifts -/

section Laws

variable {Ch : W.LocalCharts rd} (hW : W.Laws)
include hW

/-- The whole-lift cap is a bimodule map. -/
theorem obimod_wcap (I : List (Fin p)) (B : List W.T) : R.OBimod laws (W.wcap base I B) :=
  obimod_ocast _ _ (obimod_ocomp (obimod_otensor (obimod_oid laws _)
      (obimod_otensor (obimod_capWord laws _) (obimod_oid laws _)))
    (obimod_ocast _ _ (obimod_otensor (obimod_oid laws _) (obimod_passPhysWord hW B _))))

variable (hC : Ch.Laws)
include hC

/-- **The opened action carries bimodule maps to bimodule maps.** -/
theorem obimod_wactW (A : List W.T) (I : List (Fin p)) (B : List W.T)
    {z : R.OMap (W.wword A) (W.wword (I.map Ch.ty) ++ W.wword B)} (hz : R.OBimod laws z) :
    R.OBimod laws (W.wactW Ch A I B z) :=
  obimod_ocomp (obimod_wcap hW I B) (obimod_otensor (obimod_ocomp (obimod_otensor (obimod_pathChart hW hC I)
    (obimod_oid laws _)) hz) (obimod_oid laws _))

/-- **The opened action commutes with central cuts.** -/
theorem wactW_ocut (A : List W.T) (I : List (Fin p)) (B : List W.T) {c : R.Reg → L.K} (hc : R.IsCentral c)
    (z : R.OMap (W.wword A) (W.wword (I.map Ch.ty) ++ W.wword B)) :
    W.wactW Ch A I B (ocut R c z) = ocut R c (W.wactW Ch A I B z) := by
  have hP : R.OBimod laws (otensor laws (W.pathChart Ch I) (oid laws (W.wword B))) :=
    obimod_otensor (obimod_pathChart hW hC I) (obimod_oid laws _)
  have hK := obimod_wcap (base := base) hW I B
  unfold wactW
  rw [ocomp_ocut_right laws hc _ _ hP.1 hP.2.1, otensor_ocut_left laws hc, ocomp_ocut_right laws hc _ _ hK.1 hK.2.1]

omit hW hC in
/-- **A bimodule map of the entering wires is applied before them.** -/
theorem wactW_comp (A₀ A : List W.T) (I : List (Fin p)) (B : List W.T) {h : R.OMap (W.wword A₀) (W.wword A)}
    (hh : R.OLin laws h) (z : R.OMap (W.wword A) (W.wword (I.map Ch.ty) ++ W.wword B)) :
    W.wactW Ch A₀ I B (ocomp laws z h) =
      ocomp laws (W.wactW Ch A I B z) (otensor laws h (oid laws (I.map base))) := by
  unfold wactW
  rw [ocomp_assoc laws (otensor laws (W.pathChart Ch I) (oid laws (W.wword B))) z h,
    tensor_post _ h hh (I.map base), ocomp_assoc laws]

omit hW hC in
/-- The cap of the empty path is the identity of the wires. -/
theorem heq_wcap_nil (B : List W.T) : HEq (W.wcap base ([] : List (Fin p)) B) (oid laws (W.wword B)) := by
  have k1 : HEq (otensor laws (oid laws (([] : List (Fin p)).map base))
      (otensor laws (capWord laws (([] : List (Fin p)).map base)) (oid laws (W.wword B)))) (oid laws (W.wword B)) := by
    show HEq (otensor laws (oid laws []) (otensor laws (oid laws []) (oid laws (W.wword B)))) _
    rw [otensor_oid_oid laws, otensor_oid_oid laws]
    exact heq_oid (by simp)
  have hp : HEq (W.passPhysWord B (([] : List (Fin p)).map base)) (oid laws (W.wword B)) :=
    heq_ocast (u := W.wword B) (v := W.wword B) _ _ _
  have k2 : HEq (otensor laws (oid laws (R.nflat base ([] : List (Fin p))))
      (W.passPhysWord B (([] : List (Fin p)).map base))) (oid laws (W.wword B)) := by
    refine (heq_otensor (by simp [nflat, revDual]) (by simp [nflat, revDual]) (by simp) (by simp)
      (heq_oid (u' := ([] : List (Fin R.letters))) (by simp [nflat, revDual])) hp).trans ?_
    rw [otensor_oid_oid laws]
    exact heq_oid (by simp)
  unfold wcap
  refine (heq_ocast _ _ _).trans ?_
  refine (heq_ocomp (by simp [nflat, revDual]) (by simp [revDual]) (by simp) k1 ((heq_ocast _ _ _).trans k2)).trans ?_
  exact heq_of_eq (ocomp_oid_right laws _)

omit hW hC in
/-- **On the empty path a bimodule map acts as itself.** -/
theorem heq_wactW_nil (A B : List W.T)
    {z : R.OMap (W.wword A) (W.wword (([] : List (Fin p)).map Ch.ty) ++ W.wword B)} (hz : R.OBimod laws z) :
    HEq (W.wactW Ch A [] B z) z := by
  have ha : ocomp laws (otensor laws (W.pathChart Ch ([] : List (Fin p))) (oid laws (W.wword B))) z = z := by
    have e : otensor laws (W.pathChart Ch ([] : List (Fin p))) (oid laws (W.wword B)) =
        oid laws (W.wword (([] : List (Fin p)).map Ch.ty) ++ W.wword B) := otensor_oid_oid laws [] (W.wword B)
    rw [e]
    exact ocomp_oid_left laws z hz.1
  have hb : HEq (otensor laws (ocomp laws (otensor laws (W.pathChart Ch ([] : List (Fin p))) (oid laws (W.wword B))) z)
      (oid laws (([] : List (Fin p)).map base))) z := by
    rw [ha]
    exact (heq_of_eq (otensor_oid_nil laws z hz.1)).trans (heq_ocast _ _ _)
  have hzB : W.wword (([] : List (Fin p)).map Ch.ty) ++ W.wword B = W.wword B := by simp [wword]
  unfold wactW
  refine (heq_ocomp (by simp) (by simp [nflat, revDual]) (by simp) (heq_wcap_nil (W := W) B)
    (hb.trans (heq_ocast (u' := W.wword A) rfl hzB z).symm)).trans ?_
  rw [ocomp_oid_left laws _ (leftLinear_ocast _ _ hz.1)]
  exact heq_ocast _ _ _

/-- **Without leaving wires the opened action is the bend of the chart by the nested cap**, as `act`. -/
theorem heq_wactW_nilB (A : List W.T) (I : List (Fin p)) (B : List W.T) (hB : B = [])
    {z : R.OMap (W.wword A) (W.wword (I.map Ch.ty) ++ W.wword B)} {y : R.OMap (W.wword A) (W.wword (I.map Ch.ty))}
    (hzy : HEq z y) :
    HEq (W.wactW Ch A I B z)
      (ocomp laws (otensor laws (oid laws (I.map base)) (capWord laws (I.map base)))
        (ocast R rfl (by simp [nflat]) (otensor laws (ocomp laws (W.pathChart Ch I) y) (oid laws (I.map base))))) := by
  subst hB
  have hP := obimod_pathChart hW hC I
  have hcap := obimod_capWord laws (I.map base)
  have hn : W.wword ([] : List W.T) = [] := rfl
  -- the chart beside the empty wires on `z` is the chart on `y`
  have hF : HEq (otensor laws (ocomp laws (otensor laws (W.pathChart Ch I) (oid laws (W.wword []))) z)
      (oid laws (I.map base))) (otensor laws (ocomp laws (W.pathChart Ch I) y) (oid laws (I.map base))) := by
    refine heq_otensor rfl (by simp [wword]) rfl rfl ?_ HEq.rfl
    exact heq_ocomp rfl (by simp [wword]) (by simp [wword])
      ((heq_of_eq (otensor_oid_nil laws _ hP.1)).trans (heq_ocast _ _ _)) hzy
  -- the passage of the empty wires is the identity
  have hS : HEq (ocast R rfl (by simp [nflat] : R.nflat base I ++ (I.map base ++ W.wword []) =
        I.map base ++ ((R.revDual (I.map base) ++ I.map base) ++ W.wword []))
        (otensor laws (oid laws (R.nflat base I)) (W.passPhysWord [] (I.map base))))
      (oid laws (R.nflat base I ++ I.map base)) := by
    refine (heq_ocast _ _ _).trans ?_
    refine (heq_otensor rfl rfl (by simp [wword]) (by simp [wword]) HEq.rfl (heq_passPhysWord_nil _)).trans ?_
    rw [otensor_oid_oid laws]
  -- the cap beside the empty wires is the cap
  have hG : HEq (otensor laws (oid laws (I.map base))
        (otensor laws (capWord laws (I.map base)) (oid laws (W.wword []))))
      (otensor laws (oid laws (I.map base)) (capWord laws (I.map base))) :=
    heq_otensor rfl rfl (by simp [wword]) (by simp [wword]) HEq.rfl
      ((heq_of_eq (otensor_oid_nil laws _ hcap.1)).trans (heq_ocast _ _ _))
  have hFl : R.LeftLinear (otensor laws (ocomp laws (W.pathChart Ch I) y) (oid laws (I.map base))) :=
    leftLinear_otensor laws _ _
  unfold wactW wcap
  refine (heq_ocomp_ocast_left _ _ _ _).trans ?_
  rw [← ocomp_assoc laws]
  refine heq_ocomp rfl (by simp [wword]) (by simp [wword]) hG ?_
  refine (heq_ocomp (w' := R.nflat base I ++ I.map base) rfl (by simp [wword]) (by simp [nflat, hn]) hS
    ((heq_ocast _ _ _).trans hF)).trans ?_
  rw [ocomp_oid_left laws _ hFl]
  exact (heq_ocast _ _ _).symm

end Laws

end Path

variable (S : VerShared R laws) {rd₀ : R.PieceReaders S.base} (Ch : W.LocalCharts rd₀) (c₀ : R.Reg → L.K)

/-- The neutral word of a word of pieces is the whole word of its types. -/
theorem phaseAction_nw (U : List (Fin S.pieces)) : (phaseAction S Ch c₀).nw U = W.wword (U.map Ch.ty) := rfl

/-- The neutral word of a concatenation of pieces is the concatenation of the whole words. -/
theorem phaseAction_nw_append (U U' : List (Fin S.pieces)) :
    (phaseAction S Ch c₀).nw (U ++ U') = W.wword (U.map Ch.ty) ++ W.wword (U'.map Ch.ty) := by
  show W.wword ((U ++ U').map Ch.ty) = _
  simp [wword]

/-- **The opened action of moving wires at the whole lifts** (Section 15): `wactW` on the whole
words of the entering and leaving wires. -/
def phaseWire : PhaseWire (phaseAction S Ch c₀) where
  wact W₁ I W₂ :=
    { toFun := fun z => W.wactW Ch (W₁.map Ch.ty) I (W₂.map Ch.ty)
        (ocast R (phaseAction_nw S Ch c₀ W₁) (phaseAction_nw_append S Ch c₀ I W₂) z)
      map_add' := fun z z' => by rw [ocast_add, wactW_add]; rfl
      map_smul' := fun c z => by rw [ocast_smul, wactW_smul, RingHom.id_apply]; rfl }

variable {S Ch c₀}

/-- **The laws of the opened action at the whole lifts** (Section 15): without wires it is the action of the
states; it carries bimodule maps to bimodule maps and commutes with central cuts; on the empty path a bimodule map acts
as itself; a bimodule map of the entering wires is applied before them; the unit words are bimodule maps. -/
theorem phaseWire_laws (hW : W.Laws) (hC : Ch.Laws) : (phaseWire S Ch c₀).Laws where
  wact_act U y hy := by
    apply eq_of_heq
    refine (heq_wactW_nilB hW hC (List.map Ch.ty []) U (List.map Ch.ty []) rfl
      ((heq_ocast _ _ _).trans (heq_ocast _ _ _))).trans ?_
    refine HEq.trans ?_ (heq_ocast _ _ _).symm
    show HEq _ (W.act Ch U y)
    unfold act
    exact (heq_ocast _ _ _).symm
  obimod_wact W₁ I W₂ z hz := obimod_wactW hW hC _ _ _ (obimod_ocast _ _ hz)
  wact_ocut W₁ I W₂ c hc z := by
    show W.wactW Ch _ I _ (ocast R _ _ (ocut R c z)) = ocut R c (W.wactW Ch _ I _ (ocast R _ _ z))
    rw [← ocut_ocast, wactW_ocut hW hC _ _ _ hc]
  wact_nil W₁ W₂ z hz := by
    apply eq_of_heq
    exact (heq_wactW_nil _ _ (obimod_ocast _ _ hz)).trans ((heq_ocast _ _ _).trans (heq_ocast _ _ _).symm)
  wact_comp W₀ W₁ I W₂ h z hh := by
    show W.wactW Ch _ I _ (ocast R _ _ (ocomp laws z h)) = ocomp laws (W.wactW Ch _ I _ (ocast R _ _ z)) _
    rw [ocast_ocomp laws (phaseAction_nw S Ch c₀ W₀) (phaseAction_nw S Ch c₀ W₁) (phaseAction_nw_append S Ch c₀ I W₂),
      wactW_comp _ _ _ _ (obimod_ocast _ _ hh).2.2]
    rfl
  obimod_unitState U := obimod_unitWord hW _

end RecordDatum.WholeLifts

end SymPlGH.Evaluation.Odd.Record
