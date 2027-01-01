module

public import SymPlGH.Evaluation.Odd.Record.VerificationInstance
public import SymPlGH.Evaluation.Odd.Record.PassageRange
public import SymPlGH.Evaluation.Odd.Record.PassNaturalProj

@[expose] public section

attribute [local simp] Function.swap

/-!
# The adjoint of a map passing the letters passes the letters

Lemma 15.17 (the projection rule: the verification category is closed under
adjoints; the supplied passages are unitary on the range of the grade-zero projections).

For passages `pass` unitary on the range of projections `Q` cut by a self-adjoint central idempotent `e`
(`RecordDatum.PassRange`):
* `RecordDatum.PassRange.passWord_isom`, `passWord_coisom`: the passage of a word is an isometry on
  `P_U ⊗ 1_b` and a coisometry onto `1_b ⊗ P_U`, `P_U = e·⊗Q`;
* `RecordDatum.PassRange.passNatural_oadj`: a compressed bimodule map `f = e f` that passes the letters has
  an adjoint that passes the letters: `pass_U (f^* ⊗ 1) = pass_U (f^* P_V ⊗ 1) pass_V^* pass_V
  = pass_U pass_U^* (1 ⊗ P_U f^*) pass_V = (1 ⊗ f^*) pass_V`.
* `passNatural_oadj_neutral`: for the uncut passages of the verification input (the cut by the unit of
  `R`), the adjoint of a compressed bimodule map passing the physical letters passes them: the neutral maps
  are closed under adjoints.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws) {p : ℕ} {base : Fin p → Fin R.letters}

/-- **Passages unitary on the neutral range** (Section 15): `pass_a^* pass_a = e (Q_a ⊗ 1)`,
`pass_a pass_a^* = e (1 ⊗ Q_a)`, `pass_a = pass_a (Q_a ⊗ 1)`, for self-adjoint idempotent bimodule
projections `Q_a` and a self-adjoint central idempotent `e` passing the letters, the passages being
natural for the cut projections of words. -/
structure PassRange (pass : R.Passages base) (Q : R.LetterProjections base) (e : R.Reg → L.K) : Prop where
  central : R.IsCentral e
  idem : R.prod e e = e
  star : R.star e = e
  passes : ∀ a, Passes (R.leftMul e) (R.refPassage laws a)
  proj_bimod : ∀ a, R.OBimod laws (Q a)
  proj_idem : ∀ a, ocomp laws (Q a) (Q a) = Q a
  proj_adj : ∀ a, oadj laws (Q a) = Q a
  pass_bimod : ∀ a b, R.OBimod laws (pass a b)
  unitary_left : ∀ a b, ocomp laws (oadj laws (pass a b)) (pass a b) = ocut R e (otensor laws (Q a) (oid laws [b]))
  unitary_right : ∀ a b, ocomp laws (pass a b) (oadj laws (pass a b)) = ocut R e (otensor laws (oid laws [b]) (Q a))
  pass_proj : ∀ a b, pass a b = ocomp laws (pass a b) (otensor laws (Q a) (oid laws [b]))
  natural : ∀ U, R.PassNatural laws pass (ocut R e (projWord laws Q U))

namespace PassRange

variable {laws} {pass : R.Passages base} {Q : R.LetterProjections base} {e : R.Reg → L.K}
  (H : R.PassRange laws pass Q e)

/-- The neutral identity `P_U = e·⊗Q`. -/
abbrev idCut (_H : R.PassRange laws pass Q e) (U : List (Fin p)) : R.OMap (R.jflat base U) (R.jflat base U) :=
  ocut R e (projWord laws Q U)

/-- The cut projection of a letter algebra. -/
abbrev projCut (_H : R.PassRange laws pass Q e) (a : Fin p) : R.OMap [base a, R.dual (base a)] [base a, R.dual (base a)] :=
  ocut R e (Q a)

include H in
/-- The passage of every word passes left multiplication by `e`. -/
theorem passesWord (w : List (Fin R.letters)) : Passes (R.leftMul e) (wordPassage (R.refPassage laws) w) :=
  passes_word laws _ H.passes w

/-- The identity cut of a word is a bimodule map. -/
theorem obimod_idCut (U : List (Fin p)) : R.OBimod laws (H.idCut U) :=
  obimod_ocut H.central (obimod_projWord laws Q H.proj_bimod U)

/-- The projection cut of a piece is a bimodule map. -/
theorem obimod_projCut (a : Fin p) : R.OBimod laws (H.projCut a) := obimod_ocut H.central (H.proj_bimod a)

/-- The identity cut of a word is self-adjoint. -/
theorem oadj_idCut (U : List (Fin p)) : oadj laws (H.idCut U) = H.idCut U := by
  rw [idCut, oadj_ocut laws H.central _ (obimod_projWord laws Q H.proj_bimod U).2.1, H.star,
    projWord_adj laws Q H.proj_bimod H.proj_adj U]

/-- The identity cut of a word is idempotent. -/
theorem idCut_idem (U : List (Fin p)) : ocomp laws (H.idCut U) (H.idCut U) = H.idCut U := by
  have h := H.obimod_idCut U
  rw [idCut, ocomp_ocut_right laws H.central _ _ h.1 h.2.1, ← ocut_ocomp,
    projWord_idem laws Q H.proj_bimod H.proj_idem U, ocut_ocut laws, H.idem]

/-- The projection cut of a piece is idempotent. -/
theorem projCut_idem (a : Fin p) : ocomp laws (H.projCut a) (H.projCut a) = H.projCut a := by
  have h := H.obimod_projCut a
  rw [projCut, ocomp_ocut_right laws H.central _ _ h.1 h.2.1, ← ocut_ocomp, H.proj_idem,
    ocut_ocut laws, H.idem]

/-- The projection cut of `a` tensored with the identity cut of `U` is the cut of `Q a` tensored
with the word projection of `U`. -/
theorem projCut_otensor (a : Fin p) (U : List (Fin p)) :
    otensor laws (H.projCut a) (H.idCut U) = ocut R e (otensor laws (Q a) (projWord laws Q U)) := by
  rw [idCut, otensor_ocut_right laws H.central (H.passesWord _) _ _ (H.obimod_projCut a).2.1, projCut,
    otensor_ocut_left laws H.central, ocut_ocut laws, H.idem]

/-- The identity cut of `a :: U` is the projection cut of `a` tensored with the identity cut of `U`.
-/
theorem heq_idCut_cons (a : Fin p) (U : List (Fin p)) :
    HEq (H.idCut (a :: U)) (otensor laws (H.projCut a) (H.idCut U)) := by
  rw [projCut_otensor]
  exact heq_ocut _ (jflat_cons base a U) (jflat_cons base a U) (heq_ocast _ _ _)

/-- The passage of a word past the letter `b` is an isometry on the identity cut. -/
theorem passWord_isom (b : Fin R.letters) : ∀ U : List (Fin p),
    ocomp laws (oadj laws (passWord laws pass b U))
        (ocomp laws (passWord laws pass b U) (otensor laws (H.idCut U) (oid laws [b]))) =
      otensor laws (H.idCut U) (oid laws [b])
  | [] => VerificationData.oid_sandwich _ (leftLinear_otensor laws _ _)
  | a :: U => by
    have hp := H.pass_bimod a b
    have hq := obimod_passWord laws pass H.pass_bimod b U
    have hpp : ocomp laws (oadj laws (pass a b)) (pass a b) = otensor laws (H.projCut a) (oid laws [b]) := by
      rw [H.unitary_left, ← otensor_ocut_left laws H.central]
    have hidem : ocomp laws (ocomp laws (oadj laws (pass a b)) (pass a b))
        (ocomp laws (oadj laws (pass a b)) (pass a b)) = ocomp laws (oadj laws (pass a b)) (pass a b) := by
      rw [hpp, otensor_ocomp_obimod laws _ _ _ _ (H.obimod_projCut a) (obimod_oid laws _), H.projCut_idem,
        ocomp_oid_right]
    have key := isom_step (pass a b) (passWord laws pass b U) (H.idCut U) (H.projCut a) hp hq
      (H.obimod_idCut U) (H.obimod_projCut a) hpp hidem ((H.natural U b))
      (passWord_isom b U)
    have hS : HEq (passWord laws pass b (a :: U)) (passStep laws (pass a b) (passWord laws pass b U)) :=
      heq_passWord_cons pass b a U
    have hX : HEq (otensor laws (H.idCut (a :: U)) (oid laws [b]))
        (otensor laws (H.projCut a) (otensor laws (H.idCut U) (oid laws [b]))) := by
      refine (heq_otensor (by simp [jflat_cons]) (by simp [jflat_cons]) rfl rfl (H.heq_idCut_cons a U)
        HEq.rfl).trans ?_
      rw [otensor_assoc]
      exact heq_ocast _ _ _
    apply eq_of_heq
    refine HEq.trans ?_ ((heq_of_eq key).trans hX.symm)
    exact heq_ocomp (by simp [jflat_cons]) (by simp [jflat_cons]) (by simp [jflat_cons])
      (heq_oadj (by simp [jflat_cons]) (by simp [jflat_cons]) hS)
      (heq_ocomp (by simp [jflat_cons]) (by simp [jflat_cons]) (by simp [jflat_cons]) hS hX)

/-- **The passage of a word is a coisometry onto the neutral range**:
`pass_U pass_U^* (1_b ⊗ P_U) = 1_b ⊗ P_U` (Section 15). -/
theorem passWord_coisom (b : Fin R.letters) : ∀ U : List (Fin p),
    ocomp laws (passWord laws pass b U)
        (ocomp laws (oadj laws (passWord laws pass b U)) (otensor laws (oid laws [b]) (H.idCut U))) =
      otensor laws (oid laws [b]) (H.idCut U)
  | [] => VerificationData.oid_sandwich' _ (leftLinear_otensor laws _ _)
  | a :: U => by
    have hp := H.pass_bimod a b
    have hpa := obimod_oadj laws hp
    have hq := obimod_passWord laws pass H.pass_bimod b U
    have hppp : ocomp laws (pass a b) (ocomp laws (oadj laws (pass a b)) (pass a b)) =
        ocut R e (pass a b) := by
      rw [H.unitary_left, ocomp_ocut_right laws H.central _ _ hp.1 hp.2.1, ← H.pass_proj]
    have hF : ocomp laws (oadj laws (pass a b)) (ocomp laws (pass a b) (oadj laws (pass a b))) =
        ocut R e (oadj laws (pass a b)) := by
      have h := congrArg (oadj laws) hppp
      rw [oadj_ocomp, oadj_ocomp, oadj_oadj laws _ hp.1, oadj_ocut laws H.central _ hp.2.1,
        H.star, ← ocomp_assoc] at h
      exact h
    have hE : ocut R e (ocomp laws (pass a b) (oadj laws (pass a b))) =
        ocomp laws (pass a b) (oadj laws (pass a b)) := by
      rw [H.unitary_right, ocut_ocut laws, H.idem]
    have key := coisom_step H.central (pass a b) (passWord laws pass b U) (H.idCut U) hp hq
      (H.obimod_idCut U) hF hE (passWord_coisom b U)
    have hS : HEq (passWord laws pass b (a :: U)) (passStep laws (pass a b) (passWord laws pass b U)) :=
      heq_passWord_cons pass b a U
    have hpp : ocomp laws (pass a b) (oadj laws (pass a b)) = otensor laws (oid laws [b]) (H.projCut a) := by
      rw [H.unitary_right, projCut,
        otensor_ocut_right laws H.central (H.passesWord _) _ _ (leftComm_oid laws _)]
    have hX : HEq (otensor laws (oid laws [b]) (H.idCut (a :: U)))
        (otensor laws (ocomp laws (pass a b) (oadj laws (pass a b))) (H.idCut U)) := by
      refine (heq_otensor rfl rfl (by simp [jflat_cons]) (by simp [jflat_cons]) HEq.rfl
        (H.heq_idCut_cons a U)).trans ?_
      rw [hpp, otensor_assoc]
      exact (heq_ocast _ _ _).symm
    apply eq_of_heq
    refine HEq.trans ?_ ((heq_of_eq key).trans hX.symm)
    exact heq_ocomp (by simp [jflat_cons]) (by simp [jflat_cons]) (by simp [jflat_cons]) hS
      (heq_ocomp (by simp [jflat_cons]) (by simp [jflat_cons]) (by simp [jflat_cons])
        (heq_oadj (by simp [jflat_cons]) (by simp [jflat_cons]) hS) hX)


include H in
/-- **The adjoint of a compressed cut bimodule map passing the letters passes the letters**
(Lemma 15.17: the verification category is closed under adjoints). -/
theorem passNatural_oadj {U V : List (Fin p)} (f : R.OMap (R.jflat base U) (R.jflat base V))
    (hf : R.OBimod laws f) (hc : R.Compressed laws Q f) (hcut : ocut R e f = f)
    (hn : R.PassNatural laws pass f) : R.PassNatural laws pass (oadj laws f) := by
  have hPU := H.obimod_idCut U
  have hPV := H.obimod_idCut V
  have hfa := obimod_oadj laws hf
  have hfP : ocomp laws (H.idCut V) (ocomp laws f (H.idCut U)) = f := by
    rw [idCut, idCut, ocomp_ocut_right laws H.central f _ hf.1 hf.2.1, ← ocut_ocomp,
      ocomp_ocut_right laws H.central _ _ (obimod_projWord laws Q H.proj_bimod V).1
        (obimod_projWord laws Q H.proj_bimod V).2.1, ocut_ocut laws, H.idem]
    unfold Compressed compress at hc
    rw [hc, hcut]
  have hfa' : ocomp laws (H.idCut U) (ocomp laws (oadj laws f) (H.idCut V)) = oadj laws f := by
    conv_rhs => rw [← hfP]
    rw [oadj_ocomp, oadj_ocomp, H.oadj_idCut, H.oadj_idCut, ocomp_assoc]
  have hfr : ocomp laws (oadj laws f) (H.idCut V) = oadj laws f := by
    rw [← hfa', ← ocomp_assoc, ← ocomp_assoc, H.idCut_idem, ocomp_assoc]
  have hfl : ocomp laws (H.idCut U) (oadj laws f) = oadj laws f := by
    rw [← hfa', ocomp_assoc, H.idCut_idem]
  intro b
  have hw := obimod_passWord laws pass H.pass_bimod b U
  have hwV := obimod_passWord laws pass H.pass_bimod b V
  have hn' : ocomp laws (otensor laws (oadj laws f) (oid laws [b])) (oadj laws (passWord laws pass b V)) =
      ocomp laws (oadj laws (passWord laws pass b U)) (otensor laws (oid laws [b]) (oadj laws f)) := by
    have h := congrArg (oadj laws) (hn b)
    rw [oadj_ocomp, oadj_ocomp, oadj_otensor laws _ _ hf.2.2 (leftComm_oid laws _),
      oadj_otensor laws _ _ (olin_oid _) hf.2.1, oadj_oid] at h
    exact h
  have s1 : otensor laws (oadj laws f) (oid laws [b]) =
      ocomp laws (otensor laws (oadj laws f) (oid laws [b])) (otensor laws (H.idCut V) (oid laws [b])) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ hPV (obimod_oid laws _), hfr, ocomp_oid_right]
  have s2 : otensor laws (oid laws [b]) (oadj laws f) =
      ocomp laws (otensor laws (oid laws [b]) (H.idCut U)) (otensor laws (oid laws [b]) (oadj laws f)) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) hPU, hfl, ocomp_oid_right]
  have s3 : otensor laws (oid laws [b]) (oadj laws f) =
      ocomp laws (otensor laws (oid laws [b]) (oadj laws f)) (otensor laws (oid laws [b]) (H.idCut V)) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) hfa, ocomp_oid_right, hfr]
  calc ocomp laws (passWord laws pass b U) (otensor laws (oadj laws f) (oid laws [b]))
      = ocomp laws (passWord laws pass b U) (ocomp laws (otensor laws (oadj laws f) (oid laws [b]))
          (ocomp laws (oadj laws (passWord laws pass b V)) (ocomp laws (passWord laws pass b V)
            (otensor laws (H.idCut V) (oid laws [b]))))) := by
        rw [H.passWord_isom b V, ← s1]
    _ = ocomp laws (passWord laws pass b U) (ocomp laws (oadj laws (passWord laws pass b U))
          (ocomp laws (otensor laws (oid laws [b]) (H.idCut U)) (ocomp laws (otensor laws (oid laws [b]) (oadj laws f))
            (ocomp laws (passWord laws pass b V) (otensor laws (H.idCut V) (oid laws [b])))))) := by
        rw [ocomp_assoc laws (otensor laws (oadj laws f) (oid laws [b])) (oadj laws (passWord laws pass b V)), hn',
          ocomp_assoc laws (otensor laws (oid laws [b]) (H.idCut U)) (otensor laws (oid laws [b]) (oadj laws f)),
          ← s2]
        simp only [← ocomp_assoc]
    _ = ocomp laws (otensor laws (oid laws [b]) (oadj laws f))
          (ocomp laws (passWord laws pass b V) (otensor laws (H.idCut V) (oid laws [b]))) := by
        rw [ocomp_assoc laws (oadj laws (passWord laws pass b U)) (otensor laws (oid laws [b]) (H.idCut U)),
          ocomp_assoc laws (passWord laws pass b U), H.passWord_coisom b U,
          ocomp_assoc laws (otensor laws (oid laws [b]) (H.idCut U)) (otensor laws (oid laws [b]) (oadj laws f)), ← s2]
    _ = _ := by
        rw [H.natural V b, ocomp_assoc laws (otensor laws (oid laws [b]) (oadj laws f)), ← s3]

end PassRange

end RecordDatum

open RecordDatum

/-- **The neutral maps are closed under adjoints** (Section 15): for the uncut passages of the verification
input, the adjoint of a compressed bimodule map that passes the physical letters passes them. -/
theorem passNatural_oadj_neutral {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
    (I : VerificationInput R laws) {U V : List (Fin I.pieces)}
    (f : R.OMap (R.jflat I.base U) (R.jflat I.base V)) (hf : R.OBimod laws f)
    (hc : R.Compressed laws I.proj f) (hn : R.PassNatural laws I.pass f) :
    R.PassNatural laws I.pass (oadj laws f) := by
  have hu1 : R.leftMul R.unit = 1 := leftMul_unit laws
  have H : R.PassRange laws I.pass I.proj R.unit :=
    { central := isCentral_unit laws
      idem := by
        apply R.leftMul_injective laws
        rw [← leftMul_mul_leftMul laws, hu1, Matrix.one_mul]
      star := by
        have h := adj_leftMul' laws R.unit
        rw [hu1] at h
        apply R.leftMul_injective laws
        rw [← h, hu1]
        ext i j
        simp [RecordDatum.adj, Matrix.one_apply]
      passes := fun a => by
        rw [hu1, passes_iff, Matrix.one_kronecker_one, Matrix.one_kronecker_one, Matrix.mul_one, Matrix.one_mul]
      proj_bimod := I.proj_bimod
      proj_idem := I.proj_idem
      proj_adj := I.proj_adj
      pass_bimod := I.pass_bimod
      unitary_left := fun a b => by rw [ocut_unit laws]; exact I.pass_unitary_left a b
      unitary_right := fun a b => by rw [ocut_unit laws]; exact I.pass_unitary_right a b
      pass_proj := I.pass_proj
      natural := fun U => by rw [ocut_unit laws]; exact I.natural_id U }
  exact H.passNatural_oadj f hf hc (ocut_unit laws f) hn

end SymPlGH.Evaluation.Odd.Record
