module

public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedMonoidal
public import SymPlGH.Evaluation.Odd.Record.NeutralCategory

/-!
# The passage of a word of letter algebras: append law and adjoint naturality

Lemma 15.24 (a structural neutral tensor on a subword is carried past a preceding physical letter by the
supplied passage), Lemma 15.17 (the projection rule: neutral maps pass the physical letters by the supplied passages),
Lemma 13.25 (opened maps).

* `heq_ocomp`, `heq_otensor`, `heq_ocast`, `heq_oid`, `heq_otensor_assoc`: composition, tensor product and
  identities of opened maps respect equalities of their words; transport is invisible up to `HEq`.
* `oadj_oid`: the adjoint of an identity is the identity.
* `passWord_append`: the passage of `U₁ U₂` past a letter `b` is the passage of `U₂` followed by the
  passage of `U₁`.
* `VerificationData.passWord_adj_natural`: the adjoint passages are natural for neutral maps,
  `pass_V^* (1_b ⊗ f) = (f ⊗ 1_b) pass_U^*`, from the naturality of the passages at `f^*`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-! ## Opened maps up to equalities of words -/

/-- Composition respects heterogeneous equality along equalities of words. -/
theorem heq_ocomp {u v w u' v' w' : List (Fin R.letters)} (hu : u = u') (hv : v = v') (hw : w = w')
    {g : R.OMap v w} {g' : R.OMap v' w'} {f : R.OMap u v} {f' : R.OMap u' v'} (hg : HEq g g')
    (hf : HEq f f') : HEq (ocomp laws g f) (ocomp laws g' f') := by
  subst hu hv hw
  cases eq_of_heq hg
  cases eq_of_heq hf
  rfl

/-- The tensor product respects heterogeneous equality along equalities of words. -/
theorem heq_otensor {u v u' v' u₂ v₂ u₂' v₂' : List (Fin R.letters)} (hu : u = u₂) (hv : v = v₂)
    (hu' : u' = u₂') (hv' : v' = v₂') {f : R.OMap u v} {f₂ : R.OMap u₂ v₂} {g : R.OMap u' v'}
    {g₂ : R.OMap u₂' v₂'} (hf : HEq f f₂) (hg : HEq g g₂) :
    HEq (otensor laws f g) (otensor laws f₂ g₂) := by
  subst hu hv hu' hv'
  cases eq_of_heq hf
  cases eq_of_heq hg
  rfl

/-- A transported map is heterogeneously equal to the map. -/
theorem heq_ocast {u v u' v' : List (Fin R.letters)} (hu : u = u') (hv : v = v') (f : R.OMap u v) :
    HEq (ocast R hu hv f) f := by
  subst hu hv
  rfl

/-- The identities of equal words are heterogeneously equal. -/
theorem heq_oid {u u' : List (Fin R.letters)} (hu : u = u') : HEq (oid laws u) (oid laws u') := by
  subst hu
  rfl

/-- Composing a transported map with `f` equals composing the map with the inversely transported
`f`. -/
theorem heq_ocomp_ocast_left {u v w v' w' : List (Fin R.letters)} (hv : v = v') (hw : w = w')
    (g : R.OMap v w) (f : R.OMap u v') :
    HEq (ocomp laws (ocast R hv hw g) f) (ocomp laws g (ocast R rfl hv.symm f)) := by
  subst hv hw
  rfl

/-- The tensor product of opened maps is associative up to heterogeneous equality. -/
theorem heq_otensor_assoc {u v u' v' u'' v'' : List (Fin R.letters)} (f : R.OMap u v)
    (g : R.OMap u' v') (h : R.OMap u'' v'') :
    HEq (otensor laws (otensor laws f g) h) (otensor laws f (otensor laws g h)) := by
  rw [otensor_assoc]
  exact heq_ocast _ _ _

/-! ## Identities and passages are bimodule maps -/

/-- The adjoint of an identity is the identity. -/
theorem oadj_oid (u : List (Fin R.letters)) : oadj laws (oid laws u) = oid laws u := by
  rw [oadj, oid_eq_leftExtend, atUnit_leftExtend, R.adj_one]

variable {p : ℕ} {base : Fin p → Fin R.letters}

/-- The passage of `a :: U` past `b` is the passage of `U` beside the cup pair of `a`, followed by
    the passage of `a`. -/
theorem heq_passWord_cons (pass : R.Passages base) (b : Fin R.letters) (a : Fin p) (U : List (Fin p)) :
    HEq (passWord laws pass b (a :: U))
      (ocomp laws (otensor laws (pass a b) (oid laws (R.jflat base U)))
        (ocast R (v' := ([base a, R.dual (base a)] ++ [b]) ++ R.jflat base U) rfl (by simp)
          (otensor laws (oid laws [base a, R.dual (base a)]) (passWord laws pass b U)))) :=
  heq_ocast _ _ _

/-- **The append law of the passage of a word**: `U₁ U₂` passes `b` as `U₂` does and then `U₁`. -/
theorem passWord_append (pass : R.Passages base) (hp : ∀ a b, R.OBimod laws (pass a b))
    (b : Fin R.letters) : ∀ U₁ U₂ : List (Fin p),
    passWord laws pass b (U₁ ++ U₂) =
      ocast R (by simp [jflat_append]) (by simp [jflat_append])
        (ocomp laws (otensor laws (passWord laws pass b U₁) (oid laws (R.jflat base U₂)))
          (ocast R rfl (by simp) (otensor laws (oid laws (R.jflat base U₁)) (passWord laws pass b U₂))))
  | [], U₂ => by
    apply eq_of_heq
    refine HEq.trans ?_ (heq_ocast _ _ _).symm
    have h1 : otensor laws (oid laws (R.jflat base [])) (passWord laws pass b U₂) =
        passWord laws pass b U₂ :=
      oid_nil_otensor laws _ (obimod_passWord laws pass hp b U₂).1
    have h2 : otensor laws (oid laws [b]) (oid laws (R.jflat base U₂)) = oid laws ([b] ++ R.jflat base U₂) :=
      otensor_oid_oid laws _ _
    refine HEq.trans ?_ (heq_ocomp rfl (by simp) rfl (heq_of_eq h2.symm)
      ((heq_of_eq h1.symm).trans (heq_ocast _ _ _).symm))
    exact heq_of_eq (ocomp_oid_left laws _ (obimod_passWord laws pass hp b U₂).1).symm
  | a :: U₁, U₂ => by
    have hP := obimod_passWord laws pass hp b
    have hJ : R.jflat base (U₁ ++ U₂) = R.jflat base U₁ ++ R.jflat base U₂ := jflat_append base U₁ U₂
    have hJc : R.jflat base (a :: U₁) = [base a, R.dual (base a)] ++ R.jflat base U₁ := jflat_cons base a U₁
    apply eq_of_heq
    -- the left side
    have hL : HEq (passWord laws pass b ((a :: U₁) ++ U₂))
        (ocomp laws
          (otensor laws (otensor laws (pass a b) (oid laws (R.jflat base U₁))) (oid laws (R.jflat base U₂)))
          (ocast R (v' := ((([base a, R.dual (base a)] ++ [b]) ++ R.jflat base U₁) ++ R.jflat base U₂)) rfl
            (by simp)
            (ocomp laws
              (otensor laws (otensor laws (oid laws [base a, R.dual (base a)]) (passWord laws pass b U₁))
                (oid laws (R.jflat base U₂)))
              (ocast R (v' := ([base a, R.dual (base a)] ++ (R.jflat base U₁ ++ [b])) ++ R.jflat base U₂) rfl
                (by simp)
                (otensor laws (oid laws ([base a, R.dual (base a)] ++ R.jflat base U₁))
                  (passWord laws pass b U₂)))))) := by
      refine (heq_passWord_cons pass b a (U₁ ++ U₂)).trans ?_
      refine heq_ocomp (by simp [hJ]) (by simp [hJ]) (by simp [hJ]) ?_ ?_
      · refine (heq_otensor rfl rfl hJ hJ HEq.rfl
          ((heq_oid hJ).trans (heq_of_eq (otensor_oid_oid laws _ _).symm))).trans ?_
        exact (heq_otensor_assoc _ _ _).symm
      · refine (heq_ocast _ _ _).trans (HEq.trans ?_ (heq_ocast _ _ _).symm)
        rw [passWord_append pass hp b U₁ U₂]
        refine (heq_otensor rfl rfl (by simp [hJ]) (by simp [hJ]) HEq.rfl (heq_ocast _ _ _)).trans ?_
        refine (heq_otensor rfl rfl rfl rfl (heq_of_eq (ocomp_oid_left laws _ (leftLinear_oid laws _)).symm)
          HEq.rfl).trans ?_
        rw [← otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_otensor (hP U₁) (obimod_oid laws _))]
        refine heq_ocomp (by simp) (by simp) rfl (heq_otensor_assoc _ _ _).symm ?_
        refine HEq.trans ?_ (heq_ocast _ _ _).symm
        refine (heq_otensor rfl rfl (by simp) (by simp) HEq.rfl (heq_ocast _ _ _)).trans ?_
        refine (heq_otensor_assoc _ _ _).symm.trans ?_
        exact heq_otensor rfl rfl rfl rfl (heq_of_eq (otensor_oid_oid laws _ _)) HEq.rfl
    refine hL.trans ?_
    -- the right side
    refine HEq.trans ?_ (heq_ocast _ _ _).symm
    have hD : otensor laws (passWord laws pass b (a :: U₁)) (oid laws (R.jflat base U₂)) =
        ocast R (by simp [hJc]) (by simp [hJc])
          (ocomp laws
            (otensor laws (otensor laws (pass a b) (oid laws (R.jflat base U₁))) (oid laws (R.jflat base U₂)))
            (otensor laws (ocast R (v' := ([base a, R.dual (base a)] ++ [b]) ++ R.jflat base U₁) rfl (by simp)
                (otensor laws (oid laws [base a, R.dual (base a)]) (passWord laws pass b U₁)))
              (oid laws (R.jflat base U₂)))) := by
      apply eq_of_heq
      refine HEq.trans ?_ (heq_ocast _ _ _).symm
      rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_ocast _ _ (obimod_otensor (obimod_oid laws _) (hP U₁))) (obimod_oid laws _),
        ocomp_oid_left laws _ (leftLinear_oid laws _)]
      exact heq_otensor (by simp [hJc]) (by simp [hJc]) rfl rfl (heq_passWord_cons pass b a U₁) HEq.rfl
    rw [hD]
    refine HEq.trans ?_ (heq_ocomp_ocast_left _ _ _ _).symm
    rw [← ocomp_assoc]
    refine heq_ocomp rfl (by simp) rfl HEq.rfl ?_
    refine (heq_ocast _ _ _).trans ?_
    refine heq_ocomp (by simp [hJc]) (by simp) rfl ?_ ?_
    · exact heq_otensor rfl rfl rfl rfl (heq_ocast _ _ _).symm HEq.rfl
    · refine (heq_ocast _ _ _).trans (HEq.trans ?_ (heq_ocast _ _ _).symm)
      exact (heq_otensor hJc.symm hJc.symm rfl rfl (heq_oid hJc.symm) HEq.rfl).trans
        (heq_ocast _ _ _).symm

end RecordDatum

namespace VerificationData

open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

/-- The supplied passages are bimodule maps. -/
theorem obimod_pass (a : Fin V.pieces) (b : Fin R.letters) : R.OBimod laws (V.pass a b) :=
  ⟨(V.pass_bimodule a b).1, (V.pass_bimodule a b).2.1, (V.pass_bimodule a b).2.2⟩

/-- Actual maps are bimodule maps. -/
theorem obimod_actual {U W : List (Fin V.pieces)} {f : R.OMap (R.jflat V.base U) (R.jflat V.base W)}
    (hf : f ∈ V.actual U W) : R.OBimod laws f :=
  ⟨(V.actual_bimodule f hf).1, (V.actual_bimodule f hf).2.1, (V.actual_bimodule f hf).2.2⟩

/-- Neutral maps are bimodule maps. -/
theorem obimod_neutral {U W : List (Fin V.pieces)} {f : R.OMap (R.jflat V.base U) (R.jflat V.base W)}
    (hf : f ∈ V.neutral U W) : R.OBimod laws f :=
  ⟨(V.neutral_bimodule f hf).1, (V.neutral_bimodule f hf).2.1, (V.neutral_bimodule f hf).2.2⟩

/-- **The adjoint passages are natural for neutral maps** (Section 15): for a neutral `f : U → W`,
`pass_W^* (1_b ⊗ f) = (f ⊗ 1_b) pass_U^*`. It is the adjoint of the naturality of the passages at
`f^*`. -/
theorem passWord_adj_natural {U W : List (Fin V.pieces)} (f : R.OMap (R.jflat V.base U) (R.jflat V.base W))
    (b : Fin R.letters) (hf : f ∈ V.neutral U W) :
    ocomp laws (oadj laws (passWord laws V.pass b W)) (otensor laws (oid laws [b]) f) =
      ocomp laws (otensor laws f (oid laws [b])) (oadj laws (passWord laws V.pass b U)) := by
  have hfa := V.neutral_adj f hf
  have h := V.pass_natural (oadj laws f) b hfa
  have hb := V.obimod_neutral hf
  have hba := V.obimod_neutral hfa
  have h' := congrArg (oadj laws) h
  rw [oadj_ocomp, oadj_ocomp, oadj_otensor laws _ _ hba.2.2 (leftComm_oid laws _),
    oadj_otensor laws _ _ (olin_oid _) hba.2.1, oadj_oadj laws f hb.1, oadj_oid] at h'
  exact h'.symm

end VerificationData

end SymPlGH.Evaluation.Odd.Record
