module

public import SymPlGH.Evaluation.Odd.Record.PhysicalFaithful

/-!
# The physical action of a tensor product of neutral states

Lemma 15.24 (the endomorphism algebra of a word is the ordered product of the
letter algebras; a tensor product of states acts factorwise), with its chain form (P3′).

* `RecordDatum.capWord_append`: the nested cap of `T₁ T₂` caps `T₁^v T₁` first, then `T₂^v T₂`.
* `VerificationData.nest_append_state`: the crossing of `U U₂` on `1_U ⊗ q` inserts the nested state of `q`
  between `T` and `T^v`: `nest_{U U₂}(1 ⊗ q) = (1_T ⊗ nest_{U₂} q ⊗ 1_{T^v}) nest_U` (induction on `U`, the
  adjoint passages carrying `q` past the dual letters).
* `RecordDatum.bendMap_insert`: bending the nested pair of states gives the tensor product of the bendings
  (the cap of `T₁ T₂` splits by `capWord_append`, and the state `n₂` slides past the cap of `T₁`).
* `VerificationData.act_tensor` (P3): the action of `p ⊗ q` is the opened tensor product of the actions, for
  an actual state `p` and a neutral (uncut) state `q`.
* The bending of a nested pair, the chain form of a tensor product of maps and the factorwise action hold when the
  first factor is only left-linear and right-linear, since each interchange law used needs the right-linearity of
  its lower factor (`bendMap_insert_right`, `atUnit_otensor_chainComp_right`, `act_tensor_core_right`); the
  bimodule forms are their cases.
* `RecordDatum.chainComp`, `RecordDatum.RightLinVec`, `VerificationData.ActChain`, `VerificationData.actChain`
  (P3′): the chain form, since the chain composite is the value at the unit of the opened tensor product of
  the two states (`chainComp_eq_atUnit`).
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

/-- The reversed dual of a concatenation is the reversed dual of the second word followed by that of
the first. -/
theorem revDual_append (T₁ T₂ : List (Fin R.letters)) :
    R.revDual (T₁ ++ T₂) = R.revDual T₂ ++ R.revDual T₁ := by
  simp [revDual]

/-- **The nested cap of a concatenation**: `cap_{T₁T₂} = cap_{T₂} ∘ (1_{T₂^v} ⊗ cap_{T₁} ⊗ 1_{T₂})`. -/
theorem capWord_append : ∀ T₁ T₂ : List (Fin R.letters),
    HEq (capWord laws (T₁ ++ T₂))
      (ocomp laws (capWord laws T₂)
        (otensor laws (oid laws (R.revDual T₂)) (otensor laws (capWord laws T₁) (oid laws T₂))))
  | [], T₂ => by
    have h1 : HEq (otensor laws (capWord laws []) (oid laws T₂)) (oid laws T₂) :=
      heq_of_eq (oid_nil_otensor laws (oid laws T₂) (leftLinear_oid laws _))
    have hX : HEq (otensor laws (oid laws (R.revDual T₂)) (otensor laws (capWord laws []) (oid laws T₂)))
        (oid laws (R.revDual T₂ ++ T₂)) :=
      (heq_otensor rfl rfl rfl rfl HEq.rfl h1).trans (heq_of_eq (otensor_oid_oid laws _ _))
    exact HEq.symm ((heq_ocomp rfl rfl rfl HEq.rfl hX).trans (heq_of_eq (ocomp_oid_right laws (capWord laws T₂))))
  | a :: T, T₂ => by
    have ih := capWord_append T T₂
    have hC := obimod_capWord laws T
    have hC₂ := obimod_capWord laws T₂
    have hcast : R.revDual T ++ ([R.dual a, a] ++ T) = R.revDual (a :: T) ++ (a :: T) := by simp [revDual_cons]
    have hZ : R.OBimod laws (ocast R hcast rfl
        (otensor laws (oid laws (R.revDual T)) (otensor laws (ocap laws a) (oid laws T)))) :=
      obimod_ocast _ _ (obimod_otensor (obimod_oid laws _) (obimod_otensor (obimod_ocap laws a) (obimod_oid laws _)))
    -- the cap step, reassociated
    have s1 : HEq (otensor laws (ocast R hcast rfl
          (otensor laws (oid laws (R.revDual T)) (otensor laws (ocap laws a) (oid laws T)))) (oid laws T₂))
        (otensor laws (oid laws (R.revDual T)) (otensor laws (otensor laws (ocap laws a) (oid laws T)) (oid laws T₂))) :=
      (heq_otensor hcast.symm rfl rfl rfl (heq_ocast _ _ _) HEq.rfl).trans (heq_otensor_assoc _ _ _)
    have s3 : HEq (otensor laws (otensor laws (ocap laws a) (oid laws T)) (oid laws T₂))
        (otensor laws (ocap laws a) (oid laws (T ++ T₂))) :=
      (heq_otensor_assoc _ _ _).trans (heq_otensor rfl rfl rfl rfl HEq.rfl (heq_of_eq (otensor_oid_oid laws T T₂)))
    have s4 : HEq (otensor laws (oid laws (R.revDual T)) (otensor laws (otensor laws (ocap laws a) (oid laws T)) (oid laws T₂)))
        (otensor laws (oid laws (R.revDual T)) (otensor laws (ocap laws a) (oid laws (T ++ T₂)))) :=
      heq_otensor rfl rfl (List.append_assoc _ _ _) (by simp) HEq.rfl s3
    have s5 : HEq (otensor laws (oid laws (R.revDual T₂))
          (otensor laws (oid laws (R.revDual T)) (otensor laws (ocap laws a) (oid laws (T ++ T₂)))))
        (otensor laws (oid laws (R.revDual (T ++ T₂))) (otensor laws (ocap laws a) (oid laws (T ++ T₂)))) :=
      (heq_otensor_assoc _ _ _).symm.trans (heq_otensor (revDual_append T T₂).symm (revDual_append T T₂).symm rfl rfl
        ((heq_of_eq (otensor_oid_oid laws _ _)).trans (heq_oid (revDual_append T T₂).symm)) HEq.rfl)
    have hY : HEq (otensor laws (oid laws (R.revDual (T ++ T₂)))
          (otensor laws (ocap laws a) (oid laws (T ++ T₂))))
        (otensor laws (oid laws (R.revDual T₂))
          (otensor laws (ocast R hcast rfl
            (otensor laws (oid laws (R.revDual T)) (otensor laws (ocap laws a) (oid laws T)))) (oid laws T₂))) := by
      symm
      exact (heq_otensor rfl rfl (by simp [revDual_cons]) (by simp) HEq.rfl (s1.trans s4)).trans s5
    have e1 : ocomp laws (otensor laws (oid laws (R.revDual T₂)) (otensor laws (capWord laws T) (oid laws T₂)))
        (otensor laws (oid laws (R.revDual T₂))
          (otensor laws (ocast R hcast rfl
            (otensor laws (oid laws (R.revDual T)) (otensor laws (ocap laws a) (oid laws T)))) (oid laws T₂))) =
        otensor laws (oid laws (R.revDual T₂)) (otensor laws (capWord laws (a :: T)) (oid laws T₂)) := by
      rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_otensor hC (obimod_oid laws _)),
        ocomp_oid_right, otensor_ocomp_obimod laws _ _ _ _ hZ (obimod_oid laws _), ocomp_oid_right]
      rfl
    have hcast2 : R.revDual (T ++ T₂) ++ ([R.dual a, a] ++ (T ++ T₂)) =
        R.revDual (a :: (T ++ T₂)) ++ (a :: (T ++ T₂)) := by simp [revDual_cons]
    have hL : capWord laws ((a :: T) ++ T₂) = ocomp laws (capWord laws (T ++ T₂)) (ocast R hcast2
        (rfl : R.revDual (T ++ T₂) ++ ([] ++ (T ++ T₂)) = R.revDual (T ++ T₂) ++ (T ++ T₂))
        (otensor laws (oid laws (R.revDual (T ++ T₂))) (otensor laws (ocap laws a) (oid laws (T ++ T₂))))) := rfl
    have hu : R.revDual (T ++ T₂) ++ ([R.dual a, a] ++ (T ++ T₂)) =
        R.revDual T₂ ++ ((R.revDual (a :: T) ++ (a :: T)) ++ T₂) := by simp [revDual_cons, revDual_append]
    have hv : R.revDual (T ++ T₂) ++ (T ++ T₂) = R.revDual T₂ ++ ((R.revDual T ++ T) ++ T₂) := by
      simp [revDual_append]
    rw [hL]
    refine (heq_ocomp (hcast2.symm.trans hu) hv rfl ih ((heq_ocast _ _ _).trans hY)).trans ?_
    exact heq_of_eq ((ocomp_assoc laws _ _ _).symm.trans (congrArg (ocomp laws (capWord laws T₂)) e1))

variable (laws) in
/-- **The bending of a state** `n : [] → T T^v` into a map `T → T` by the nested cap (Section 15). -/
def bendMap (T : List (Fin R.letters)) (n : R.OMap [] (T ++ R.revDual T)) : R.OMap T (T ++ []) :=
  ocomp laws (otensor laws (oid laws T) (capWord laws T))
    (ocast R rfl (List.append_assoc T (R.revDual T) T) (otensor laws n (oid laws T)))

/-- The bend of a bimodule state is a bimodule map. -/
theorem obimod_bendMap (T : List (Fin R.letters)) {n : R.OMap [] (T ++ R.revDual T)} (hn : R.OBimod laws n) :
    R.OBimod laws (bendMap laws T n) :=
  obimod_ocomp (obimod_otensor (obimod_oid laws T) (obimod_capWord laws T))
    (obimod_ocast _ _ (obimod_otensor hn (obimod_oid laws T)))

/-- Bending respects heterogeneous equality along an equality of words. -/
theorem heq_bendMap {T T' : List (Fin R.letters)} (hT : T = T') {n : R.OMap [] (T ++ R.revDual T)}
    {n' : R.OMap [] (T' ++ R.revDual T')} (h : HEq n n') : HEq (bendMap laws T n) (bendMap laws T' n') := by
  subst hT
  cases eq_of_heq h
  rfl

/-- The bend of an opened linear state is opened linear. -/
theorem olin_bendMap (T : List (Fin R.letters)) {n : R.OMap [] (T ++ R.revDual T)} (hn : R.OLin laws n) :
    R.OLin laws (bendMap laws T n) :=
  olin_ocomp (olin_otensor (olin_oid T) (olin_capWord T)) (olin_ocast _ _ (olin_otensor hn (olin_oid T)))

/-- The bend of every state is left linear. -/
theorem leftLinear_bendMap (T : List (Fin R.letters)) (n : R.OMap [] (T ++ R.revDual T)) :
    R.LeftLinear (bendMap laws T n) :=
  R.leftLinear_compNode laws (obimod_otensor (obimod_oid laws T) (obimod_capWord laws T)).1 _

/-- **A state slides past a map**: `(1_A ⊗ X)(n ⊗ 1_B) = (n ⊗ 1_{B'}) X`. -/
theorem slide_state_map {A B B' : List (Fin R.letters)} (n : R.OMap [] A) (X : R.OMap B B')
    (hn : R.OBimod laws n) (hX : R.OBimod laws X) :
    ocomp laws (otensor laws (oid laws A) X) (otensor laws n (oid laws B)) =
      ocomp laws (otensor laws n (oid laws B')) X := by
  rw [otensor_ocomp_obimod laws _ _ _ _ hn hX, ocomp_oid_left laws n hn.1, ocomp_oid_right]
  conv_rhs => rw [← oid_nil_otensor laws X hX.1]
  rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws []) (obimod_oid laws _), ocomp_oid_right,
    ocomp_oid_left laws X hX.1]

/-- Composition of four opened maps is associative. -/
theorem ocomp_assoc4 {u v w x y : List (Fin R.letters)} (h : R.OMap x y) (g : R.OMap w x) (f : R.OMap v w)
    (e : R.OMap u v) : ocomp laws h (ocomp laws g (ocomp laws f e)) = ocomp laws h (ocomp laws (ocomp laws g f) e) := by
  rw [ocomp_assoc laws g f e]

variable (laws) in
/-- The four layers of `B₁ ⊗ B₂`: `n₁`, the cap of `T₁`, `n₂`, the cap of `T₂`. -/
def layered (T₁ T₂ : List (Fin R.letters)) (n₁ : R.OMap [] (T₁ ++ R.revDual T₁))
    (n₂ : R.OMap [] (T₂ ++ R.revDual T₂)) : R.OMap (T₁ ++ T₂) ((T₁ ++ []) ++ (T₂ ++ [])) :=
  ocomp laws (otensor laws (oid laws (T₁ ++ [])) (otensor laws (oid laws T₂) (capWord laws T₂)))
    (ocomp laws (otensor laws (oid laws (T₁ ++ []))
        (ocast R rfl (List.append_assoc T₂ (R.revDual T₂) T₂) (otensor laws n₂ (oid laws T₂))))
      (ocomp laws (otensor laws (otensor laws (oid laws T₁) (capWord laws T₁)) (oid laws T₂))
        (otensor laws (ocast R rfl (List.append_assoc T₁ (R.revDual T₁) T₁) (otensor laws n₁ (oid laws T₁)))
          (oid laws T₂))))

/-- The four layers of the tensor product of two bendings, for a left-linear, right-linear first state. -/
theorem bendMap_tensor_layered_right (T₁ T₂ : List (Fin R.letters)) (n₁ : R.OMap [] (T₁ ++ R.revDual T₁))
    (n₂ : R.OMap [] (T₂ ++ R.revDual T₂)) (h₁ : R.LeftLinear n₁ ∧ R.OLin laws n₁) (h₂ : R.OBimod laws n₂) :
    otensor laws (bendMap laws T₁ n₁) (bendMap laws T₂ n₂) = layered laws T₁ T₂ n₁ n₂ := by
  have hB₂ := obimod_bendMap T₂ h₂
  have hC₂ := obimod_capWord laws T₂
  have hN₁ : R.OLin laws (ocast R rfl (List.append_assoc T₁ (R.revDual T₁) T₁) (otensor laws n₁ (oid laws T₁))) :=
    olin_ocast _ _ (olin_otensor h₁.2 (olin_oid _))
  have e0 : otensor laws (bendMap laws T₁ n₁) (bendMap laws T₂ n₂) =
      ocomp laws (otensor laws (oid laws (T₁ ++ [])) (bendMap laws T₂ n₂))
        (otensor laws (bendMap laws T₁ n₁) (oid laws T₂)) := by
    rw [otensor_ocomp laws _ _ _ _ (olin_bendMap T₁ h₁.2) hB₂.2.1, ocomp_oid_left laws _ (leftLinear_bendMap T₁ n₁),
      ocomp_oid_right]
  have e1 : otensor laws (bendMap laws T₁ n₁) (oid laws T₂) =
      ocomp laws (otensor laws (otensor laws (oid laws T₁) (capWord laws T₁)) (oid laws T₂))
        (otensor laws (ocast R rfl (List.append_assoc T₁ (R.revDual T₁) T₁) (otensor laws n₁ (oid laws T₁)))
          (oid laws T₂)) := by
    rw [otensor_ocomp laws _ _ _ _ hN₁ (obimod_oid laws _).2.1, ocomp_oid_right]
    rfl
  have e2 : otensor laws (oid laws (T₁ ++ [])) (bendMap laws T₂ n₂) =
      ocomp laws (otensor laws (oid laws (T₁ ++ [])) (otensor laws (oid laws T₂) (capWord laws T₂)))
        (otensor laws (oid laws (T₁ ++ [])) (ocast R rfl (List.append_assoc T₂ (R.revDual T₂) T₂)
          (otensor laws n₂ (oid laws T₂)))) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_otensor (obimod_oid laws _) hC₂),
      ocomp_oid_right]
    rfl
  rw [e0, e1, e2, layered]
  simp only [ocomp_assoc]

/-- **Bending a nested pair of states** (Section 15), for a left-linear, right-linear first state: the bending over
`T₁ T₂` of `(1_{T₁} ⊗ n₂ ⊗ 1_{T₁^v}) n₁` is the tensor product of the bendings of `n₁` and `n₂`. -/
theorem bendMap_insert_right (T₁ T₂ : List (Fin R.letters)) (n₁ : R.OMap [] (T₁ ++ R.revDual T₁))
    (n₂ : R.OMap [] (T₂ ++ R.revDual T₂)) (h₁ : R.LeftLinear n₁ ∧ R.OLin laws n₁) (h₂ : R.OBimod laws n₂)
    (hW : T₁ ++ ((T₂ ++ R.revDual T₂) ++ R.revDual T₁) = (T₁ ++ T₂) ++ R.revDual (T₁ ++ T₂)) :
    HEq (bendMap laws (T₁ ++ T₂) (ocast R rfl hW (ocomp laws
        (otensor laws (oid laws T₁) (otensor laws n₂ (oid laws (R.revDual T₁)))) n₁)))
      (otensor laws (bendMap laws T₁ n₁) (bendMap laws T₂ n₂)) := by
  rw [bendMap_tensor_layered_right T₁ T₂ n₁ n₂ h₁ h₂]
  have hC₁ := obimod_capWord laws T₁
  have hC₂ := obimod_capWord laws T₂
  have hm : (T₁ ++ ((T₂ ++ R.revDual T₂) ++ R.revDual T₁)) ++ (T₁ ++ T₂) =
      (T₁ ++ T₂) ++ (R.revDual T₂ ++ ((R.revDual T₁ ++ T₁) ++ T₂)) := by simp
  have eC : HEq (otensor laws (oid laws (T₁ ++ T₂)) (capWord laws (T₁ ++ T₂)))
      (ocomp laws (otensor laws (oid laws (T₁ ++ T₂)) (capWord laws T₂))
        (otensor laws (oid laws (T₁ ++ T₂)) (otensor laws (oid laws (R.revDual T₂))
          (otensor laws (capWord laws T₁) (oid laws T₂))))) := by
    refine (heq_otensor rfl rfl (by simp [revDual_append]) rfl HEq.rfl (capWord_append T₁ T₂)).trans ?_
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) hC₂, ocomp_oid_right]
  have eS : HEq (ocast R rfl (List.append_assoc (T₁ ++ T₂) (R.revDual (T₁ ++ T₂)) (T₁ ++ T₂))
        (otensor laws (ocast R rfl hW (ocomp laws
          (otensor laws (oid laws T₁) (otensor laws n₂ (oid laws (R.revDual T₁)))) n₁)) (oid laws (T₁ ++ T₂))))
      (ocomp laws (ocast R rfl hm (otensor laws (otensor laws (oid laws T₁) (otensor laws n₂ (oid laws (R.revDual T₁))))
          (oid laws (T₁ ++ T₂)))) (otensor laws n₁ (oid laws (T₁ ++ T₂)))) := by
    refine (heq_ocast _ _ _).trans ((heq_otensor rfl hW.symm rfl rfl (heq_ocast _ _ _) HEq.rfl).trans ?_)
    have e : otensor laws (ocomp laws (otensor laws (oid laws T₁) (otensor laws n₂ (oid laws (R.revDual T₁)))) n₁)
        (oid laws (T₁ ++ T₂)) = ocomp laws (otensor laws (otensor laws (oid laws T₁)
          (otensor laws n₂ (oid laws (R.revDual T₁)))) (oid laws (T₁ ++ T₂))) (otensor laws n₁ (oid laws (T₁ ++ T₂))) := by
      rw [otensor_ocomp laws _ _ _ _ h₁.2 (obimod_oid laws _).2.1, ocomp_oid_right]
    exact (heq_of_eq e).trans (heq_ocomp rfl rfl hm (heq_ocast _ _ _).symm HEq.rfl)
  have hZ : R.OBimod laws (otensor laws (capWord laws T₁) (oid laws T₂)) := obimod_otensor hC₁ (obimod_oid laws _)
  have hK₁ : HEq (ocomp laws (otensor laws (oid laws (T₁ ++ T₂))
        (otensor laws (oid laws (R.revDual T₂)) (otensor laws (capWord laws T₁) (oid laws T₂))))
        (ocast R rfl hm (otensor laws (otensor laws (oid laws T₁) (otensor laws n₂ (oid laws (R.revDual T₁))))
          (oid laws (T₁ ++ T₂)))))
      (otensor laws (oid laws T₁) (ocomp laws (otensor laws n₂ (oid laws ([] ++ T₂)))
        (otensor laws (capWord laws T₁) (oid laws T₂)))) := by
    have a1 : HEq (otensor laws (oid laws (T₁ ++ T₂))
          (otensor laws (oid laws (R.revDual T₂)) (otensor laws (capWord laws T₁) (oid laws T₂))))
        (otensor laws (oid laws T₁) (otensor laws (oid laws (T₂ ++ R.revDual T₂))
          (otensor laws (capWord laws T₁) (oid laws T₂)))) :=
      (heq_otensor rfl rfl rfl rfl (heq_of_eq (otensor_oid_oid laws T₁ T₂).symm) HEq.rfl).trans
        ((heq_otensor_assoc _ _ _).trans (heq_otensor rfl rfl (by simp) (by simp) HEq.rfl
          ((heq_otensor_assoc _ _ _).symm.trans (heq_otensor rfl rfl rfl rfl
            (heq_of_eq (otensor_oid_oid laws _ _)) HEq.rfl))))
    have a2 : HEq (ocast R rfl hm (otensor laws (otensor laws (oid laws T₁) (otensor laws n₂ (oid laws (R.revDual T₁))))
          (oid laws (T₁ ++ T₂))))
        (otensor laws (oid laws T₁) (otensor laws n₂ (oid laws ((R.revDual T₁ ++ T₁) ++ T₂)))) :=
      (heq_ocast _ _ _).trans ((heq_otensor_assoc _ _ _).trans (heq_otensor rfl rfl (by simp) (by simp) HEq.rfl
        ((heq_otensor_assoc _ _ _).trans (heq_otensor rfl rfl (by simp) (by simp) HEq.rfl
          ((heq_of_eq (otensor_oid_oid laws _ _)).trans (heq_oid (by simp)))))))
    refine (heq_ocomp (by simp) (by simp) (by simp) a1 a2).trans ?_
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_otensor (obimod_oid laws _) hZ),
      ocomp_oid_right, slide_state_map n₂ _ h₂ hZ]
  have hK₂ : HEq (ocomp laws (otensor laws (oid laws (T₁ ++ []))
        (ocast R rfl (List.append_assoc T₂ (R.revDual T₂) T₂) (otensor laws n₂ (oid laws T₂))))
        (otensor laws (otensor laws (oid laws T₁) (capWord laws T₁)) (oid laws T₂)))
      (otensor laws (oid laws T₁) (ocomp laws (otensor laws n₂ (oid laws ([] ++ T₂)))
        (otensor laws (capWord laws T₁) (oid laws T₂)))) := by
    refine (heq_ocomp (by simp) (by simp) (by simp)
      (heq_otensor (List.append_nil T₁) (List.append_nil T₁) rfl (by simp) (heq_oid (List.append_nil T₁))
        (heq_ocast _ _ _)) (heq_otensor_assoc _ _ _)).trans ?_
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_otensor h₂ (obimod_oid laws T₂)),
      ocomp_oid_right]
    exact HEq.rfl
  have H4 : HEq (otensor laws (oid laws (T₁ ++ T₂)) (capWord laws T₂))
      (otensor laws (oid laws (T₁ ++ [])) (otensor laws (oid laws T₂) (capWord laws T₂))) :=
    (heq_otensor rfl rfl rfl rfl (heq_of_eq (otensor_oid_oid laws T₁ T₂).symm) HEq.rfl).trans
      ((heq_otensor_assoc _ _ _).trans (heq_otensor (List.append_nil T₁).symm (List.append_nil T₁).symm rfl rfl
        (heq_oid (List.append_nil T₁).symm) HEq.rfl))
  have H1 : HEq (otensor laws n₁ (oid laws (T₁ ++ T₂)))
      (otensor laws (ocast R rfl (List.append_assoc T₁ (R.revDual T₁) T₁) (otensor laws n₁ (oid laws T₁)))
        (oid laws T₂)) :=
    (heq_otensor rfl rfl rfl rfl HEq.rfl (heq_of_eq (otensor_oid_oid laws T₁ T₂).symm)).trans
      ((heq_otensor_assoc _ _ _).symm.trans (heq_otensor rfl (List.append_assoc _ _ _) rfl rfl
        (heq_ocast _ _ _).symm HEq.rfl))
  unfold bendMap
  refine (heq_ocomp rfl (by simp [revDual_append]) rfl eC eS).trans ?_
  rw [← ocomp_assoc, ocomp_assoc4]
  unfold layered
  rw [ocomp_assoc4]
  exact heq_ocomp rfl (by simp) (by simp) H4 (heq_ocomp (by simp) (by simp) (by simp) (hK₁.trans hK₂.symm) H1)

/-! ## The chain form -/

variable (R) in
/-- **The chain composite** `(X₁ ⊗ I) ∘ X₂` of two maps `R → F(w₁)`, `R → F(w₂)`: the `R` output of `X₂`
feeds the `R` input of `X₁` (P3′). -/
def chainComp {w₁ w₂ : List (Fin R.letters)}
    (X₁ : Matrix (R.Reg × WordIdx R.letterDim w₁) (R.Reg × Unit) L.K)
    (X₂ : Matrix (R.Reg × WordIdx R.letterDim w₂) (R.Reg × Unit) L.K) :
    Matrix (R.Reg × WordIdx R.letterDim (w₁ ++ w₂)) (R.Reg × Unit) L.K :=
  Matrix.of fun p q => ∑ t, X₁ (p.1, (appendEquiv R.letterDim w₁ w₂ p.2).1) (t, ()) *
    X₂ (t, (appendEquiv R.letterDim w₁ w₂ p.2).2) q

variable (laws) in
/-- **Right-linearity of a map `R → F(w)`** (Lemma 13.19: it commutes with the transported right action). -/
abbrev RightLinVec {w : List (Fin R.letters)} (X : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K) :
    Prop :=
  RightLin (R.regAlgebra laws) (RefPassage.trivial R.Reg L.K) (wordPassage (R.refPassage laws) w) X

/-- The half of a state at `(i, w)` is its unit reading at `(i, w)`. -/
theorem ohalf_state {v : List (Fin R.letters)} (f : R.OMap [] v) (i : R.Reg) (w : WordIdx R.letterDim v)
    (s : R.Reg) : ohalf laws f (i, w) ((), s) = atUnit (R.regAlgebra laws) f (i, w) (s, ()) := by
  simp [ohalf, Matrix.mul_apply, wordPassage, RefPassage.trivial, Fintype.sum_prod_type]

/-- The unit reading of a state at `(i, w)` and `j` is its half at `(i, w)` and `j`. -/
theorem atUnit_state_eq_ohalf {v : List (Fin R.letters)} (f : R.OMap [] v) (i : R.Reg) (w : WordIdx R.letterDim v)
    (j : R.Reg) : atUnit (R.regAlgebra laws) f (i, w) (j, ()) = ohalf laws f (i, w) ((), j) :=
  (ohalf_state f i w j).symm

/-- **The chain composite is the value at the unit of the opened tensor product of the two states.** -/
theorem chainComp_eq_atUnit {w₁ w₂ : List (Fin R.letters)}
    (X₁ : Matrix (R.Reg × WordIdx R.letterDim w₁) (R.Reg × Unit) L.K)
    (X₂ : Matrix (R.Reg × WordIdx R.letterDim w₂) (R.Reg × Unit) L.K) :
    R.chainComp X₁ X₂ = atUnit (R.regAlgebra laws)
      (otensor laws (leftExtend (R.regAlgebra laws) X₁ : R.OMap [] w₁)
        (leftExtend (R.regAlgebra laws) X₂ : R.OMap [] w₂)) := by
  ext ⟨i, w⟩ ⟨j, u⟩
  rw [atUnit_state_eq_ohalf, ohalf_otensor]
  simp only [chainComp, Matrix.of_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [ohalf_state, ohalf_state, atUnit_leftExtend, atUnit_leftExtend]

/-- The unit readings of heterogeneously equal maps agree up to reindexing along the word
equalities. -/
theorem atUnit_heq {u v u' v' : List (Fin R.letters)} (hu : u = u') (hv : v = v') {f : R.OMap u v}
    {f' : R.OMap u' v'} (h : HEq f f') :
    atUnit (R.regAlgebra laws) f = (atUnit (R.regAlgebra laws) f').submatrix
      (Equiv.prodCongr (Equiv.refl _) (Equiv.cast (congrArg (WordIdx R.letterDim) hv)))
      (Equiv.prodCongr (Equiv.refl _) (Equiv.cast (congrArg (WordIdx R.letterDim) hu))) := by
  subst hu hv
  cases eq_of_heq h
  ext p q
  rfl

/-- Composing a left linear map with the left extension of a vector is the left extension of the
product with its unit reading. -/
theorem ocomp_leftExtend_state {u v : List (Fin R.letters)} (P : R.OMap u v) (hP : R.LeftLinear P)
    (X : Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × Unit) L.K) :
    ocomp laws P (leftExtend (R.regAlgebra laws) X : R.OMap [] u) =
      leftExtend (R.regAlgebra laws) (atUnit (R.regAlgebra laws) P * X) := by
  conv_lhs => rw [R.eq_leftExtend_atUnit laws hP]
  rw [ocomp, compNode_leftExtend, atUnit_leftExtend]

/-- The left extension of a right linear vector is an opened linear state. -/
theorem olin_leftExtend_state {w : List (Fin R.letters)}
    {X : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K} (hX : R.RightLinVec laws X) :
    R.OLin laws (leftExtend (R.regAlgebra laws) X : R.OMap [] w) := by
  unfold OLin
  rw [atUnit_leftExtend]
  exact hX

/-- **The chain form of a tensor product of maps** on two right-linear columns, for a left-linear first factor and a
bimodule second factor. -/
theorem atUnit_otensor_chainComp_right {u₁ u₂ : List (Fin R.letters)} (P : R.OMap u₁ u₁) (Q : R.OMap u₂ u₂)
    (hP : R.LeftLinear P) (hQ : R.OBimod laws Q)
    (X₁ : Matrix (R.Reg × WordIdx R.letterDim u₁) (R.Reg × Unit) L.K)
    (X₂ : Matrix (R.Reg × WordIdx R.letterDim u₂) (R.Reg × Unit) L.K) (h₁ : R.RightLinVec laws X₁) :
    atUnit (R.regAlgebra laws) (otensor laws P Q) * R.chainComp X₁ X₂ =
      R.chainComp (atUnit (R.regAlgebra laws) P * X₁) (atUnit (R.regAlgebra laws) Q * X₂) := by
  rw [chainComp_eq_atUnit, chainComp_eq_atUnit, ← atUnit_compNode]
  change atUnit (R.regAlgebra laws) (ocomp laws (otensor laws P Q) (otensor laws _ _)) = _
  rw [otensor_ocomp laws _ _ _ _ (olin_leftExtend_state h₁) hQ.2.1, ocomp_leftExtend_state P hP,
    ocomp_leftExtend_state Q hQ.1]

/-- **The chain form of a tensor product of two bimodule maps** on two right-linear maps `R → F(w)`. -/
theorem atUnit_otensor_chainComp {u₁ u₂ : List (Fin R.letters)} (P : R.OMap u₁ u₁) (Q : R.OMap u₂ u₂)
    (hP : R.OBimod laws P) (hQ : R.OBimod laws Q)
    (X₁ : Matrix (R.Reg × WordIdx R.letterDim u₁) (R.Reg × Unit) L.K)
    (X₂ : Matrix (R.Reg × WordIdx R.letterDim u₂) (R.Reg × Unit) L.K) (h₁ : R.RightLinVec laws X₁) :
    atUnit (R.regAlgebra laws) (otensor laws P Q) * R.chainComp X₁ X₂ =
      R.chainComp (atUnit (R.regAlgebra laws) P * X₁) (atUnit (R.regAlgebra laws) Q * X₂) :=
  atUnit_otensor_chainComp_right P Q hP.1 hQ X₁ X₂ h₁

end RecordDatum

namespace VerificationData

open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

/-- **A state of the second word passes the adjoint passage of a concatenation**:
`pass_{U U₂}^* (1_{c U} ⊗ q) = ((1_U ⊗ q) ⊗ 1_c) pass_U^*` for a neutral state `q` of `U₂`. -/
theorem passWord_adj_append_state (c : Fin R.letters) (U U₂ : List (Fin V.pieces))
    (q : R.OMap [] (R.jflat V.base U₂)) (hq : q ∈ V.neutral [] U₂) :
    ocomp laws (oadj laws (passWord laws V.pass c (U ++ U₂)))
        (ocast R (List.append_nil ([c] ++ R.jflat V.base U)) (by simp [jflat_append])
          (otensor laws (oid laws ([c] ++ R.jflat V.base U)) q)) =
      ocomp laws (otensor laws (ocast R (List.append_nil (R.jflat V.base U)) (jflat_append V.base U U₂).symm
          (otensor laws (oid laws (R.jflat V.base U)) q)) (oid laws [c]))
        (oadj laws (passWord laws V.pass c U)) := by
  have hp := V.obimod_pass
  have hw := obimod_passWord laws V.pass hp c U
  have hw₂ := obimod_passWord laws V.pass hp c U₂
  have hqb : R.OBimod laws q := V.obimod_neutral hq
  have e : (R.jflat V.base U) ++ ([c] ++ (R.jflat V.base U₂)) = ((R.jflat V.base U) ++ [c]) ++ (R.jflat V.base U₂) := by simp
  have hD : HEq (passWord laws V.pass c (U ++ U₂))
      (ocomp laws (otensor laws (passWord laws V.pass c U) (oid laws (R.jflat V.base U₂)))
        (ocast R rfl e (otensor laws (oid laws (R.jflat V.base U)) (passWord laws V.pass c U₂)))) := by
    rw [passWord_append V.pass hp c U U₂]
    exact heq_ocast _ _ _
  have hoD : oadj laws (ocomp laws (otensor laws (passWord laws V.pass c U) (oid laws (R.jflat V.base U₂)))
        (ocast R rfl e (otensor laws (oid laws (R.jflat V.base U)) (passWord laws V.pass c U₂)))) =
      ocomp laws (ocast R e rfl (otensor laws (oid laws (R.jflat V.base U)) (oadj laws (passWord laws V.pass c U₂))))
        (otensor laws (oadj laws (passWord laws V.pass c U)) (oid laws (R.jflat V.base U₂))) := by
    rw [oadj_ocomp, ← ocast_oadj, oadj_otensor laws _ _ (olin_oid _) hw₂.2.1,
      oadj_otensor laws _ _ hw.2.2 (leftComm_oid laws _), oadj_oid, oadj_oid]
  have s2 : ocomp laws (otensor laws (oadj laws (passWord laws V.pass c U)) (oid laws (R.jflat V.base U₂)))
      (otensor laws (oid laws ([c] ++ (R.jflat V.base U))) q) =
      ocomp laws (otensor laws (oid laws ((R.jflat V.base U) ++ [c])) q) (otensor laws (oadj laws (passWord laws V.pass c U)) (oid laws [])) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _), ocomp_oid_right,
      ocomp_oid_left laws q hqb.1, otensor_ocomp_obimod laws _ _ _ _ (obimod_oadj laws hw) hqb,
      ocomp_oid_left laws _ (leftLinear_oadj laws _), ocomp_oid_right]
  have s3 : otensor laws (oid laws ((R.jflat V.base U) ++ [c])) q =
      ocast R (List.append_assoc (R.jflat V.base U) [c] []).symm e (otensor laws (oid laws (R.jflat V.base U)) (otensor laws (oid laws [c]) q)) := by
    rw [← otensor_oid_oid laws (R.jflat V.base U) [c], otensor_assoc]
  have s4 : ocomp laws (ocast R e rfl (otensor laws (oid laws (R.jflat V.base U)) (oadj laws (passWord laws V.pass c U₂))))
      (ocast R (List.append_assoc (R.jflat V.base U) [c] []).symm e (otensor laws (oid laws (R.jflat V.base U)) (otensor laws (oid laws [c]) q))) =
      ocast R (by simp : R.jflat V.base U ++ ([] ++ [c]) = (R.jflat V.base U ++ [c]) ++ []) rfl
        (otensor laws (oid laws (R.jflat V.base U)) (otensor laws q (oid laws [c]))) := by
    rw [← ocast_ocomp, otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oadj laws hw₂),
      ocomp_oid_right, V.passWord_adj_state q hq c]
  apply eq_of_heq
  refine (heq_ocomp (List.append_nil _).symm (by simp [jflat_append]) (by simp [jflat_append])
    (heq_oadj (by simp [jflat_append]) (by simp [jflat_append]) hD) (heq_ocast _ _ _)).trans ?_
  rw [hoD, ← ocomp_assoc, s2, ocomp_assoc, s3, s4]
  refine heq_ocomp (List.append_nil _) (List.append_nil _) (by simp [jflat_append])
    ((heq_ocast _ _ _).trans ((heq_otensor_assoc _ _ _).symm.trans
      (heq_otensor (List.append_nil _) (jflat_append V.base U U₂).symm rfl rfl (heq_ocast _ _ _).symm HEq.rfl)))
    (heq_of_eq (otensor_oid_nil laws _ (leftLinear_oadj laws _)) |>.trans (heq_ocast _ _ _))

/-- The nested word of `U ++ U₂` is the letters of `U`, then the nested word of `U₂`, then the
reversed duals of `U`. -/
theorem nflat_append (U U₂ : List (Fin V.pieces)) :
    R.nflat V.base (U ++ U₂) = U.map V.base ++ (R.nflat V.base U₂ ++ R.revDual (U.map V.base)) := by
  simp [nflat, revDual_append]

/-- The state `q` of the second word placed after the first word. -/
abbrev stateRight (U : List (Fin V.pieces)) {U₂ : List (Fin V.pieces)} (q : R.OMap [] (R.jflat V.base U₂)) :
    R.OMap (R.jflat V.base U) (R.jflat V.base (U ++ U₂)) :=
  ocast R (List.append_nil (R.jflat V.base U)) (jflat_append V.base U U₂).symm
    (otensor laws (oid laws (R.jflat V.base U)) q)

/-- The nested state of the second word inserted between `T` and `T^v`. -/
def nestInsert (U : List (Fin V.pieces)) {U₂ : List (Fin V.pieces)} (q : R.OMap [] (R.jflat V.base U₂)) :
    R.OMap (R.nflat V.base U) (U.map V.base ++ (R.nflat V.base U₂ ++ R.revDual (U.map V.base))) :=
  otensor laws (oid laws (U.map V.base))
    (otensor laws (ocomp laws (nest laws V.pass U₂) q) (oid laws (R.revDual (U.map V.base))))

/-- Inserting a state into the nest of `U` is heterogeneously equal to its nest of `U ++ U₂` form.
-/
theorem nestInsert_heq (U : List (Fin V.pieces)) {U₂ : List (Fin V.pieces)} (q : R.OMap [] (R.jflat V.base U₂)) :
    HEq (V.nestInsert U q) (otensor laws (oid laws (U.map V.base))
      (otensor laws (ocomp laws (nest laws V.pass U₂) q) (oid laws (R.revDual (U.map V.base))))) := HEq.rfl

/-- **The crossing of a concatenation on a state of the second word** (Section 15):
`nest_{U U₂} (1_U ⊗ q) = (1_T ⊗ nest_{U₂} q ⊗ 1_{T^v}) nest_U`. -/
theorem nest_append_state {U₂ : List (Fin V.pieces)} (q : R.OMap [] (R.jflat V.base U₂))
    (hq : q ∈ V.neutral [] U₂) : ∀ U : List (Fin V.pieces),
    HEq (ocomp laws (nest laws V.pass (U ++ U₂)) (V.stateRight U q))
      (ocomp laws (V.nestInsert U q) (nest laws V.pass U)) := by
  intro U
  induction U with
  | nil =>
    have hqb : R.OBimod laws q := V.obimod_neutral hq
    have hnq : R.OBimod laws (ocomp laws (nest laws V.pass U₂) q) :=
      obimod_ocomp (obimod_nest laws V.pass V.obimod_pass U₂) hqb
    have hB : V.stateRight [] q = q := eq_of_heq ((heq_ocast _ _ _).trans (heq_of_eq (oid_nil_otensor laws q hqb.1)))
    have e1 : ocomp laws (nest laws V.pass ([] ++ U₂)) (V.stateRight [] q) = ocomp laws (nest laws V.pass U₂) q :=
      congrArg (ocomp laws (nest laws V.pass U₂)) hB
    have hn0 : nest laws V.pass ([] : List (Fin V.pieces)) = oid laws [] := by rw [nest]
    have e2 : ocomp laws (V.nestInsert [] q) (nest laws V.pass []) = V.nestInsert [] q := by
      rw [hn0]
      exact ocomp_oid_right laws _
    have e3 : HEq (V.nestInsert [] q) (ocomp laws (nest laws V.pass U₂) q) := by
      have k1 : otensor laws (oid laws []) (otensor laws (ocomp laws (nest laws V.pass U₂) q) (oid laws [])) =
          otensor laws (ocomp laws (nest laws V.pass U₂) q) (oid laws []) :=
        oid_nil_otensor laws _ (leftLinear_otensor laws _ _)
      have k2 : otensor laws (ocomp laws (nest laws V.pass U₂) q) (oid laws []) =
          ocast R (List.append_nil []).symm (List.append_nil (R.nflat V.base U₂)).symm
            (ocomp laws (nest laws V.pass U₂) q) := otensor_oid_nil laws _ hnq.1
      exact (V.nestInsert_heq [] q).trans ((heq_of_eq k1).trans ((heq_of_eq k2).trans (heq_ocast _ _ _)))
    exact (heq_of_eq e1).trans (e3.symm.trans (heq_of_eq e2.symm))
  | cons a U ih =>
    have hqb : R.OBimod laws q := V.obimod_neutral hq
    have hp := V.obimod_pass
    have hN := obimod_nest laws V.pass hp U
    have hNU := obimod_nest laws V.pass hp U₂
    have hnq : R.OBimod laws (ocomp laws (nest laws V.pass U₂) q) := obimod_ocomp hNU hqb
    have hB : R.OBimod laws (V.stateRight U q) :=
      obimod_ocast _ _ (obimod_otensor (obimod_oid laws _) hqb)
    have hI : R.OBimod laws (V.nestInsert U q) :=
      obimod_otensor (obimod_oid laws _) (obimod_otensor hnq (obimod_oid laws _))
    have hAq : ([R.dual (V.base a)] ++ R.jflat V.base U) ++ R.jflat V.base U₂ =
        [R.dual (V.base a)] ++ R.jflat V.base (U ++ U₂) := by simp [jflat_append]
    -- the argument
    have hA : HEq (V.stateRight (a :: U) q)
        (otensor laws (oid laws [V.base a]) (ocast R (List.append_nil ([R.dual (V.base a)] ++ R.jflat V.base U)) hAq (otensor laws (oid laws ([R.dual (V.base a)] ++ R.jflat V.base U)) q))) := by
      refine (heq_ocast _ _ _).trans ?_
      refine (heq_otensor (jflat_cons V.base a U) (jflat_cons V.base a U) rfl rfl
        ((heq_oid (jflat_cons V.base a U)).trans
          (heq_of_eq (otensor_oid_oid laws [V.base a] ([R.dual (V.base a)] ++ R.jflat V.base U)).symm)) HEq.rfl).trans ?_
      refine (heq_otensor_assoc _ _ _).trans ?_
      exact heq_otensor rfl rfl (List.append_nil _) hAq HEq.rfl (heq_ocast _ _ _).symm
    -- the tail
    have hT : ocomp laws (V.nestTail a (U ++ U₂))
        (ocast R (List.append_nil ([R.dual (V.base a)] ++ R.jflat V.base U)) hAq
          (otensor laws (oid laws ([R.dual (V.base a)] ++ R.jflat V.base U)) q)) =
        ocomp laws (otensor laws (ocomp laws (nest laws V.pass (U ++ U₂)) (V.stateRight U q)) (oid laws [R.dual (V.base a)]))
          (oadj laws (passWord laws V.pass (R.dual (V.base a)) U)) := by
      rw [nestTail, ← ocomp_assoc, V.passWord_adj_append_state (R.dual (V.base a)) U U₂ q hq, ocomp_assoc,
        otensor_ocomp_obimod laws _ _ _ _ hB (obimod_oid laws _), ocomp_oid_right]
    have hT' : HEq (ocomp laws (otensor laws (ocomp laws (nest laws V.pass (U ++ U₂)) (V.stateRight U q))
          (oid laws [R.dual (V.base a)])) (oadj laws (passWord laws V.pass (R.dual (V.base a)) U)))
        (ocomp laws (otensor laws (V.nestInsert U q) (oid laws [R.dual (V.base a)])) (V.nestTail a U)) := by
      refine (heq_ocomp rfl rfl (by rw [V.nflat_append U U₂])
        (heq_otensor rfl (V.nflat_append U U₂) rfl rfl ih HEq.rfl) HEq.rfl).trans ?_
      rw [nestTail, ocomp_assoc, otensor_ocomp_obimod laws _ _ _ _ hN (obimod_oid laws _), ocomp_oid_right]
    -- the insertion for `a :: U`
    have hI' : HEq (V.nestInsert (a :: U) q)
        (otensor laws (oid laws [V.base a]) (otensor laws (V.nestInsert U q) (oid laws [R.dual (V.base a)]))) := by
      refine (V.nestInsert_heq (a :: U) q).trans ?_
      symm
      refine (heq_otensor rfl rfl (by simp [nflat]) rfl HEq.rfl
        (heq_otensor (by simp [nflat]) rfl rfl rfl (V.nestInsert_heq U q) HEq.rfl)).trans ?_
      refine (heq_otensor rfl rfl (by simp) (by simp) HEq.rfl
        ((heq_otensor_assoc _ _ _).trans (heq_otensor rfl rfl (by simp) (by simp) HEq.rfl
          ((heq_otensor_assoc _ _ _).trans (heq_otensor rfl rfl rfl rfl HEq.rfl
            (heq_of_eq (otensor_oid_oid laws _ _))))))).trans ?_
      refine (heq_otensor_assoc _ _ _).symm.trans ?_
      exact heq_otensor rfl rfl (by simp [revDual_cons]) (by simp [revDual_cons])
        (heq_of_eq (otensor_oid_oid laws _ _)) (heq_otensor rfl rfl (by simp [revDual_cons]) (by simp [revDual_cons])
          HEq.rfl (heq_oid (by simp [revDual_cons])))
    have hS : HEq (nest laws V.pass (a :: (U ++ U₂))) (otensor laws (oid laws [V.base a]) (V.nestTail a (U ++ U₂))) :=
      heq_ocast _ _ _
    have hS' : HEq (nest laws V.pass (a :: U)) (otensor laws (oid laws [V.base a]) (V.nestTail a U)) :=
      heq_ocast _ _ _
    have hTl := V.obimod_nestTail a (U ++ U₂)
    have hIc : R.OBimod laws (otensor laws (V.nestInsert U q) (oid laws [R.dual (V.base a)])) :=
      obimod_otensor hI (obimod_oid laws _)
    refine (heq_ocomp (by simp [jflat_cons]) (by simp [jflat_cons, jflat_append]) (by simp [nflat_cons]) hS hA).trans ?_
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) hTl, ocomp_oid_right, hT]
    refine (heq_otensor rfl rfl (by simp) (by simp [V.nflat_append U U₂]) HEq.rfl hT').trans ?_
    have k : ocomp laws (otensor laws (oid laws [V.base a]) (otensor laws (V.nestInsert U q) (oid laws [R.dual (V.base a)])))
        (otensor laws (oid laws [V.base a]) (V.nestTail a U)) =
        otensor laws (oid laws [V.base a])
          (ocomp laws (otensor laws (V.nestInsert U q) (oid laws [R.dual (V.base a)])) (V.nestTail a U)) := by
      rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) hIc, ocomp_oid_right]
    refine (heq_of_eq k.symm).trans ?_
    exact (heq_ocomp (by simp [jflat_cons]) (by simp [nflat, revDual_cons]) (by simp [nflat, revDual_cons]) hI' hS').symm

/-- The action on a state is heterogeneously equal to its bend. -/
theorem act_heq_bendMap (U : List (Fin V.pieces)) (y : R.OMap [] (R.jflat V.base U)) :
    HEq (RecordDatum.act laws V.pass U y)
      (bendMap laws (U.map V.base) (ocomp laws (nest laws V.pass U) y :
        R.OMap [] (U.map V.base ++ R.revDual (U.map V.base)))) :=
  (act_heq V.pass U y).trans HEq.rfl

/-- The action on an actual state is a bimodule map. -/
theorem obimod_act (U : List (Fin V.pieces)) {y : R.OMap [] (R.jflat V.base U)} (hy : y ∈ V.actual [] U) :
    R.OBimod laws (RecordDatum.act laws V.pass U y) :=
  obimod_ocast _ _ (obimod_ocomp (obimod_otensor (obimod_oid laws _) (obimod_capWord laws _))
    (obimod_ocast _ _ (obimod_otensor (obimod_ocomp (obimod_nest laws V.pass V.obimod_pass U)
      (V.obimod_actual hy)) (obimod_oid laws _))))

/-- The action on a neutral state is a bimodule map. -/
theorem obimod_act_neutral (U : List (Fin V.pieces)) {y : R.OMap [] (R.jflat V.base U)} (hy : y ∈ V.neutral [] U) :
    R.OBimod laws (RecordDatum.act laws V.pass U y) :=
  obimod_ocast _ _ (obimod_ocomp (obimod_otensor (obimod_oid laws _) (obimod_capWord laws _))
    (obimod_ocast _ _ (obimod_otensor (obimod_ocomp (obimod_nest laws V.pass V.obimod_pass U)
      (V.obimod_neutral hy)) (obimod_oid laws _))))

/-- **A tensor product of states acts factorwise** (Section 15), for a left-linear, right-linear first state `y`
and a neutral second state `z`. -/
theorem act_tensor_core_right {U₁ U₂ : List (Fin V.pieces)} (y : R.OMap [] (R.jflat V.base U₁))
    (hy : R.LeftLinear y ∧ R.OLin laws y) (z : R.OMap [] (R.jflat V.base U₂)) (hz : z ∈ V.neutral [] U₂) :
    HEq (RecordDatum.act laws V.pass (U₁ ++ U₂) (ocast R rfl (jflat_append V.base U₁ U₂).symm (otensor laws y z)))
      (otensor laws (RecordDatum.act laws V.pass U₁ y) (RecordDatum.act laws V.pass U₂ z)) := by
  have hzb : R.OBimod laws z := V.obimod_neutral hz
  have hN₁ := obimod_nest laws V.pass V.obimod_pass U₁
  have hN₂ := obimod_nest laws V.pass V.obimod_pass U₂
  -- the state as `(1 ⊗ z) y`
  have e : ocomp laws (otensor laws (oid laws (R.jflat V.base U₁)) z) (otensor laws y (oid laws [])) =
      otensor laws y z := by
    rw [otensor_ocomp laws _ _ _ _ hy.2 hzb.2.1, ocomp_oid_left laws y hy.1, ocomp_oid_right]
  have hY : HEq (ocast R rfl (jflat_append V.base U₁ U₂).symm (otensor laws y z))
      (ocomp laws (V.stateRight U₁ z) y) :=
    (heq_ocast _ _ _).trans ((heq_of_eq e.symm).trans (heq_ocomp rfl (List.append_nil _)
      (jflat_append V.base U₁ U₂).symm (heq_ocast _ _ _).symm
      ((heq_of_eq (otensor_oid_nil laws y hy.1)).trans (heq_ocast _ _ _))))
  -- the nested state
  have hM : HEq (ocomp laws (nest laws V.pass (U₁ ++ U₂))
        (ocast R rfl (jflat_append V.base U₁ U₂).symm (otensor laws y z)))
      (ocomp laws (otensor laws (oid laws (U₁.map V.base)) (otensor laws (ocomp laws (nest laws V.pass U₂) z)
        (oid laws (R.revDual (U₁.map V.base))))) (ocomp laws (nest laws V.pass U₁) y)) := by
    refine (heq_ocomp rfl rfl rfl HEq.rfl hY).trans ?_
    rw [ocomp_assoc]
    refine (heq_ocomp rfl rfl (V.nflat_append U₁ U₂) (V.nest_append_state z hz U₁) HEq.rfl).trans ?_
    rw [← ocomp_assoc]
    exact heq_ocomp rfl (by simp [nflat]) rfl (V.nestInsert_heq U₁ z) HEq.rfl
  have hW : U₁.map V.base ++ ((U₂.map V.base ++ R.revDual (U₂.map V.base)) ++ R.revDual (U₁.map V.base)) =
      (U₁.map V.base ++ U₂.map V.base) ++ R.revDual (U₁.map V.base ++ U₂.map V.base) := by
    simp [revDual_append]
  have key := bendMap_insert_right (U₁.map V.base) (U₂.map V.base) (ocomp laws (nest laws V.pass U₁) y)
    (ocomp laws (nest laws V.pass U₂) z) ⟨R.leftLinear_compNode laws hN₁.1 _, olin_ocomp hN₁.2.2 hy.2⟩
    (obimod_ocomp hN₂ hzb) hW
  refine (V.act_heq_bendMap (U₁ ++ U₂) _).trans ?_
  refine (heq_bendMap (List.map_append ..) (hM.trans (heq_ocast rfl hW (ocomp laws
    (otensor laws (oid laws (U₁.map V.base)) (otensor laws (ocomp laws (nest laws V.pass U₂) z)
      (oid laws (R.revDual (U₁.map V.base))))) (ocomp laws (nest laws V.pass U₁) y))).symm)).trans ?_
  refine key.trans ?_
  exact heq_otensor rfl (List.append_nil _) rfl (List.append_nil _) (V.act_heq_bendMap U₁ y).symm
    (V.act_heq_bendMap U₂ z).symm

/-- **A tensor product of states acts factorwise** (Section 15), for a bimodule first state `y` and a neutral
second state `z`. -/
theorem act_tensor_core {U₁ U₂ : List (Fin V.pieces)} (y : R.OMap [] (R.jflat V.base U₁)) (hyb : R.OBimod laws y)
    (z : R.OMap [] (R.jflat V.base U₂)) (hz : z ∈ V.neutral [] U₂) :
    HEq (RecordDatum.act laws V.pass (U₁ ++ U₂) (ocast R rfl (jflat_append V.base U₁ U₂).symm (otensor laws y z)))
      (otensor laws (RecordDatum.act laws V.pass U₁ y) (RecordDatum.act laws V.pass U₂ z)) :=
  V.act_tensor_core_right y ⟨hyb.1, hyb.2.2⟩ z hz

end VerificationData

namespace VerShared

open RecordDatum
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerShared R laws)

/-- The letters of `U₁ ++ U₂` are the letters of `U₁` followed by those of `U₂`. -/
theorem mapAppend (U₁ U₂ : List (Fin V.pieces)) :
    (U₁ ++ U₂).map V.base = U₁.map V.base ++ U₂.map V.base := by simp

end VerShared

namespace VerificationData

open RecordDatum
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

end VerificationData

end SymPlGH.Evaluation.Odd.Record
