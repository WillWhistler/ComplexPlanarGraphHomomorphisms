module

public import SymPlGH.Evaluation.Odd.Record.PassNaturalTensor

/-!
# The passage of a word of letter algebras past a letter algebra

Lemma 15.24 (the crossings of the letter algebras are the cabled supplied
passages), Lemma 15.17 (the symmetry by cabling).

* `RecordDatum.passTwo pass Y U : U Y Y^v → Y Y^v U`: the word `U` passes the letter `Y` and then its dual
  (the cabled symmetry of Lemma 15.17, for a word).
* `RecordDatum.passTwo_cons`: `passTwo (c U) = (passTwo c ⊗ 1_U) ∘ (1_c ⊗ passTwo U)`, the passages of
  disjoint strands commuting by the interchange law.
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

variable (laws) in
/-- **The passage of a word past a letter and its dual**: `U Y Y^v → Y Y^v U`. -/
def passTwo {p : ℕ} {base : Fin p → Fin R.letters} (pass : R.Passages base) (Y : Fin R.letters)
    (U : List (Fin p)) :
    R.OMap ((R.jflat base U ++ [Y]) ++ [R.dual Y]) ([Y] ++ ([R.dual Y] ++ R.jflat base U)) :=
  ocomp laws (otensor laws (oid laws [Y]) (passWord laws pass (R.dual Y) U))
    (ocast R rfl (List.append_assoc [Y] (R.jflat base U) [R.dual Y])
      (otensor laws (passWord laws pass Y U) (oid laws [R.dual Y])))

variable {p : ℕ} {base : Fin p → Fin R.letters}

/-- The passage of a word of pieces past two letters is a bimodule map when the letter passages are.
-/
theorem obimod_passTwo (pass : R.Passages base) (hp : ∀ a b, R.OBimod laws (pass a b)) (Y : Fin R.letters)
    (U : List (Fin p)) : R.OBimod laws (passTwo laws pass Y U) :=
  obimod_ocomp (obimod_otensor (obimod_oid laws _) (obimod_passWord laws pass hp _ U))
    (obimod_ocast _ _ (obimod_otensor (obimod_passWord laws pass hp _ U) (obimod_oid laws _)))

/-- `(g ∘ f) ⊗ 1 = (g ⊗ 1) ∘ (f ⊗ 1)` for a right-linear map `f`. -/
theorem tensor_post {u v w : List (Fin R.letters)} (g : R.OMap v w) (f : R.OMap u v)
    (hf : R.OLin laws f) (x : List (Fin R.letters)) :
    otensor laws (ocomp laws g f) (oid laws x) =
      ocomp laws (otensor laws g (oid laws x)) (otensor laws f (oid laws x)) := by
  rw [otensor_ocomp laws _ _ _ _ hf (obimod_oid laws x).2.1, ocomp_oid_left laws _ (leftLinear_oid laws x)]

/-- `(g ∘ f) ⊗ 1 = (g ⊗ 1) ∘ (f ⊗ 1)` for a bimodule map `f`. -/
theorem otensor_ocomp_oid {u v w : List (Fin R.letters)} (g : R.OMap v w) (f : R.OMap u v)
    (hf : R.OBimod laws f) (x : List (Fin R.letters)) :
    otensor laws (ocomp laws g f) (oid laws x) =
      ocomp laws (otensor laws g (oid laws x)) (otensor laws f (oid laws x)) :=
  tensor_post g f hf.2.2 x

/-- `1 ⊗ (g ∘ f) = (1 ⊗ g) ∘ (1 ⊗ f)` for a bimodule map `g`. -/
theorem oid_otensor_ocomp {u v w : List (Fin R.letters)} (g : R.OMap v w) (f : R.OMap u v)
    (hg : R.OBimod laws g) (x : List (Fin R.letters)) :
    otensor laws (oid laws x) (ocomp laws g f) =
      ocomp laws (otensor laws (oid laws x) g) (otensor laws (oid laws x) f) := by
  rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws x) hg, ocomp_oid_left laws _ (leftLinear_oid laws x)]

/-- The passage of a one-piece word past a letter is the passage of the piece. -/
theorem heq_passWord_single (pass : R.Passages base) (hp : ∀ a b, R.OBimod laws (pass a b))
    (b : Fin R.letters) (c : Fin p) : HEq (passWord laws pass b [c]) (pass c b) := by
  refine (heq_passWord_cons pass b c []).trans ?_
  have k1 : HEq (otensor laws (pass c b) (oid laws (R.jflat base []))) (pass c b) :=
    (heq_of_eq (otensor_oid_nil laws _ (hp c b).1)).trans (heq_ocast _ _ _)
  have k0 : HEq (passWord laws pass b ([] : List (Fin p))) (oid laws [b]) := HEq.rfl
  have k2 : HEq (otensor laws (oid laws [base c, R.dual (base c)]) (passWord laws pass b ([] : List (Fin p))))
      (oid laws ([base c, R.dual (base c)] ++ [b])) :=
    (heq_otensor rfl rfl (by simp [jflat]) (by simp [jflat]) HEq.rfl k0).trans
      (heq_of_eq (otensor_oid_oid laws _ _))
  exact (heq_ocomp rfl (by simp [jflat]) (by simp [jflat]) k1 ((heq_ocast _ _ _).trans k2)).trans
    (heq_of_eq (ocomp_oid_right laws _))

/-- The two passages of disjoint strands commute: `(1 ⊗ B)(P ⊗ 1) = P ⊗ B`. -/
theorem ocomp_oid_otensor_otensor_oid {u v u' v' : List (Fin R.letters)} (P : R.OMap u v) (B : R.OMap u' v')
    (hP : R.OBimod laws P) (hB : R.OBimod laws B) :
    ocomp laws (otensor laws (oid laws v) B) (otensor laws P (oid laws u')) = otensor laws P B := by
  rw [otensor_ocomp_obimod laws _ _ _ _ hP hB, ocomp_oid_left laws _ hP.1, ocomp_oid_right]

/-- `(P ⊗ 1)(1 ⊗ B) = P ⊗ B`. -/
theorem ocomp_otensor_oid_oid_otensor {u v u' v' : List (Fin R.letters)} (P : R.OMap u v)
    (B : R.OMap u' v') (hB : R.OBimod laws B) :
    ocomp laws (otensor laws P (oid laws v')) (otensor laws (oid laws u) B) = otensor laws P B := by
  rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws u) (obimod_oid laws v'), ocomp_oid_right,
    ocomp_oid_left laws _ hB.1]

/-- **The cabling of `passTwo`**: `passTwo (c U) = (passTwo c ⊗ 1_U) ∘ (1_c ⊗ passTwo U)`. -/
theorem passTwo_cons (pass : R.Passages base) (hp : ∀ a b, R.OBimod laws (pass a b)) (Y : Fin R.letters)
    (c : Fin p) (U : List (Fin p)) :
    HEq (passTwo laws pass Y (c :: U))
      (ocomp laws (otensor laws (passTwo laws pass Y [c]) (oid laws (R.jflat base U)))
        (ocast R rfl (by simp) (otensor laws (oid laws (R.jflat base [c])) (passTwo laws pass Y U)))) := by
  have hA := obimod_passWord laws pass hp Y U
  have hB := obimod_passWord laws pass hp (R.dual Y) U
  have hP := hp c Y
  have hP' := hp c (R.dual Y)
  -- the middle step: the passage of `c` past `Y` and the passage of `U` past `Y^v` commute
  have hM1 : HEq
      (ocomp laws (otensor laws (oid laws [Y]) (otensor laws (oid laws [base c, R.dual (base c)])
          (passWord laws pass (R.dual Y) U)))
        (ocast R rfl (by simp)
          (otensor laws (otensor laws (pass c Y) (oid laws (R.jflat base U))) (oid laws [R.dual Y]))))
      (otensor laws (pass c Y) (passWord laws pass (R.dual Y) U)) := by
    refine HEq.trans ?_ (heq_of_eq (ocomp_oid_otensor_otensor_oid _ _ hP hB))
    refine heq_ocomp (by simp) (by simp) (by simp) ?_ ?_
    · refine (heq_otensor_assoc _ _ _).symm.trans ?_
      exact heq_otensor rfl rfl rfl rfl (heq_of_eq (otensor_oid_oid laws _ _)) HEq.rfl
    · refine (heq_ocast _ _ _).trans ((heq_otensor_assoc _ _ _).trans ?_)
      exact heq_otensor rfl rfl rfl rfl HEq.rfl (heq_of_eq (otensor_oid_oid laws _ _))
  have hM2 : HEq
      (ocomp laws (otensor laws (otensor laws (pass c Y) (oid laws [R.dual Y])) (oid laws (R.jflat base U)))
        (ocast R rfl (by simp) (otensor laws (oid laws [base c, R.dual (base c)])
          (otensor laws (oid laws [Y]) (passWord laws pass (R.dual Y) U)))))
      (otensor laws (pass c Y) (passWord laws pass (R.dual Y) U)) := by
    refine HEq.trans ?_ (heq_of_eq (ocomp_otensor_oid_oid_otensor _ _ hB))
    refine heq_ocomp (by simp) (by simp) (by simp) ?_ ?_
    · refine (heq_otensor_assoc _ _ _).trans ?_
      exact heq_otensor rfl rfl rfl rfl HEq.rfl (heq_of_eq (otensor_oid_oid laws _ _))
    · refine (heq_ocast _ _ _).trans ((heq_otensor_assoc _ _ _).symm.trans ?_)
      exact heq_otensor rfl rfl rfl rfl (heq_of_eq (otensor_oid_oid laws _ _)) HEq.rfl
  -- the common form `X₄ ∘ M ∘ X₁`
  have hX1 : R.OBimod laws (ocast R rfl (List.append_assoc _ _ _).symm
      (otensor laws (oid laws [base c, R.dual (base c)]) (passWord laws pass Y U))) :=
    obimod_ocast _ _ (obimod_otensor (obimod_oid laws _) hA)
  -- the left side
  have hL : HEq (passTwo laws pass Y (c :: U))
      (ocomp laws (otensor laws (oid laws [Y]) (otensor laws (pass c (R.dual Y)) (oid laws (R.jflat base U))))
        (ocomp laws (ocast R (by simp) (by simp) (otensor laws (pass c Y) (passWord laws pass (R.dual Y) U)))
          (otensor laws (oid laws [base c, R.dual (base c)])
            (otensor laws (passWord laws pass Y U) (oid laws [R.dual Y]))))) := by
    unfold passTwo
    refine (heq_ocomp rfl rfl rfl
      ((heq_otensor rfl rfl (by simp [jflat_cons]) (by simp [jflat_cons]) HEq.rfl
        (heq_passWord_cons pass (R.dual Y) c U)).trans
        (heq_of_eq (oid_otensor_ocomp _ _ (obimod_otensor hP' (obimod_oid laws _)) _)))
      (HEq.rfl)).trans ?_
    refine (heq_of_eq (ocomp_assoc laws _ _ _).symm).trans ?_
    refine heq_ocomp rfl rfl rfl HEq.rfl ?_
    have hF : HEq (ocast R rfl (List.append_assoc [Y] (R.jflat base (c :: U)) [R.dual Y])
          (otensor laws (passWord laws pass Y (c :: U)) (oid laws [R.dual Y])))
        (ocast R (v' := [Y] ++ ([base c, R.dual (base c)] ++ (R.jflat base U ++ [R.dual Y]))) rfl (by simp)
          (ocomp laws (otensor laws (otensor laws (pass c Y) (oid laws (R.jflat base U))) (oid laws [R.dual Y]))
            (otensor laws (ocast R rfl (by simp) (otensor laws (oid laws [base c, R.dual (base c)])
              (passWord laws pass Y U))) (oid laws [R.dual Y])))) := by
      refine (heq_ocast _ _ _).trans (HEq.trans ?_ (heq_ocast _ _ _).symm)
      refine (heq_otensor (by simp [jflat_cons]) (by simp [jflat_cons]) rfl rfl
        (heq_passWord_cons pass Y c U) HEq.rfl).trans ?_
      exact heq_of_eq (otensor_ocomp_oid _ _ hX1 _)
    refine (heq_ocomp rfl (by simp [jflat_cons]) rfl HEq.rfl hF).trans ?_
    refine (heq_ocomp_ocast_assoc _ _ _ _).trans ?_
    refine heq_ocomp (by simp [jflat_cons]) (by simp) rfl ?_ ?_
    · refine HEq.trans ?_ ((hM1.trans (heq_ocast (by simp) (by simp) _).symm))
      exact heq_ocomp rfl rfl rfl (heq_otensor rfl rfl rfl rfl HEq.rfl (heq_ocast _ _ _)) HEq.rfl
    · refine (heq_otensor rfl rfl rfl rfl (heq_ocast _ _ _) HEq.rfl).trans ?_
      exact heq_otensor_assoc _ _ _
  refine hL.trans (HEq.symm ?_)
  -- the right side
  have hpc := heq_passWord_single pass hp Y c
  have hpc' := heq_passWord_single pass hp (R.dual Y) c
  have hT1 : R.OBimod laws (ocast R rfl (List.append_assoc [Y] (R.jflat base [c]) [R.dual Y])
      (otensor laws (passWord laws pass Y [c]) (oid laws [R.dual Y]))) :=
    obimod_ocast _ _ (obimod_otensor (obimod_passWord laws pass hp _ _) (obimod_oid laws _))
  have hT2 : R.OBimod laws (otensor laws (oid laws [Y]) (passWord laws pass (R.dual Y) U)) :=
    obimod_otensor (obimod_oid laws _) hB
  unfold passTwo
  rw [otensor_ocomp_oid _ _ hT1, oid_otensor_ocomp _ _ hT2]
  refine (heq_of_eq (ocomp_assoc laws _ _ _).symm).trans ?_
  refine heq_ocomp rfl rfl rfl ?_ ?_
  · refine (heq_otensor_assoc _ _ _).trans ?_
    exact heq_otensor rfl rfl (by simp [jflat]) (by simp [jflat]) HEq.rfl (heq_otensor (by simp [jflat]) (by simp [jflat]) rfl rfl hpc' HEq.rfl)
  refine (heq_ocomp_ocast_assoc _ _ _ _).trans ?_
  refine heq_ocomp (by simp [jflat]) (by simp [jflat]) rfl ?_ ?_
  · refine HEq.trans ?_ (hM2.trans (heq_ocast (by simp [jflat]) (by simp [jflat]) _).symm)
    refine heq_ocomp rfl rfl rfl ?_ ?_
    · exact heq_otensor (by simp [jflat]) (by simp [jflat]) rfl rfl ((heq_ocast _ _ _).trans
        (heq_otensor (by simp [jflat]) (by simp [jflat]) rfl rfl hpc HEq.rfl)) HEq.rfl
    · exact (heq_ocast _ _ _).trans (heq_ocast _ _ _).symm
  · exact heq_otensor rfl rfl rfl rfl HEq.rfl (heq_ocast _ _ _)

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
