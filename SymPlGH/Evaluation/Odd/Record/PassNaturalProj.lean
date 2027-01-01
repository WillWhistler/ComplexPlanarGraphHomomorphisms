module

public import SymPlGH.Evaluation.Odd.Record.VerificationInstance
public import SymPlGH.Evaluation.Odd.Record.PassageRange

/-!
# The neutral identities pass the physical letters

Lemma 15.17 (the structure maps of the neutral objects pass the physical letters; the
supplied passages are unitary on the neutral ranges), Lemma 15.24.

For passages `pass a b : H_a b → b H_a` with `pass = pass (Q_a ⊗ 1)`, `pass^* pass = Q_a ⊗ 1` and
`pass pass^* = 1 ⊗ Q_a`, the passage lands in the neutral range: `(1 ⊗ Q_a) pass = pass pass^* pass =
pass (Q_a ⊗ 1) = pass` (`pass_out_proj`). By cabling (`passStep_in`, `passStep_out`) the passage of a word is
fixed by `⊗Q_U` on both sides (`passWord_projWord_in`, `passWord_projWord_out`), so the neutral identity
`⊗Q_U` passes every physical letter (`passNatural_projWord`); for the verification input this is
`VerificationInput.natural_id`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **A passage that is unitary from the range of `Q ⊗ 1` onto the range of `1 ⊗ Q` lands in the range of
`1 ⊗ Q`**: `(1 ⊗ Q) q = q q^* q = q (Q ⊗ 1) = q`. -/
theorem pass_out_proj {H : List (Fin R.letters)} {b : Fin R.letters} (q : R.OMap (H ++ [b]) ([b] ++ H))
    (Q : R.OMap H H) (hproj : q = ocomp laws q (otensor laws Q (oid laws [b])))
    (hul : ocomp laws (oadj laws q) q = otensor laws Q (oid laws [b]))
    (hur : ocomp laws q (oadj laws q) = otensor laws (oid laws [b]) Q) :
    ocomp laws (otensor laws (oid laws [b]) Q) q = q := by
  rw [← hur, ← ocomp_assoc, hul, ← hproj]

variable {laws}

/-- **The cabling step on the input**: if `p (Q ⊗ 1_b) = p` and `q (P ⊗ 1_b) = q`, then the cabling
`(p ⊗ 1_J)(1_H ⊗ q)` is fixed by `Q ⊗ P ⊗ 1_b` on its input. -/
theorem passStep_in {H J : List (Fin R.letters)} {b : Fin R.letters} (p : R.OMap (H ++ [b]) ([b] ++ H))
    (q : R.OMap (J ++ [b]) ([b] ++ J)) (Q : R.OMap H H) (P : R.OMap J J)
    (hq : R.OBimod laws q) (hQ : R.OBimod laws Q)
    (hpQ : ocomp laws p (otensor laws Q (oid laws [b])) = p)
    (hqP : ocomp laws q (otensor laws P (oid laws [b])) = q) :
    ocomp laws (passStep laws p q) (otensor laws Q (otensor laws P (oid laws [b]))) = passStep laws p q := by
  have hQb : R.OBimod laws (otensor laws Q (oid laws [b])) := obimod_otensor hQ (obimod_oid laws _)
  -- both `(1_H ⊗ q)(Q ⊗ P ⊗ 1_b)` and `((Q ⊗ 1_b) ⊗ 1_J)(1_H ⊗ q)` are `Q ⊗ q`
  have eL : ocomp laws (ocast R rfl (List.append_assoc H [b] J).symm (otensor laws (oid laws H) q))
      (otensor laws Q (otensor laws P (oid laws [b]))) =
      ocast R rfl (List.append_assoc H [b] J).symm (otensor laws Q q) := by
    rw [← ocast_rfl (otensor laws Q (otensor laws P (oid laws [b]))), ← ocast_ocomp laws rfl rfl _,
      otensor_ocomp_obimod laws _ _ _ _ hQ hq, ocomp_oid_left laws Q hQ.1, hqP]
  have eR : ocomp laws (otensor laws (otensor laws Q (oid laws [b])) (oid laws J))
      (ocast R rfl (List.append_assoc H [b] J).symm (otensor laws (oid laws H) q)) =
      ocast R rfl (List.append_assoc H [b] J).symm (otensor laws Q q) := by
    rw [otensor_assoc, otensor_oid_oid, ← ocast_ocomp laws rfl _ _,
      otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws H) (obimod_oid laws _), ocomp_oid_right,
      ocomp_oid_left laws q hq.1]
  unfold passStep
  rw [← ocomp_assoc, eL, ← eR, ocomp_assoc,
    otensor_ocomp_obimod laws _ _ _ _ hQb (obimod_oid laws J), hpQ, ocomp_oid_right]

/-- **The cabling step on the output**: if `(1_b ⊗ Q) p = p` and `(1_b ⊗ P) q = q`, then the cabling
`(p ⊗ 1_J)(1_H ⊗ q)` is fixed by `1_b ⊗ Q ⊗ P` on its output. -/
theorem passStep_out {H J : List (Fin R.letters)} {b : Fin R.letters} (p : R.OMap (H ++ [b]) ([b] ++ H))
    (q : R.OMap (J ++ [b]) ([b] ++ J)) (Q : R.OMap H H) (P : R.OMap J J)
    (hp : R.OBimod laws p) (hP : R.OBimod laws P)
    (hpQ : ocomp laws (otensor laws (oid laws [b]) Q) p = p)
    (hqP : ocomp laws (otensor laws (oid laws [b]) P) q = q) :
    ocomp laws (otensor laws (otensor laws (oid laws [b]) Q) P) (passStep laws p q) = passStep laws p q := by
  have h1P : R.OBimod laws (otensor laws (oid laws [b]) P) := obimod_otensor (obimod_oid laws _) hP
  have s3 : ocomp laws (otensor laws (oid laws (H ++ [b])) P)
      (ocast R rfl (List.append_assoc H [b] J).symm (otensor laws (oid laws H) q)) =
      ocast R rfl (List.append_assoc H [b] J).symm (otensor laws (oid laws H) q) := by
    rw [oid_append_otensor, ← ocast_ocomp laws rfl _ _,
      otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws H) h1P, ocomp_oid_right, hqP]
  have eM : ocomp laws (otensor laws p (oid laws J)) (otensor laws (oid laws (H ++ [b])) P) =
      otensor laws p P := by
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws J), ocomp_oid_right,
      ocomp_oid_left laws P hP.1]
  unfold passStep
  rw [ocomp_assoc, otensor_ocomp_obimod laws _ _ _ _ hp hP, hpQ, ocomp_oid_right, ← eM, ← ocomp_assoc, s3]

variable {p : ℕ} {base : Fin p → Fin R.letters}

/-- **The passage of a word is fixed by the neutral identity on its input**: `pass_U (⊗Q_U ⊗ 1_b) = pass_U`. -/
theorem passWord_projWord_in (pass : R.Passages base) (Q : R.LetterProjections base)
    (hpb : ∀ a b, R.OBimod laws (pass a b)) (hQb : ∀ a, R.OBimod laws (Q a))
    (hproj : ∀ a b, pass a b = ocomp laws (pass a b) (otensor laws (Q a) (oid laws [b]))) (b : Fin R.letters) :
    ∀ U : List (Fin p), ocomp laws (passWord laws pass b U) (otensor laws (projWord laws Q U) (oid laws [b])) =
      passWord laws pass b U
  | [] => by
    change ocomp laws (oid laws [b]) (otensor laws (oid laws []) (oid laws [b])) = oid laws [b]
    rw [otensor_oid_oid]
    exact ocomp_oid_right laws _
  | a :: U => by
    have hq := obimod_passWord laws pass hpb b U
    have hPU := obimod_projWord laws Q hQb U
    have key := passStep_in (pass a b) (passWord laws pass b U) (Q a) (projWord laws Q U) hq
      (hQb a) (hproj a b).symm (passWord_projWord_in pass Q hpb hQb hproj b U)
    have hS : HEq (passWord laws pass b (a :: U)) (passStep laws (pass a b) (passWord laws pass b U)) :=
      heq_passWord_cons pass b a U
    have hX : HEq (otensor laws (projWord laws Q (a :: U)) (oid laws [b]))
        (otensor laws (Q a) (otensor laws (projWord laws Q U) (oid laws [b]))) := by
      refine (heq_otensor (by simp [jflat_cons]) (by simp [jflat_cons]) rfl rfl (heq_ocast _ _ _)
        HEq.rfl).trans ?_
      rw [otensor_assoc]
      exact heq_ocast _ _ _
    apply eq_of_heq
    refine HEq.trans ?_ ((heq_of_eq key).trans hS.symm)
    exact heq_ocomp (by simp [jflat_cons]) (by simp [jflat_cons]) (by simp [jflat_cons]) hS hX

/-- **The passage of a word lands in the neutral range**: `(1_b ⊗ ⊗Q_U) pass_U = pass_U`. -/
theorem passWord_projWord_out (pass : R.Passages base) (Q : R.LetterProjections base)
    (hpb : ∀ a b, R.OBimod laws (pass a b)) (hQb : ∀ a, R.OBimod laws (Q a))
    (hout : ∀ a b, ocomp laws (otensor laws (oid laws [b]) (Q a)) (pass a b) = pass a b) (b : Fin R.letters) :
    ∀ U : List (Fin p), ocomp laws (otensor laws (oid laws [b]) (projWord laws Q U)) (passWord laws pass b U) =
      passWord laws pass b U
  | [] => by
    change ocomp laws (otensor laws (oid laws [b]) (oid laws [])) (oid laws [b]) = oid laws [b]
    rw [otensor_oid_oid]
    exact ocomp_oid_right laws _
  | a :: U => by
    have hq := obimod_passWord laws pass hpb b U
    have hPU := obimod_projWord laws Q hQb U
    have key := passStep_out (pass a b) (passWord laws pass b U) (Q a) (projWord laws Q U) (hpb a b)
      hPU (hout a b) (passWord_projWord_out pass Q hpb hQb hout b U)
    have hS : HEq (passWord laws pass b (a :: U)) (passStep laws (pass a b) (passWord laws pass b U)) :=
      heq_passWord_cons pass b a U
    have hX : HEq (otensor laws (oid laws [b]) (projWord laws Q (a :: U)))
        (otensor laws (otensor laws (oid laws [b]) (Q a)) (projWord laws Q U)) := by
      refine (heq_otensor rfl rfl (by simp [jflat_cons]) (by simp [jflat_cons]) HEq.rfl
        (heq_ocast _ _ _)).trans ?_
      rw [otensor_assoc]
      exact (heq_ocast _ _ _).symm
    apply eq_of_heq
    refine HEq.trans ?_ ((heq_of_eq key).trans hS.symm)
    exact heq_ocomp (by simp [jflat_cons]) (by simp [jflat_cons]) (by simp [jflat_cons]) hX hS

/-- **The neutral identity of a word passes the physical letters** (Section 15): from the passages being
unitary from the range of `Q_a ⊗ 1` onto the range of `1 ⊗ Q_a`, both sides of the naturality square are
the passage of the word. -/
theorem passNatural_projWord (pass : R.Passages base) (Q : R.LetterProjections base)
    (hpb : ∀ a b, R.OBimod laws (pass a b)) (hQb : ∀ a, R.OBimod laws (Q a))
    (hproj : ∀ a b, pass a b = ocomp laws (pass a b) (otensor laws (Q a) (oid laws [b])))
    (hul : ∀ a b, ocomp laws (oadj laws (pass a b)) (pass a b) = otensor laws (Q a) (oid laws [b]))
    (hur : ∀ a b, ocomp laws (pass a b) (oadj laws (pass a b)) = otensor laws (oid laws [b]) (Q a))
    (U : List (Fin p)) : R.PassNatural laws pass (projWord laws Q U) := by
  intro b
  rw [passWord_projWord_in pass Q hpb hQb hproj b U,
    passWord_projWord_out pass Q hpb hQb
      (fun a b => pass_out_proj laws (pass a b) (Q a) (hproj a b) (hul a b) (hur a b)) b U]

end RecordDatum

namespace VerificationInput

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- **The neutral identities of the verification input pass the physical letters** (Section 15). -/
theorem natural_id (I : VerificationInput R laws) (U : List (Fin I.pieces)) :
    R.PassNatural laws I.pass (RecordDatum.projWord laws I.proj U) :=
  RecordDatum.passNatural_projWord I.pass I.proj I.pass_bimod I.proj_bimod I.pass_proj I.pass_unitary_left
    I.pass_unitary_right U

end VerificationInput

end SymPlGH.Evaluation.Odd.Record
