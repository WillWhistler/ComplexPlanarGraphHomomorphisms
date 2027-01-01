module

public import SymPlGH.Evaluation.Odd.Record.PhysicalActionUnit
public import SymPlGH.Evaluation.Odd.Record.ProjWord
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedCutsOn

/-!
# The passage of a word is unitary on the neutral range

Lemma 15.24 (a neutral tensor passes a physical letter by the supplied
passage), Lemma 15.17 (the passages are unitary on the range of the grade-zero
projections).

For a word `U` of pieces with uncut neutral identity `⊗Q_U` and neutral identity `P_U = e · ⊗Q_U` (the cut
grade-zero projection), the cabled passage `pass_U : U b → b U` of a physical letter `b` (shared and uncut) is
an isometry on the range of `⊗Q_U ⊗ 1_b` and a coisometry onto the range of `1_b ⊗ ⊗Q_U`; the cut by `e`
stands at the left end and does not pass `b`:

* `VerificationData.passWord_isom`: `pass_U^* pass_U (P_U ⊗ 1_b) = P_U ⊗ 1_b`;
* `VerificationData.passWord_coisom`: `pass_U pass_U^* (1_b ⊗ P_U) = 1_b ⊗ P_U`.

Both follow from the uncut forms (`passWord_isom_uncut`, `passWord_coisom_uncut`), proved by induction on `U`
from the letter case (`pass_unitary_left`, `pass_unitary_right`, `pass_proj`), the naturality of the passages
at the neutral map `⊗Q_U`, and the cabling
`pass_{aU} = (pass_a ⊗ 1)(1 ⊗ pass_U)` (`isom_step`, `coisom_step`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- The cabling of a passage `p : H b → b H` of a first word with a passage `q : J b → b J` of a second
word: `(p ⊗ 1_J) ∘ (1_H ⊗ q) : H J b → b H J`. -/
def passStep {H J : List (Fin R.letters)} {b : Fin R.letters} (p : R.OMap (H ++ [b]) ([b] ++ H))
    (q : R.OMap (J ++ [b]) ([b] ++ J)) : R.OMap (H ++ (J ++ [b])) (([b] ++ H) ++ J) :=
  ocomp laws (otensor laws p (oid laws J))
    (ocast R rfl (List.append_assoc H [b] J).symm (otensor laws (oid laws H) q))

variable {laws}

/-- The adjoint of a passage step is the composite of the adjoint factors in the reverse order. -/
theorem oadj_passStep {H J : List (Fin R.letters)} {b : Fin R.letters} (p : R.OMap (H ++ [b]) ([b] ++ H))
    (q : R.OMap (J ++ [b]) ([b] ++ J)) (hp : R.OBimod laws p) (hq : R.OBimod laws q) :
    oadj laws (passStep laws p q) =
      ocomp laws (ocast R (List.append_assoc H [b] J).symm rfl (otensor laws (oid laws H) (oadj laws q)))
        (otensor laws (oadj laws p) (oid laws J)) := by
  rw [passStep, oadj_ocomp, ← ocast_oadj, oadj_otensor laws _ _ (olin_oid H) hq.2.1,
    oadj_otensor laws _ _ hp.2.2 (leftComm_oid laws J), oadj_oid, oadj_oid]

/-- The identity of `H ++ [b]` tensored with `P` is the identity of `H` tensored with that of `[b]`
and `P`, transported. -/
theorem oid_append_otensor (H : List (Fin R.letters)) (b : Fin R.letters) {J : List (Fin R.letters)}
    (P : R.OMap J J) :
    otensor laws (oid laws (H ++ [b])) P =
      ocast R (List.append_assoc H [b] J).symm (List.append_assoc H [b] J).symm
        (otensor laws (oid laws H) (otensor laws (oid laws [b]) P)) := by
  rw [← otensor_oid_oid laws H [b], otensor_assoc]

/-- **The coisometry step**: if `p` is a coisometry onto `p p^*` (with `p^* p p^* = e p^*`) and `q` a
coisometry onto `1_b ⊗ P`, the cabling is a coisometry onto `p p^* ⊗ P`. -/
theorem coisom_step {H J : List (Fin R.letters)} {b : Fin R.letters} {e : R.Reg → L.K} (he : R.IsCentral e)
    (p : R.OMap (H ++ [b]) ([b] ++ H)) (q : R.OMap (J ++ [b]) ([b] ++ J)) (P : R.OMap J J)
    (hp : R.OBimod laws p) (hq : R.OBimod laws q) (hP : R.OBimod laws P)
    (hF : ocomp laws (oadj laws p) (ocomp laws p (oadj laws p)) = ocut R e (oadj laws p))
    (hE : ocut R e (ocomp laws p (oadj laws p)) = ocomp laws p (oadj laws p))
    (hIH : ocomp laws q (ocomp laws (oadj laws q) (otensor laws (oid laws [b]) P)) =
      otensor laws (oid laws [b]) P) :
    ocomp laws (passStep laws p q)
        (ocomp laws (oadj laws (passStep laws p q)) (otensor laws (ocomp laws p (oadj laws p)) P)) =
      otensor laws (ocomp laws p (oadj laws p)) P := by
  have hpa := obimod_oadj laws hp
  have hqa := obimod_oadj laws hq
  have hT : R.OBimod laws (ocast R rfl (List.append_assoc H [b] J).symm (otensor laws (oid laws H) q)) :=
    obimod_ocast _ _ (obimod_otensor (obimod_oid laws H) hq)
  have hT' : R.OBimod laws (ocast R (List.append_assoc H [b] J).symm rfl
      (otensor laws (oid laws H) (oadj laws q))) :=
    obimod_ocast _ _ (obimod_otensor (obimod_oid laws H) hqa)
  have hPP : R.OBimod laws (otensor laws p (oid laws J)) := obimod_otensor hp (obimod_oid laws J)
  have s1 : ocomp laws (otensor laws (oadj laws p) (oid laws J)) (otensor laws (ocomp laws p (oadj laws p)) P) =
      ocut R e (ocomp laws (otensor laws (oid laws (H ++ [b])) P) (otensor laws (oadj laws p) (oid laws J))) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_ocomp hp hpa) (obimod_oid laws J), hF,
      ocomp_oid_left laws P hP.1, otensor_ocut_left laws he,
      otensor_ocomp_obimod laws _ _ _ _ hpa hP, ocomp_oid_left laws _ hpa.1, ocomp_oid_right]
  have s3 : ocomp laws (ocast R rfl (List.append_assoc H [b] J).symm (otensor laws (oid laws H) q))
      (ocomp laws (ocast R (List.append_assoc H [b] J).symm rfl (otensor laws (oid laws H) (oadj laws q)))
        (otensor laws (oid laws (H ++ [b])) P)) = otensor laws (oid laws (H ++ [b])) P := by
    rw [oid_append_otensor, ← ocast_ocomp laws _ _ rfl, ← ocast_ocomp laws _ rfl _]
    congr 1
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws H) hqa, ocomp_oid_right,
      otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws H) hq, ocomp_oid_right, hIH]
  rw [oadj_passStep p q hp hq]
  unfold passStep
  calc _ = ocomp laws (otensor laws p (oid laws J))
        (ocomp laws (ocast R rfl (List.append_assoc H [b] J).symm (otensor laws (oid laws H) q))
          (ocomp laws (ocast R (List.append_assoc H [b] J).symm rfl (otensor laws (oid laws H) (oadj laws q)))
            (ocomp laws (otensor laws (oadj laws p) (oid laws J))
              (otensor laws (ocomp laws p (oadj laws p)) P)))) := by
        simp only [← ocomp_assoc]
    _ = ocut R e (ocomp laws (otensor laws p (oid laws J))
        (ocomp laws (ocomp laws (ocast R rfl (List.append_assoc H [b] J).symm (otensor laws (oid laws H) q))
          (ocomp laws (ocast R (List.append_assoc H [b] J).symm rfl (otensor laws (oid laws H) (oadj laws q)))
            (otensor laws (oid laws (H ++ [b])) P))) (otensor laws (oadj laws p) (oid laws J)))) := by
        rw [s1, ocomp_ocut_right laws he _ _ hT'.1 hT'.2.1, ocomp_ocut_right laws he _ _ hT.1 hT.2.1,
          ocomp_ocut_right laws he _ _ hPP.1 hPP.2.1]
        simp only [← ocomp_assoc]
    _ = ocut R e (ocomp laws (otensor laws p (oid laws J))
        (ocomp laws (otensor laws (oid laws (H ++ [b])) P) (otensor laws (oadj laws p) (oid laws J)))) := by
        rw [s3]
    _ = _ := by
        rw [ocomp_assoc, otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws J),
          ocomp_oid_right, ocomp_oid_left laws P hP.1,
          otensor_ocomp_obimod laws _ _ _ _ hpa hP, ocomp_oid_right, ← otensor_ocut_left laws he, hE]

/-- **The isometry step**: if `p^* p = Q ⊗ 1_b` is idempotent and `q` is an isometry on `P ⊗ 1_b`
natural for `P`, the cabling is an isometry on `Q ⊗ (P ⊗ 1_b)`. -/
theorem isom_step {H J : List (Fin R.letters)} {b : Fin R.letters}
    (p : R.OMap (H ++ [b]) ([b] ++ H)) (q : R.OMap (J ++ [b]) ([b] ++ J)) (P : R.OMap J J)
    (Q : R.OMap H H) (hp : R.OBimod laws p) (hq : R.OBimod laws q) (hP : R.OBimod laws P)
    (hQ : R.OBimod laws Q)
    (hpp : ocomp laws (oadj laws p) p = otensor laws Q (oid laws [b]))
    (hidem : ocomp laws (ocomp laws (oadj laws p) p) (ocomp laws (oadj laws p) p) = ocomp laws (oadj laws p) p)
    (hnat : ocomp laws q (otensor laws P (oid laws [b])) = ocomp laws (otensor laws (oid laws [b]) P) q)
    (hIH : ocomp laws (oadj laws q) (ocomp laws q (otensor laws P (oid laws [b]))) =
      otensor laws P (oid laws [b])) :
    ocomp laws (oadj laws (passStep laws p q))
        (ocomp laws (passStep laws p q) (otensor laws Q (otensor laws P (oid laws [b])))) =
      otensor laws Q (otensor laws P (oid laws [b])) := by
  have hpa := obimod_oadj laws hp
  have hqa := obimod_oadj laws hq
  have h1P : R.OBimod laws (otensor laws (oid laws [b]) P) := obimod_otensor (obimod_oid laws _) hP
  -- the passage of `1_H ⊗ q` past `Q ⊗ (P ⊗ 1_b)`
  have sT : ocomp laws (ocast R rfl (List.append_assoc H [b] J).symm (otensor laws (oid laws H) q))
      (otensor laws Q (otensor laws P (oid laws [b]))) =
      ocomp laws (otensor laws (otensor laws Q (oid laws [b])) P)
        (ocast R rfl (List.append_assoc H [b] J).symm (otensor laws (oid laws H) q)) := by
    rw [← ocast_rfl (otensor laws Q (otensor laws P (oid laws [b]))), ← ocast_ocomp laws rfl rfl _,
      otensor_ocomp_obimod laws _ _ _ _ hQ hq, ocomp_oid_left laws Q hQ.1, hnat,
      ← ocomp_oid_right laws Q, ← otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws H) h1P,
      ocomp_oid_right, otensor_assoc, ← ocast_ocomp laws rfl _ _]
  have sT' : ocomp laws (ocast R (List.append_assoc H [b] J).symm rfl (otensor laws (oid laws H) (oadj laws q)))
      (ocomp laws (otensor laws (otensor laws Q (oid laws [b])) P)
        (ocast R rfl (List.append_assoc H [b] J).symm (otensor laws (oid laws H) q))) =
      otensor laws Q (otensor laws P (oid laws [b])) := by
    rw [otensor_assoc, ← ocast_ocomp laws rfl _ _, ← ocast_ocomp laws _ _ rfl, ocast_rfl,
      otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws H) h1P, ocomp_oid_right,
      otensor_ocomp_obimod laws _ _ _ _ hQ hqa, ocomp_oid_left laws Q hQ.1, ← hnat, hIH]
  rw [oadj_passStep p q hp hq]
  unfold passStep
  calc _ = ocomp laws (ocast R (List.append_assoc H [b] J).symm rfl (otensor laws (oid laws H) (oadj laws q)))
        (ocomp laws (otensor laws (oadj laws p) (oid laws J)) (ocomp laws (otensor laws p (oid laws J))
          (ocomp laws (ocast R rfl (List.append_assoc H [b] J).symm (otensor laws (oid laws H) q))
            (otensor laws Q (otensor laws P (oid laws [b])))))) := by
        simp only [← ocomp_assoc]
    _ = ocomp laws (ocast R (List.append_assoc H [b] J).symm rfl (otensor laws (oid laws H) (oadj laws q)))
        (ocomp laws (otensor laws (otensor laws Q (oid laws [b])) P)
          (ocast R rfl (List.append_assoc H [b] J).symm (otensor laws (oid laws H) q))) := by
        rw [sT, ocomp_assoc laws (otensor laws (oadj laws p) (oid laws J)),
          otensor_ocomp_obimod laws _ _ _ _ hp (obimod_oid laws J), ocomp_oid_right,
          ocomp_assoc laws (otensor laws (ocomp laws (oadj laws p) p) (oid laws J)),
          otensor_ocomp_obimod laws _ _ _ _ (obimod_otensor hQ (obimod_oid laws _)) (obimod_oid laws J),
          ocomp_oid_left laws P hP.1, ← hpp, hidem]
    _ = _ := sT'

/-- The adjoint respects heterogeneous equality along equalities of words. -/
theorem heq_oadj {u v u' v' : List (Fin R.letters)} (hu : u = u') (hv : v = v') {f : R.OMap u v}
    {f' : R.OMap u' v'} (h : HEq f f') : HEq (oadj laws f) (oadj laws f') := by
  subst hu hv
  cases eq_of_heq h
  rfl

end RecordDatum

namespace VerificationData

open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

/-- The neutral identity `P_U = e · ⊗Q` of a word of pieces. -/
abbrev idCut (U : List (Fin V.pieces)) : R.OMap (R.jflat V.base U) (R.jflat V.base U) :=
  ocut R V.comp (projWord laws V.proj U)

/-- The cut grade-zero projection of a letter algebra. -/
abbrev projCut (a : Fin V.pieces) : R.OMap [V.base a, R.dual (V.base a)] [V.base a, R.dual (V.base a)] :=
  ocut R V.comp (V.proj a)

/-- The identity cut of a word is a bimodule map. -/
theorem obimod_idCut (U : List (Fin V.pieces)) : R.OBimod laws (V.idCut U) := V.obimod_actual (V.id_mem U)

/-- **The component `e` is self-adjoint**: `e^* = e` (it is an available support, Lemma 15.17). -/
theorem star_comp : R.star V.comp = V.comp := (V.avail_central _ V.comp_avail).2.2

/-- The projection of a piece is left linear. -/
theorem leftLinear_proj (a : Fin V.pieces) : R.LeftLinear (V.proj a) := by
  rw [← V.proj_adj a]
  exact leftLinear_oadj laws _

/-- The word projection of a one-piece word is the projection of the piece. -/
theorem projWord_single (a : Fin V.pieces) : projWord laws V.proj [a] = V.proj a := by
  apply eq_of_heq
  refine (heq_ocast _ _ _).trans ?_
  exact (heq_of_eq (otensor_oid_nil laws (V.proj a) (V.leftLinear_proj a))).trans (heq_ocast _ _ _)

/-- The projection cut of a piece is a bimodule map. -/
theorem obimod_projCut (a : Fin V.pieces) : R.OBimod laws (V.projCut a) := by
  have h := V.obimod_idCut [a]
  rw [idCut, projWord_single] at h
  exact h

/-- The projection cut of a piece is idempotent. -/
theorem projCut_idem (a : Fin V.pieces) : ocomp laws (V.projCut a) (V.projCut a) = V.projCut a := by
  have h := V.obimod_projCut a
  rw [projCut, ocomp_ocut_right laws V.comp_central _ _ h.1 h.2.1, ← ocut_ocomp, V.proj_idem,
    ocut_ocut laws, V.comp_idem]

/-- The grade-zero projections are bimodule maps (they are neutral maps). -/
theorem obimod_proj (a : Fin V.pieces) : R.OBimod laws (V.proj a) := by
  have h := V.obimod_neutral (V.neutral_id [a])
  rwa [V.projWord_single] at h

/-- The word projection is idempotent. -/
theorem projWord_idem' (U : List (Fin V.pieces)) :
    ocomp laws (projWord laws V.proj U) (projWord laws V.proj U) = projWord laws V.proj U :=
  projWord_idem laws V.proj V.obimod_proj V.proj_idem U

/-- **The neutral identity is self-adjoint**: the component and the projections of the pieces are. -/
theorem oadj_idCut (U : List (Fin V.pieces)) : oadj laws (V.idCut U) = V.idCut U := by
  rw [idCut, oadj_ocut laws V.comp_central _ (obimod_projWord laws V.proj V.obimod_proj U).2.1, V.star_comp,
    projWord_adj laws V.proj V.obimod_proj V.proj_adj U]

/-- **The cut passes the second factor of a tensor product whose first factor is compressed**
(Lemma 15.17: `e` passes the ranges of the letter algebras). -/
theorem otensor_ocut_compressed {U W : List (Fin V.pieces)} {u' v' : List (Fin R.letters)}
    (f : R.OMap (R.jflat V.base U) (R.jflat V.base W)) (g : R.OMap u' v')
    (hf : compress laws V.proj f = f) (hfb : R.OBimod laws f) :
    otensor laws f (ocut R V.comp g) = ocut R V.comp (otensor laws f g) := by
  have e1 : ocomp laws f (projWord laws V.proj U) = f := by
    conv_lhs => rw [← hf]
    unfold compress
    rw [← ocomp_assoc, ← ocomp_assoc, V.projWord_idem']
    exact hf
  refine otensor_ocut_right_on laws V.comp_central _ (V.comp_passes_words U) f g ?_ hfb.2.1
  conv_lhs => rw [← e1]
  exact atUnit_compNode _ _ _

/-- `e (Q_a ⊗ ⊗Q_U) = (e Q_a) ⊗ P_U`. -/
theorem projCut_otensor (a : Fin V.pieces) (U : List (Fin V.pieces)) :
    otensor laws (V.projCut a) (V.idCut U) = ocut R V.comp (otensor laws (V.proj a) (projWord laws V.proj U)) := by
  have hc : compress laws V.proj (U := [a]) (V := [a]) (V.projCut a) = V.projCut a := by
    have h := V.actual_proj [a] [a] _ (V.id_mem [a])
    rwa [V.projWord_single] at h
  refine (V.otensor_ocut_compressed (U := [a]) (W := [a]) (V.projCut a) (projWord laws V.proj U) hc
    (V.obimod_projCut a)).trans ?_
  exact (congrArg (ocut R V.comp) (otensor_ocut_left laws V.comp_central (V.proj a) (projWord laws V.proj U))).trans
    (by rw [ocut_ocut laws, V.comp_idem])

/-- The identity cut of `a :: U` is the projection cut of `a` tensored with the identity cut of `U`.
-/
theorem heq_idCut_cons (a : Fin V.pieces) (U : List (Fin V.pieces)) :
    HEq (V.idCut (a :: U)) (otensor laws (V.projCut a) (V.idCut U)) := by
  rw [projCut_otensor]
  exact heq_ocut _ (jflat_cons V.base a U) (jflat_cons V.base a U) (heq_ocast _ _ _)

omit V in
/-- A left linear map is fixed by the sandwich with the identity and its adjoint. -/
theorem oid_sandwich {w v : List (Fin R.letters)} (X : R.OMap w v) (hX : R.LeftLinear X) :
    ocomp laws (oadj laws (oid laws v)) (ocomp laws (oid laws v) X) = X := by
  rw [oadj_oid, ocomp_oid_left laws _ hX, ocomp_oid_left laws _ hX]

omit V in
/-- A left linear map is fixed by the sandwich with the adjoint of the identity and the identity. -/
theorem oid_sandwich' {w v : List (Fin R.letters)} (X : R.OMap w v) (hX : R.LeftLinear X) :
    ocomp laws (oid laws v) (ocomp laws (oadj laws (oid laws v)) X) = X := by
  rw [oadj_oid, ocomp_oid_left laws _ hX, ocomp_oid_left laws _ hX]

/-- The word projection of `a :: U` is the projection of `a` tensored with the word projection of
`U`. -/
theorem heq_projWord_cons (a : Fin V.pieces) (U : List (Fin V.pieces)) :
    HEq (projWord laws V.proj (a :: U)) (otensor laws (V.proj a) (projWord laws V.proj U)) :=
  heq_ocast _ _ _

/-- **The passage of a word is an isometry on the uncut neutral range**:
`pass_U^* pass_U (⊗Q_U ⊗ 1_b) = ⊗Q_U ⊗ 1_b` (Section 15). -/
theorem passWord_isom_uncut (b : Fin R.letters) : ∀ U : List (Fin V.pieces),
    ocomp laws (oadj laws (passWord laws V.pass b U))
        (ocomp laws (passWord laws V.pass b U) (otensor laws (projWord laws V.proj U) (oid laws [b]))) =
      otensor laws (projWord laws V.proj U) (oid laws [b])
  | [] => oid_sandwich _ (leftLinear_otensor laws _ _)
  | a :: U => by
    have hp := V.obimod_pass a b
    have hq := obimod_passWord laws V.pass V.obimod_pass b U
    have hpp : ocomp laws (oadj laws (V.pass a b)) (V.pass a b) = otensor laws (V.proj a) (oid laws [b]) :=
      V.pass_unitary_left a b
    have hidem : ocomp laws (ocomp laws (oadj laws (V.pass a b)) (V.pass a b))
        (ocomp laws (oadj laws (V.pass a b)) (V.pass a b)) = ocomp laws (oadj laws (V.pass a b)) (V.pass a b) := by
      rw [hpp, otensor_ocomp_obimod laws _ _ _ _ (V.obimod_proj a) (obimod_oid laws _), V.proj_idem,
        ocomp_oid_right]
    have key := isom_step (V.pass a b) (passWord laws V.pass b U) (projWord laws V.proj U) (V.proj a) hp hq
      (obimod_projWord laws V.proj V.obimod_proj U) (V.obimod_proj a) hpp hidem
      (V.pass_natural _ b (V.neutral_id U)) (passWord_isom_uncut b U)
    have hS : HEq (passWord laws V.pass b (a :: U)) (passStep laws (V.pass a b) (passWord laws V.pass b U)) :=
      heq_passWord_cons V.pass b a U
    have hX : HEq (otensor laws (projWord laws V.proj (a :: U)) (oid laws [b]))
        (otensor laws (V.proj a) (otensor laws (projWord laws V.proj U) (oid laws [b]))) := by
      refine (heq_otensor (by simp [jflat_cons]) (by simp [jflat_cons]) rfl rfl (V.heq_projWord_cons a U)
        HEq.rfl).trans ?_
      rw [otensor_assoc]
      exact heq_ocast _ _ _
    apply eq_of_heq
    refine HEq.trans ?_ ((heq_of_eq key).trans hX.symm)
    exact heq_ocomp (by simp [jflat_cons]) (by simp [jflat_cons]) (by simp [jflat_cons])
      (heq_oadj (by simp [jflat_cons]) (by simp [jflat_cons]) hS)
      (heq_ocomp (by simp [jflat_cons]) (by simp [jflat_cons]) (by simp [jflat_cons]) hS hX)

/-- **The passage of a word is an isometry on the neutral range**:
`pass_U^* pass_U (P_U ⊗ 1_b) = P_U ⊗ 1_b` (Section 15): the uncut isometry, cut by `e` at the
left end. -/
theorem passWord_isom (b : Fin R.letters) (U : List (Fin V.pieces)) :
    ocomp laws (oadj laws (passWord laws V.pass b U))
        (ocomp laws (passWord laws V.pass b U) (otensor laws (V.idCut U) (oid laws [b]))) =
      otensor laws (V.idCut U) (oid laws [b]) := by
  have hq := obimod_passWord laws V.pass V.obimod_pass b U
  have hqa := obimod_oadj laws hq
  rw [otensor_ocut_left laws V.comp_central, ocomp_ocut_right laws V.comp_central _ _ hq.1 hq.2.1,
    ocomp_ocut_right laws V.comp_central _ _ hqa.1 hqa.2.1, V.passWord_isom_uncut]

/-- **The passage of a word is a coisometry onto the uncut neutral range**:
`pass_U pass_U^* (1_b ⊗ ⊗Q_U) = 1_b ⊗ ⊗Q_U` (Section 15). -/
theorem passWord_coisom_uncut (b : Fin R.letters) : ∀ U : List (Fin V.pieces),
    ocomp laws (passWord laws V.pass b U)
        (ocomp laws (oadj laws (passWord laws V.pass b U)) (otensor laws (oid laws [b]) (projWord laws V.proj U))) =
      otensor laws (oid laws [b]) (projWord laws V.proj U)
  | [] => oid_sandwich' _ (leftLinear_otensor laws _ _)
  | a :: U => by
    have hp := V.obimod_pass a b
    have hq := obimod_passWord laws V.pass V.obimod_pass b U
    have hppp : ocomp laws (V.pass a b) (ocomp laws (oadj laws (V.pass a b)) (V.pass a b)) = V.pass a b := by
      rw [V.pass_unitary_left, ← V.pass_proj]
    have hF : ocomp laws (oadj laws (V.pass a b)) (ocomp laws (V.pass a b) (oadj laws (V.pass a b))) =
        ocut R R.unit (oadj laws (V.pass a b)) := by
      have h := congrArg (oadj laws) hppp
      rw [oadj_ocomp, oadj_ocomp, oadj_oadj laws _ hp.1, ← ocomp_assoc] at h
      rw [ocut_unit laws]
      exact h
    have hE : ocut R R.unit (ocomp laws (V.pass a b) (oadj laws (V.pass a b))) =
        ocomp laws (V.pass a b) (oadj laws (V.pass a b)) := ocut_unit laws _
    have key := coisom_step (isCentral_unit laws) (V.pass a b) (passWord laws V.pass b U)
      (projWord laws V.proj U) hp hq (obimod_projWord laws V.proj V.obimod_proj U) hF hE
      (passWord_coisom_uncut b U)
    have hS : HEq (passWord laws V.pass b (a :: U)) (passStep laws (V.pass a b) (passWord laws V.pass b U)) :=
      heq_passWord_cons V.pass b a U
    have hX : HEq (otensor laws (oid laws [b]) (projWord laws V.proj (a :: U)))
        (otensor laws (ocomp laws (V.pass a b) (oadj laws (V.pass a b))) (projWord laws V.proj U)) := by
      refine (heq_otensor rfl rfl (by simp [jflat_cons]) (by simp [jflat_cons]) HEq.rfl
        (V.heq_projWord_cons a U)).trans ?_
      rw [V.pass_unitary_right, otensor_assoc]
      exact (heq_ocast _ _ _).symm
    apply eq_of_heq
    refine HEq.trans ?_ ((heq_of_eq key).trans hX.symm)
    exact heq_ocomp (by simp [jflat_cons]) (by simp [jflat_cons]) (by simp [jflat_cons]) hS
      (heq_ocomp (by simp [jflat_cons]) (by simp [jflat_cons]) (by simp [jflat_cons])
        (heq_oadj (by simp [jflat_cons]) (by simp [jflat_cons]) hS) hX)

/-- **The passage of a word is a coisometry onto the neutral range**:
`pass_U pass_U^* (1_b ⊗ P_U) = 1_b ⊗ P_U` (Section 15): the uncut range projection
`1_b ⊗ ⊗Q_U` absorbs `1_b ⊗ P_U`. -/
theorem passWord_coisom (b : Fin R.letters) (U : List (Fin V.pieces)) :
    ocomp laws (passWord laws V.pass b U)
        (ocomp laws (oadj laws (passWord laws V.pass b U)) (otensor laws (oid laws [b]) (V.idCut U))) =
      otensor laws (oid laws [b]) (V.idCut U) := by
  have hP := obimod_projWord laws V.proj V.obimod_proj U
  have hX : otensor laws (oid laws [b]) (V.idCut U) =
      ocomp laws (otensor laws (oid laws [b]) (projWord laws V.proj U)) (otensor laws (oid laws [b]) (V.idCut U)) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) hP, ocomp_oid_right,
      ocomp_ocut_right laws V.comp_central _ _ hP.1 hP.2.1, V.projWord_idem']
  rw [hX, ocomp_assoc, ocomp_assoc, ← ocomp_assoc laws (passWord laws V.pass b U), V.passWord_coisom_uncut]

end VerificationData

end SymPlGH.Evaluation.Odd.Record
