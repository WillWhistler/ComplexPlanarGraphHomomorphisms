module

public import SymPlGH.Paper.Section15CutsTwoLetterTests
public import SymPlGH.Evaluation.Odd.Record.OpenEndPass
public import SymPlGH.Evaluation.Odd.Record.QueryPerimeter
public import SymPlGH.Evaluation.Odd.Record.PathGap
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeDiagNeutral
public import SymPlGH.Evaluation.Odd.Record.PhaseActionWhole
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeLiftDensity
public import SymPlGH.Evaluation.Odd.Record.Wire.WireCellRule
public import SymPlGH.Evaluation.Odd.Record.Wire.WireCellOrbitLaws

/-!
# Section 15.12, step 15.p.9.cuts: the passages of the tests of the cuts through the whole words

A test of the cuts (the lift of the part of grade zero of a two-letter string at a place) is a bimodule projection
`P` on an opened word `w`. When every whole type passes it (the projection rule), the test passes every word `U` of
whole types: its crossing with `U` is the adjoint of the passage of `U` through `w`, on the range of `P ⊗ π_U`,

`c_{P,U} = r_{U,w}^† (P ⊗ π_U) : w ⊗ U → U ⊗ w`.

* `testCross`, `obimod_testCross`, `testCross_nil`: the crossing, a bimodule map, the projection `P` itself at the
  empty word;
* `testCross_unitary_left`, `testCross_unitary_right`: **the crossing is unitary on the ranges**,
  `c^† c = P ⊗ π_U` and `c c^† = π_U ⊗ P` (`passPhysWord_coisom`: the passage of a whole word through a physical word
  is coisometric onto the range of the word);
* `testCross_passes`: **the crossing is natural for every bimodule map of whole words passed by every letter and
  compressed by the range projections**, `c_{P,V} (P ⊗ g) = (g ⊗ P) c_{P,U}`; in particular for the products, the
  units and the crossings of the whole types (`testCross_passes_mul`, `testCross_passes_unit`,
  `testCross_passes_cross`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.RecordDatum.WholeLifts

open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws} (hW : W.Laws)
include hW

omit hW in
theorem ocast_ocomp_oadj_ocast {u v u' v' : List (Fin R.letters)} (hu : u = u') (hv : v = v') (f : R.OMap u v) :
    ocomp laws (ocast R hu hv f) (oadj laws (ocast R hu hv f)) = ocast R hv hv (ocomp laws f (oadj laws f)) := by
  subst hu hv
  rfl

/-- **The passage of a whole word through a physical word is coisometric onto the range of the word**:
`r r^† (1 ⊗ π_U) = 1 ⊗ π_U`. -/
theorem passPhysWord_coisom (U : List W.T) : ∀ w : List (Fin R.letters),
    ocomp laws (W.passPhysWord U w) (ocomp laws (oadj laws (W.passPhysWord U w))
      (otensor laws (oid laws w) (W.projWord U))) = otensor laws (oid laws w) (W.projWord U)
  | [] => by
    have hπ := obimod_projWord hW U
    apply eq_of_heq
    have hpp : HEq (W.passPhysWord U []) (oid laws (W.wword U)) := heq_ocast _ _ _
    have hX : HEq (otensor laws (oid laws []) (W.projWord U)) (W.projWord U) :=
      heq_of_eq (oid_nil_otensor laws _ hπ.1)
    refine (heq_ocomp (by simp) (by simp) (by simp) hpp (heq_ocomp (by simp) (by simp) (by simp)
      ((heq_oadj (by simp) (by simp) hpp).trans (heq_of_eq (oadj_oid _))) hX)).trans ?_
    rw [ocomp_oid_left laws _ hπ.1, ocomp_oid_left laws _ hπ.1]
    exact hX.symm
  | c :: w0 => by
    have ih := passPhysWord_coisom U w0
    have hq := obimod_passWord hW c U
    have hπ := obimod_projWord hW U
    have hp0 := obimod_passPhysWord hW U w0
    have hπ1 : R.OBimod laws (otensor laws (W.projWord U) (oid laws w0)) := obimod_otensor hπ (obimod_oid laws _)
    have hπ2 : R.OBimod laws (otensor laws (oid laws w0) (W.projWord U)) := obimod_otensor (obimod_oid laws _) hπ
    -- the first letter: `(r_c ⊗ 1)(r_c ⊗ 1)^† = (1_c ⊗ π_U) ⊗ 1`
    have eF : ocomp laws (otensor laws (W.passWord c U) (oid laws w0))
        (oadj laws (otensor laws (W.passWord c U) (oid laws w0))) =
        otensor laws (otensor laws (oid laws [c]) (W.projWord U)) (oid laws w0) := by
      rw [oadj_otensor laws _ _ hq.2.2 (leftComm_oid laws _), oadj_oid,
        otensor_ocomp_obimod laws _ _ _ _ (obimod_oadj laws hq) (obimod_oid laws _), passWord_coisom hW c U,
        ocomp_oid_right]
    -- the rest: `(1 ⊗ r)(1_c ⊗ π_U ⊗ 1)(1 ⊗ r)^† (1 ⊗ 1 ⊗ π_U) = 1_c ⊗ (1 ⊗ π_U)`
    have eR : ocomp laws (otensor laws (oid laws [c]) (W.passPhysWord U w0))
        (ocomp laws (otensor laws (oid laws [c]) (otensor laws (W.projWord U) (oid laws w0)))
          (ocomp laws (oadj laws (otensor laws (oid laws [c]) (W.passPhysWord U w0)))
            (otensor laws (oid laws [c]) (otensor laws (oid laws w0) (W.projWord U))))) =
        otensor laws (oid laws [c]) (otensor laws (oid laws w0) (W.projWord U)) := by
      rw [oadj_otensor laws _ _ (olin_oid _) hp0.2.1, oadj_oid,
        otensor_ocomp_obimod laws (oid laws [c]) (oadj laws (W.passPhysWord U w0)) (oid laws [c])
          (otensor laws (oid laws w0) (W.projWord U)) (obimod_oid laws _) (obimod_oadj laws hp0), ocomp_oid_right,
        otensor_ocomp_obimod laws (oid laws [c]) (otensor laws (W.projWord U) (oid laws w0)) (oid laws [c])
          (ocomp laws (oadj laws (W.passPhysWord U w0)) (otensor laws (oid laws w0) (W.projWord U)))
          (obimod_oid laws _) hπ1, ocomp_oid_right,
        otensor_ocomp_obimod laws (oid laws [c]) (W.passPhysWord U w0) (oid laws [c])
          (ocomp laws (otensor laws (W.projWord U) (oid laws w0))
            (ocomp laws (oadj laws (W.passPhysWord U w0)) (otensor laws (oid laws w0) (W.projWord U))))
          (obimod_oid laws _) hp0, ocomp_oid_right, ocomp_assoc, passPhysWord_proj hW U w0, ← ocomp_assoc, ih,
        otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) hπ, ocomp_oid_right, projWord_idem hW U]
    have hQ := W.heq_passPhysWord_cons U c w0
    have hT : HEq (otensor laws (oid laws (c :: w0)) (W.projWord U))
        (otensor laws (oid laws [c]) (otensor laws (oid laws w0) (W.projWord U))) :=
      (heq_otensor (by simp) (by simp) rfl rfl (heq_of_eq (otensor_oid_oid laws [c] w0)).symm HEq.rfl).trans
        (heq_otensor_assoc _ _ _)
    apply eq_of_heq
    refine (heq_ocomp (by simp) (by simp) (by simp) hQ (heq_ocomp (by simp) (by simp) (by simp)
      (heq_oadj (by simp) (by simp) hQ) hT)).trans ?_
    refine HEq.trans ?_ hT.symm
    rw [oadj_ocomp, ← ocomp_assoc, ← ocomp_assoc, ocomp_assoc laws (ocast R _ _ _) (oadj laws (ocast R _ _ _)),
      ocast_ocomp_oadj_ocast, eF]
    have hM : HEq (ocast R (by simp) (by simp) (otensor laws (otensor laws (oid laws [c]) (W.projWord U)) (oid laws w0))
        : R.OMap ([c] ++ (W.wword U ++ w0)) ([c] ++ (W.wword U ++ w0)))
        (otensor laws (oid laws [c]) (otensor laws (W.projWord U) (oid laws w0))) :=
      (heq_ocast _ _ _).trans (heq_otensor_assoc _ _ _)
    refine (heq_ocomp rfl rfl rfl HEq.rfl (heq_ocomp rfl rfl rfl hM HEq.rfl)).trans ?_
    exact heq_of_eq eR

/-! ### The crossing of a test with a word of whole types -/

section Tests

variable (T : Paper.Section15Steps.LiftTests R laws)

omit hW in
variable (W) in
/-- **The crossing of a test with a word of whole types**: `c_{P,U} = r_{U,w}^† (P ⊗ π_U)`, with `r_{U,w}` the passage
of `U` through the word `w` of the test. -/
def testCross (i : T.ι) (U : List W.T) : R.OMap (T.word i ++ W.wword U) (W.wword U ++ T.word i) :=
  ocomp laws (oadj laws (W.passPhysWord U (T.word i))) (otensor laws (T.proj i) (W.projWord U))

theorem obimod_testCross (i : T.ι) (U : List W.T) : R.OBimod laws (testCross W T i U) :=
  obimod_ocomp (obimod_oadj laws (obimod_passPhysWord hW U _)) (obimod_otensor (T.obimod i) (obimod_projWord hW U))

variable {T} (hTi : ∀ i, ocomp laws (T.proj i) (T.proj i) = T.proj i) (hP : ∀ i t, W.PassesMap t (T.proj i))

include hP in
/-- The passage of a word of whole types through the word of a test commutes with the test (the projection rule). -/
theorem passPhysWord_test (i : T.ι) (U : List W.T) :
    ocomp laws (W.passPhysWord U (T.word i)) (otensor laws (W.projWord U) (T.proj i)) =
      ocomp laws (otensor laws (T.proj i) (W.projWord U)) (W.passPhysWord U (T.word i)) :=
  passPhysWord_natural hW (T.obimod i) (hP i) U

include hP in
/-- The adjoint passage commutes with the test. -/
theorem oadj_passPhysWord_test (i : T.ι) (U : List W.T) :
    ocomp laws (oadj laws (W.passPhysWord U (T.word i))) (otensor laws (T.proj i) (W.projWord U)) =
      ocomp laws (otensor laws (W.projWord U) (T.proj i)) (oadj laws (W.passPhysWord U (T.word i))) := by
  have hπ := obimod_projWord hW U
  have h := congrArg (oadj laws) (passPhysWord_test hW hP i U)
  rw [oadj_ocomp, oadj_ocomp, oadj_otensor laws _ _ hπ.2.2 (T.obimod i).2.1,
    oadj_otensor laws _ _ (T.obimod i).2.2 hπ.2.1, T.adj i, oadj_projWord hW U] at h
  exact h.symm

include hTi in
omit hW in
theorem otensor_test_idem (i : T.ι) {u : List (Fin R.letters)} {p : R.OMap u u} (hp : R.OBimod laws p)
    (hpp : ocomp laws p p = p) :
    ocomp laws (otensor laws (T.proj i) p) (otensor laws (T.proj i) p) = otensor laws (T.proj i) p := by
  rw [otensor_ocomp_obimod laws _ _ _ _ (T.obimod i) hp, hTi i, hpp]

include hTi in
omit hW in
theorem otensor_idem_test (i : T.ι) {u : List (Fin R.letters)} {p : R.OMap u u} (hp : R.OBimod laws p)
    (hpp : ocomp laws p p = p) :
    ocomp laws (otensor laws p (T.proj i)) (otensor laws p (T.proj i)) = otensor laws p (T.proj i) := by
  rw [otensor_ocomp_obimod laws _ _ _ _ hp (T.obimod i), hTi i, hpp]

include hTi in
/-- **The crossing of a test is isometric on its range**: `c^† c = P ⊗ π_U`. -/
theorem testCross_unitary_left (i : T.ι) (U : List W.T) :
    ocomp laws (oadj laws (testCross W T i U)) (testCross W T i U) = otensor laws (T.proj i) (W.projWord U) := by
  have hπ := obimod_projWord hW U
  have hPi := T.obimod i
  have hsplit : otensor laws (T.proj i) (W.projWord U) =
      ocomp laws (otensor laws (oid laws (T.word i)) (W.projWord U)) (otensor laws (T.proj i) (oid laws _)) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ hPi hπ, ocomp_oid_left laws _ hPi.1, ocomp_oid_right]
  have hc : ocomp laws (W.passPhysWord U (T.word i))
      (ocomp laws (oadj laws (W.passPhysWord U (T.word i))) (otensor laws (T.proj i) (W.projWord U))) =
      otensor laws (T.proj i) (W.projWord U) := by
    rw [hsplit, ocomp_assoc laws (oadj laws (W.passPhysWord U (T.word i))),
      ocomp_assoc laws (W.passPhysWord U (T.word i)), passPhysWord_coisom hW U, ← hsplit]
  unfold testCross
  rw [oadj_ocomp, oadj_oadj laws _ (obimod_passPhysWord hW U _).1, oadj_otensor laws _ _ hPi.2.2 hπ.2.1, T.adj i,
    oadj_projWord hW U, ← ocomp_assoc, hc, otensor_test_idem hTi i hπ (projWord_idem hW U)]

include hTi hP in
/-- **The crossing of a test is coisometric onto its range**: `c c^† = π_U ⊗ P`. -/
theorem testCross_unitary_right (i : T.ι) (U : List W.T) :
    ocomp laws (testCross W T i U) (oadj laws (testCross W T i U)) = otensor laws (W.projWord U) (T.proj i) := by
  have hπ := obimod_projWord hW U
  have hPi := T.obimod i
  have hsplit : otensor laws (W.projWord U) (T.proj i) =
      ocomp laws (otensor laws (W.projWord U) (oid laws (T.word i))) (otensor laws (oid laws _) (T.proj i)) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _), ocomp_oid_right,
      ocomp_oid_left laws _ hPi.1]
  unfold testCross
  rw [oadj_ocomp, oadj_oadj laws _ (obimod_passPhysWord hW U _).1, oadj_otensor laws _ _ hPi.2.2 hπ.2.1, T.adj i,
    oadj_projWord hW U,
    ocomp_assoc laws (ocomp laws (oadj laws (W.passPhysWord U (T.word i))) (otensor laws (T.proj i) (W.projWord U))),
    ← ocomp_assoc laws (oadj laws (W.passPhysWord U (T.word i))) (otensor laws (T.proj i) (W.projWord U)),
    otensor_test_idem hTi i hπ (projWord_idem hW U), ← ocomp_assoc, ← passPhysWord_test hW hP i U, hsplit,
    ocomp_assoc laws (W.passPhysWord U (T.word i)), ocomp_assoc laws (oadj laws (W.passPhysWord U (T.word i))),
    passPhysWord_isom_proj hW U, ← hsplit]

omit hW hP hTi in
variable (W T) in
/-- **A test passes a map of whole words**: `c_{P,V} (P ⊗ g) = (g ⊗ P) c_{P,U}`. -/
def TestPasses (i : T.ι) {U V : List W.T} (g : R.OMap (W.wword U) (W.wword V)) : Prop :=
  ocomp laws (testCross W T i V) (otensor laws (T.proj i) g) = ocomp laws (otensor laws g (T.proj i)) (testCross W T i U)

include hTi hP in
/-- **A test passes every bimodule map of whole words that every letter passes and that the range projections
compress.** -/
theorem testCross_passes (i : T.ι) {U V : List W.T} {g : R.OMap (W.wword U) (W.wword V)} (hg : R.OBimod laws g)
    (pg : ∀ c, W.LetterPasses c g) (hgl : ocomp laws (W.projWord V) g = g) (hgr : ocomp laws g (W.projWord U) = g) :
    TestPasses W T i g := by
  have hπU := obimod_projWord hW U
  have hπV := obimod_projWord hW V
  have hPi := T.obimod i
  have hOw := obimod_oid laws (T.word i)
  have ha := passPhysWord_letterPasses hW hg pg (T.word i)
  have e1 : ocomp laws (otensor laws (oid laws (T.word i)) g) (otensor laws (oid laws (T.word i)) (W.projWord U)) =
      otensor laws (oid laws (T.word i)) g := by
    rw [otensor_ocomp_obimod laws _ _ _ _ hOw hg, ocomp_oid_right, hgr]
  have e2 : ocomp laws (otensor laws (W.projWord V) (oid laws (T.word i))) (otensor laws g (oid laws (T.word i))) =
      otensor laws g (oid laws (T.word i)) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ hg hOw, ocomp_oid_right, hgl]
  have hb : ocomp laws (oadj laws (W.passPhysWord V (T.word i)))
      (ocomp laws (otensor laws (oid laws (T.word i)) g) (otensor laws (oid laws (T.word i)) (W.projWord U))) =
      ocomp laws (otensor laws g (oid laws (T.word i)))
        (ocomp laws (oadj laws (W.passPhysWord U (T.word i))) (otensor laws (oid laws (T.word i)) (W.projWord U))) := by
    calc _ = ocomp laws (oadj laws (W.passPhysWord V (T.word i)))
          (ocomp laws (otensor laws (oid laws (T.word i)) g) (ocomp laws (W.passPhysWord U (T.word i))
            (ocomp laws (oadj laws (W.passPhysWord U (T.word i)))
              (otensor laws (oid laws (T.word i)) (W.projWord U))))) := by rw [passPhysWord_coisom hW U]
      _ = ocomp laws (ocomp laws (oadj laws (W.passPhysWord V (T.word i)))
            (ocomp laws (otensor laws (oid laws (T.word i)) g) (W.passPhysWord U (T.word i))))
          (ocomp laws (oadj laws (W.passPhysWord U (T.word i)))
            (otensor laws (oid laws (T.word i)) (W.projWord U))) := by simp only [ocomp_assoc]
      _ = ocomp laws (ocomp laws (oadj laws (W.passPhysWord V (T.word i)))
            (ocomp laws (W.passPhysWord V (T.word i))
              (ocomp laws (otensor laws (W.projWord V) (oid laws (T.word i))) (otensor laws g (oid laws (T.word i))))))
          (ocomp laws (oadj laws (W.passPhysWord U (T.word i)))
            (otensor laws (oid laws (T.word i)) (W.projWord U))) := by rw [e2, ha]
      _ = _ := by
        rw [ocomp_assoc laws (W.passPhysWord V (T.word i)), ocomp_assoc laws (oadj laws (W.passPhysWord V (T.word i))),
          passPhysWord_isom_proj hW V, e2]
  have hL : ocomp laws (testCross W T i V) (otensor laws (T.proj i) g) =
      ocomp laws (otensor laws g (oid laws (T.word i))) (testCross W T i U) := by
    have s1 : ocomp laws (otensor laws (T.proj i) (W.projWord V)) (otensor laws (T.proj i) g) =
        ocomp laws (ocomp laws (otensor laws (oid laws (T.word i)) g) (otensor laws (oid laws (T.word i)) (W.projWord U)))
          (otensor laws (T.proj i) (oid laws (W.wword U))) := by
      rw [otensor_ocomp_obimod laws _ _ _ _ hPi hπV, hTi i, hgl, e1,
        otensor_ocomp_obimod laws _ _ _ _ hPi hg, ocomp_oid_right, ocomp_oid_left laws _ hPi.1]
    have s2 : ocomp laws (otensor laws (oid laws (T.word i)) (W.projWord U)) (otensor laws (T.proj i) (oid laws _)) =
        otensor laws (T.proj i) (W.projWord U) := by
      rw [otensor_ocomp_obimod laws _ _ _ _ hPi hπU, ocomp_oid_left laws _ hPi.1, ocomp_oid_right]
    unfold testCross
    rw [← ocomp_assoc, s1, ocomp_assoc laws (oadj laws _) (ocomp laws _ _), hb, ← ocomp_assoc, ← ocomp_assoc, s2]
  have hR : ocomp laws (otensor laws g (T.proj i)) (testCross W T i U) =
      ocomp laws (otensor laws g (oid laws (T.word i))) (testCross W T i U) := by
    have s3 : otensor laws g (T.proj i) =
        ocomp laws (otensor laws g (oid laws (T.word i))) (otensor laws (W.projWord U) (T.proj i)) := by
      rw [otensor_ocomp_obimod laws _ _ _ _ hπU (obimod_oid laws _), hgr, ocomp_oid_left laws _ hPi.1]
    unfold testCross
    rw [s3, ← ocomp_assoc, ocomp_assoc laws (otensor laws (W.projWord U) (T.proj i)),
      ← oadj_passPhysWord_test hW hP i U, ← ocomp_assoc laws (oadj laws _),
      otensor_test_idem hTi i hπU (projWord_idem hW U)]
  unfold TestPasses
  rw [hL, hR]

omit hTi hP in
/-- **The crossing with the empty word is the test.** -/
theorem testCross_nil (i : T.ι) :
    testCross W T i [] = ocast R (List.append_nil _).symm (List.nil_append _).symm (T.proj i) := by
  have hPi := T.obimod i
  apply eq_of_heq
  refine HEq.trans ?_ (heq_ocast _ _ _).symm
  unfold testCross
  have h1 : HEq (oadj laws (W.passPhysWord [] (T.word i))) (oid laws (T.word i)) :=
    (heq_oadj (by simp [wword]) (by simp [wword]) (heq_passPhysWord_nil (W := W) (T.word i))).trans
      (heq_of_eq (oadj_oid _))
  have h2 : HEq (otensor laws (T.proj i) (W.projWord [])) (T.proj i) :=
    (heq_of_eq (otensor_oid_nil laws _ hPi.1)).trans (heq_ocast _ _ _)
  refine (heq_ocomp (by simp [wword]) (by simp [wword]) (by simp [wword]) h1 h2).trans ?_
  rw [ocomp_oid_left laws _ hPi.1]

include hTi hP in
/-- The crossing lands in the range of `π_U ⊗ P`. -/
theorem testCross_out (i : T.ι) (U : List W.T) :
    ocomp laws (otensor laws (W.projWord U) (T.proj i)) (testCross W T i U) = testCross W T i U := by
  unfold testCross
  rw [oadj_passPhysWord_test hW hP i U, ocomp_assoc,
    otensor_idem_test hTi i (obimod_projWord hW U) (projWord_idem hW U)]

include hTi hP in
/-- **The crossing with a joined word is cabled**: `c_{P,UV} = (π_U ⊗ c_{P,V}) (c_{P,U} ⊗ π_V)`, up to the
equalities of words. -/
theorem heq_testCross_append (i : T.ι) (U V : List W.T) :
    HEq (testCross W T i (U ++ V))
      (ocomp laws (otensor laws (W.projWord U) (testCross W T i V))
        (ocast R (u' := (T.word i ++ W.wword U) ++ W.wword V) (v' := W.wword U ++ (T.word i ++ W.wword V)) rfl
          (by simp) (otensor laws (testCross W T i U) (W.projWord V)))) := by
  have hπU := obimod_projWord hW U
  have hπV := obimod_projWord hW V
  have hPi := T.obimod i
  have hQU := obimod_passPhysWord hW U (T.word i)
  have hQV := obimod_passPhysWord hW V (T.word i)
  have hA := obimod_testCross hW T i U
  -- the passage of the joined word and the projection of the joined word
  have hQ := heq_passPhysWord_append_left hW U V (T.word i)
  have hp : HEq (otensor laws (T.proj i) (W.projWord (U ++ V)))
      (otensor laws (otensor laws (T.proj i) (W.projWord U)) (W.projWord V)) := by
    refine HEq.trans ?_ (heq_otensor_assoc _ _ _).symm
    refine heq_otensor rfl rfl (by simp [wword]) (by simp [wword]) HEq.rfl ?_
    rw [projWord_append hW]
    exact heq_ocast _ _ _
  unfold testCross at *
  refine (heq_ocomp (by simp [wword]) (by simp [wword]) (by simp [wword]) (heq_oadj (by simp [wword])
    (by simp [wword]) hQ) hp).trans ?_
  rw [oadj_ocomp, ← ocomp_assoc, oadj_otensor laws _ _ hQU.2.2 (leftComm_oid laws _), oadj_oid,
    otensor_ocomp_obimod laws _ _ _ _ (obimod_otensor hPi hπU) (obimod_oid laws _), ocomp_oid_left laws _ hπV.1]
  -- `c_{P,U} ⊗ π_V` lands in the range of `(π_U ⊗ P) ⊗ π_V`
  have hX : otensor laws (ocomp laws (oadj laws (W.passPhysWord U (T.word i))) (otensor laws (T.proj i) (W.projWord U)))
      (W.projWord V) = ocomp laws (otensor laws (otensor laws (W.projWord U) (T.proj i)) (W.projWord V))
        (otensor laws (ocomp laws (oadj laws (W.passPhysWord U (T.word i))) (otensor laws (T.proj i) (W.projWord U)))
          (W.projWord V)) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ hA hπV, projWord_idem hW V]
    exact congrArg (fun f => otensor laws f (W.projWord V)) (testCross_out hW hTi hP i U).symm
  conv_lhs => rw [hX, ocomp_assoc]
  refine heq_ocomp rfl (by simp) rfl ?_ (heq_ocast _ _ _).symm
  -- `(1 ⊗ r_V^†) ((π_U ⊗ P) ⊗ π_V) = π_U ⊗ c_{P,V}`
  have hO : HEq (oadj laws (ocast R (u' := W.wword U ++ (W.wword V ++ T.word i))
      (v' := (W.wword U ++ T.word i) ++ W.wword V) rfl (by simp)
        (otensor laws (oid laws (W.wword U)) (W.passPhysWord V (T.word i)))))
      (otensor laws (oid laws (W.wword U)) (oadj laws (W.passPhysWord V (T.word i)))) := by
    refine (heq_oadj rfl (by simp) (heq_ocast _ _ _)).trans ?_
    rw [oadj_otensor laws _ _ (olin_oid _) hQV.2.1, oadj_oid]
  refine (heq_ocomp (by simp) (by simp) rfl hO (heq_otensor_assoc _ _ _)).trans ?_
  rw [otensor_ocomp_obimod laws _ _ _ _ hπU (obimod_oadj laws hQV), ocomp_oid_left laws _ hπU.1]

omit hTi hP in
/-- A neutral map is compressed by the range projections on both sides. -/
theorem neutralMap_compress {U V : List W.T} {g : R.OMap (W.wword U) (W.wword V)} (hg : W.NeutralMap g) :
    ocomp laws (W.projWord V) g = g ∧ ocomp laws g (W.projWord U) = g := by
  have h := hg.2.1
  constructor
  · conv_lhs => rw [← h]
    rw [ocomp_assoc, projWord_idem hW V, h]
  · conv_lhs => rw [← h]
    rw [← ocomp_assoc, ← ocomp_assoc, projWord_idem hW U, h]

include hTi hP in
/-- **A test passes every neutral map passed by every letter.** -/
theorem testCross_passes_neutral (i : T.ι) {U V : List W.T} {g : R.OMap (W.wword U) (W.wword V)}
    (hg : W.NeutralMap g) (pg : ∀ c, W.LetterPasses c g) : TestPasses W T i g :=
  testCross_passes hW hTi hP i hg.1 pg (neutralMap_compress hW hg).1 (neutralMap_compress hW hg).2

include hTi hP in
/-- **A test passes the product of every whole type.** -/
theorem testCross_passes_mul (i : T.ι) (t : W.T) :
    TestPasses W T i (U := [t, t]) (V := [t]) (ocast R (wword_pair t t).symm (wword_single t).symm (W.mul t)) :=
  testCross_passes_neutral hW hTi hP i (neutralMap_mul hW t) fun c => letterPasses_mul hW c t

include hTi hP in
/-- **A test passes the unit of every whole type.** -/
theorem testCross_passes_unit (i : T.ι) (t : W.T) :
    TestPasses W T i (U := []) (V := [t]) (ocast R rfl (wword_single t).symm (W.unit t)) :=
  testCross_passes_neutral hW hTi hP i (neutralMap_unit hW t) fun c => letterPasses_unit hW c t

include hTi hP in
/-- **A test passes the crossing of every two whole types.** -/
theorem testCross_passes_cross (i : T.ι) (t t' : W.T) :
    TestPasses W T i (U := [t, t']) (V := [t', t])
      (ocast R (wword_pair t t').symm (wword_pair t' t).symm (W.cross t t')) :=
  testCross_passes_neutral hW hTi hP i (neutralMap_cross hW t t') fun c => letterPasses_cross hW c t t'

end Tests

end SymPlGH.Evaluation.Odd.Record.RecordDatum.WholeLifts

namespace SymPlGH.Paper.Section15Steps

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum
  SymPlGH.Evaluation.Odd.Record.RecordDatum.WholeLifts
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- **The passages of the tests through the words of whole types** (step 15.p.9.cuts): the crossing of each test with
each word of whole types, a bimodule map, the test itself at the empty word, cabled along joined words, unitary on
the ranges, and natural for the bimodule maps of whole words passed by every letter (among them the products, the
units and the crossings of the whole types). -/
structure LiftTests.Passages (W : R.WholeLifts laws) (T : LiftTests R laws) where
  crossT : ∀ i (U : List W.T), R.OMap (T.word i ++ W.wword U) (W.wword U ++ T.word i)
  obimod : ∀ i U, R.OBimod laws (crossT i U)
  nil : ∀ i, crossT i [] = ocast R (List.append_nil _).symm (List.nil_append _).symm (T.proj i)
  append : ∀ i U V, HEq (crossT i (U ++ V))
    (ocomp laws (otensor laws (W.projWord U) (crossT i V))
      (ocast R (u' := (T.word i ++ W.wword U) ++ W.wword V) (v' := W.wword U ++ (T.word i ++ W.wword V)) rfl
        (by simp) (otensor laws (crossT i U) (W.projWord V))))
  unitary_left : ∀ i U, ocomp laws (oadj laws (crossT i U)) (crossT i U) = otensor laws (T.proj i) (W.projWord U)
  unitary_right : ∀ i U, ocomp laws (crossT i U) (oadj laws (crossT i U)) = otensor laws (W.projWord U) (T.proj i)
  passes : ∀ i {U V : List W.T} (g : R.OMap (W.wword U) (W.wword V)), R.OBimod laws g →
    (∀ c, W.LetterPasses c g) → ocomp laws (W.projWord V) g = g → ocomp laws g (W.projWord U) = g →
      ocomp laws (crossT i V) (otensor laws (T.proj i) g) = ocomp laws (otensor laws g (T.proj i)) (crossT i U)
  pass_mul : ∀ i t, ocomp laws (crossT i [t]) (otensor laws (T.proj i)
      (ocast R (wword_pair t t).symm (wword_single t).symm (W.mul t))) =
    ocomp laws (otensor laws (ocast R (wword_pair t t).symm (wword_single t).symm (W.mul t)) (T.proj i))
      (crossT i [t, t])
  pass_unit : ∀ i t, ocomp laws (crossT i [t]) (otensor laws (T.proj i)
      (ocast R (u' := W.wword []) rfl (wword_single t).symm (W.unit t))) =
    ocomp laws (otensor laws (ocast R (u' := W.wword []) rfl (wword_single t).symm (W.unit t)) (T.proj i))
      (crossT i [])
  pass_cross : ∀ i t t', ocomp laws (crossT i [t', t]) (otensor laws (T.proj i)
      (ocast R (wword_pair t t').symm (wword_pair t' t).symm (W.cross t t'))) =
    ocomp laws (otensor laws (ocast R (wword_pair t t').symm (wword_pair t' t).symm (W.cross t t')) (T.proj i))
      (crossT i [t, t'])

/-- **The tests pass the words of whole types** when every whole type passes each test (the projection rule) and the
tests are idempotent: the crossings `c_{P,U} = r_{U,w}^† (P ⊗ π_U)`. -/
def LiftTests.passagesOf {W : R.WholeLifts laws} (hW : W.Laws) (T : LiftTests R laws)
    (hTi : ∀ i, ocomp laws (T.proj i) (T.proj i) = T.proj i) (hP : ∀ i t, W.PassesMap t (T.proj i)) :
    LiftTests.Passages W T where
  crossT := testCross W T
  obimod := obimod_testCross hW T
  nil := testCross_nil hW
  append := heq_testCross_append hW hTi hP
  unitary_left := testCross_unitary_left hW hTi
  unitary_right := testCross_unitary_right hW hTi hP
  passes i _ _ _ hg pg hgl hgr := testCross_passes hW hTi hP i hg pg hgl hgr
  pass_mul := testCross_passes_mul hW hTi hP
  pass_unit := testCross_passes_unit hW hTi hP
  pass_cross := testCross_passes_cross hW hTi hP

/-- **The projection rule for the tests at the host of a cell**: when the cables of the vacua of the host through the
words of wire letters are natural for the idempotent maps of a class, every whole type passes every idempotent test
whose carried map is of the class. -/
theorem wireCell_passesMap_tests (C : R.WireCell laws) (hC : C.Laws) (F : C.vacua.FusedLetters)
    {Act : ∀ {u : List (Fin R.letters)}, R.OMap u u → Prop} (hw : C.vacua.ProjRuleOn F.wire Act)
    (T : LiftTests R laws) (hTi : ∀ i, ocomp laws (T.proj i) (T.proj i) = T.proj i)
    (hA : ∀ i, Act (F.flatConj (T.proj i))) : ∀ i t, (RecordDatum.WireCell.lifts C).PassesMap t (T.proj i) := by
  intro i t
  have hv : ∀ v, ocomp laws (C.vacua.vcable v (T.word i)) (otensor laws (oid laws (C.vacua.host v)) (T.proj i)) =
      ocomp laws (otensor laws (T.proj i) (oid laws (C.vacua.host v))) (C.vacua.vcable v (T.word i)) := fun v =>
    RecordVacua.projRule_of_fused F hw v (T.proj i) (hA i) (T.obimod i) 1 one_ne_zero
      (by rw [inv_one, one_smul]; exact hTi i)
  exact RecordVacua.passPhys_density_gen (WireCell.vacuaOf_laws laws hC) t (T.obimod i) hv

/-- **The passages of the tests at the host of a cell**, from the projection rule. -/
def wireCell_testPassages (C : R.WireCell laws) (hC : C.Laws) (F : C.vacua.FusedLetters)
    {Act : ∀ {u : List (Fin R.letters)}, R.OMap u u → Prop} (hw : C.vacua.ProjRuleOn F.wire Act)
    (T : LiftTests R laws) (hTi : ∀ i, ocomp laws (T.proj i) (T.proj i) = T.proj i)
    (hA : ∀ i, Act (F.flatConj (T.proj i))) : LiftTests.Passages (RecordDatum.WireCell.lifts C) T :=
  LiftTests.passagesOf (RecordDatum.WireCell.lifts_laws hC) T hTi (wireCell_passesMap_tests C hC F hw T hTi hA)

/-! ### Tests on words of wire letters -/

/-- **On a word of letters read on themselves, the carried word is the word and the reading is the identity.** -/
theorem flat_of_fixed {X : RecordDatum.RecordVacua laws} (F : X.FusedLetters) :
    ∀ u : List (Fin R.letters), (∀ c ∈ u, F.fl c = [c] ∧ HEq (F.φ c) (oid laws [c])) →
      F.flat u = u ∧ HEq (F.flatMap u) (oid laws u)
  | [], _ => ⟨rfl, HEq.rfl⟩
  | c :: u, h => by
    obtain ⟨ih1, ih2⟩ := flat_of_fixed F u fun d hd => h d (List.mem_cons_of_mem c hd)
    obtain ⟨h1, h2⟩ := h c List.mem_cons_self
    have hw : F.flat (c :: u) = c :: u := by
      show F.fl c ++ flatWord F.fl u = c :: u
      rw [h1]
      exact congrArg (c :: ·) ih1
    refine ⟨hw, ?_⟩
    show HEq (otensor laws (F.φ c) (RecordDatum.RecordVacua.FusedLetters.flatMap F u)) (oid laws (c :: u))
    refine (heq_otensor rfl h1 rfl ih1 h2 ih2).trans ?_
    rw [otensor_oid_oid]
    exact heq_oid rfl

/-- **On a word of letters read on themselves, the carried map is the map.** -/
theorem heq_flatConj_of_fixed {X : RecordDatum.RecordVacua laws} (F : X.FusedLetters) {u : List (Fin R.letters)}
    (h : ∀ c ∈ u, F.fl c = [c] ∧ HEq (F.φ c) (oid laws [c])) {A : R.OMap u u} (hA : R.LeftLinear A) :
    HEq (F.flatConj A) A := by
  obtain ⟨h1, h2⟩ := flat_of_fixed F u h
  rw [RecordDatum.RecordVacua.FusedLetters.flatConj_def]
  refine (heq_ocomp h1 rfl h1 h2 (heq_ocomp h1 rfl rfl HEq.rfl ((heq_oadj rfl h1 h2).trans
    (heq_of_eq (oadj_oid _))))).trans ?_
  rw [ocomp_oid_right, ocomp_oid_left laws _ hA]

/-- **The passages of the tests at the host of a cell, for a projection rule whose class contains the tests**: when
the tests lie on words of letters read on themselves, every test is in the class of the rule after it is carried to
the words of wire letters. -/
def wireCell_testPassages_of_fixed (C : R.WireCell laws) (hC : C.Laws) (F : C.vacua.FusedLetters)
    {Act : ∀ {u : List (Fin R.letters)}, R.OMap u u → Prop} (T : LiftTests R laws)
    (hw : C.vacua.ProjRuleOn F.wire (fun {u} J => Act J ∨ ∃ i, ∃ _ : u = T.word i, HEq J (T.proj i)))
    (hTi : ∀ i, ocomp laws (T.proj i) (T.proj i) = T.proj i)
    (hfix : ∀ i, ∀ c ∈ T.word i, F.fl c = [c] ∧ HEq (F.φ c) (oid laws [c])) :
    LiftTests.Passages (RecordDatum.WireCell.lifts C) T :=
  wireCell_testPassages C hC F hw T hTi fun i =>
    Or.inr ⟨i, (flat_of_fixed F (T.word i) (hfix i)).1, heq_flatConj_of_fixed F (hfix i) (T.obimod i).1⟩

end SymPlGH.Paper.Section15Steps
