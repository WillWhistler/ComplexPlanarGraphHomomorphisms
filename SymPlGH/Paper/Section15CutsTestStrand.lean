module

public import SymPlGH.Paper.Section15CutsTwoLetterTests
public import SymPlGH.Evaluation.Odd.Record.PathNeutral

/-!
# Section 15.12, clause (CU) and (T0): a test passing the maps of the record

A test of the cuts (the lift of the part of grade zero of a two-letter string at a place, a bimodule projection `P` on
an opened word `w`) passes the record words through a strand: for every word `u` a bimodule map
`π_u : w u → u w`, the projection `P` itself at the empty word, cabled along joined words, unitary on the ranges
(`TestStrand`). A map `g : u → v` is passed by the test when `π_v (P ⊗ g) = (g ⊗ P) π_u` (`TestStrand.Nat`).

* `nat_ocomp`, `nat_oid`, `nat_oadj`, `nat_otensor`, `nat_ocast`: the maps passed by a test are closed under
  composition, tensor product and adjoint and contain the identities.
* `nat_ocut`: the cut of a passed map by an element of `𝒞` is passed.
* `nat_closed`: **a closed map passed by the test acts alike on both sides of it**; so a closed map passed by every test
  and neutral for the whole lifts is the cut of the identity by an element of `𝒞`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum
  SymPlGH.Evaluation.Odd.Record.RecordDatum.WholeLifts
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- **The strand of the tests through the record words**: for each test and each word `u` a bimodule map
`π_u : w u → u w`, the test itself at the empty word, cabled along joined words, in the range of the test on both
sides and unitary there; the tests are idempotent. -/
structure TestStrand (T : LiftTests R laws) where
  pass : ∀ i (u : List (Fin R.letters)), R.OMap (T.word i ++ u) (u ++ T.word i)
  obimod : ∀ i u, R.OBimod laws (pass i u)
  proj_idem : ∀ i, ocomp laws (T.proj i) (T.proj i) = T.proj i
  nil : ∀ i, HEq (pass i []) (T.proj i)
  append : ∀ i (u u' : List (Fin R.letters)), HEq (pass i (u ++ u'))
    (ocomp laws (otensor laws (oid laws u) (pass i u'))
      (ocast R (List.append_assoc _ _ _) (List.append_assoc _ _ _) (otensor laws (pass i u) (oid laws u'))))
  in_proj : ∀ i u, ocomp laws (pass i u) (otensor laws (T.proj i) (oid laws u)) = pass i u
  out_proj : ∀ i u, ocomp laws (otensor laws (oid laws u) (T.proj i)) (pass i u) = pass i u
  unitary : ∀ i u, ocomp laws (oadj laws (pass i u)) (pass i u) = otensor laws (T.proj i) (oid laws u) ∧
    ocomp laws (pass i u) (oadj laws (pass i u)) = otensor laws (oid laws u) (T.proj i)

namespace TestStrand

variable {T : LiftTests R laws} (Q : TestStrand T)

/-- **A map passed by a test**: `π_v (P ⊗ g) = (g ⊗ P) π_u`. -/
def Nat (i : T.ι) {u v : List (Fin R.letters)} (g : R.OMap u v) : Prop :=
  ocomp laws (Q.pass i v) (otensor laws (T.proj i) g) = ocomp laws (otensor laws g (T.proj i)) (Q.pass i u)

variable {Q}

theorem nat_ocast (i : T.ι) {u v u' v' : List (Fin R.letters)} (hu : u = u') (hv : v = v') {g : R.OMap u v}
    (pg : Q.Nat i g) : Q.Nat i (ocast R hu hv g) := by
  subst hu hv
  exact pg

theorem otensor_testProj_ocomp (i : T.ι) (hPi : ocomp laws (T.proj i) (T.proj i) = T.proj i) {u v w : List (Fin R.letters)} (g : R.OMap v w) (f : R.OMap u v)
    (hg : R.OBimod laws g) :
    otensor laws (T.proj i) (ocomp laws g f) = ocomp laws (otensor laws (T.proj i) g) (otensor laws (T.proj i) f) := by
  rw [otensor_ocomp_obimod laws _ _ _ _ (T.obimod i) hg, hPi]

theorem otensor_ocomp_testProj (i : T.ι) (hPi : ocomp laws (T.proj i) (T.proj i) = T.proj i) {u v w : List (Fin R.letters)} (g : R.OMap v w) (f : R.OMap u v)
    (hf : R.OBimod laws f) :
    otensor laws (ocomp laws g f) (T.proj i) = ocomp laws (otensor laws g (T.proj i)) (otensor laws f (T.proj i)) := by
  rw [otensor_ocomp_obimod laws _ _ _ _ hf (T.obimod i), hPi]

variable (i : T.ι)

/-- **The maps passed by a test are closed under composition.** -/
theorem nat_ocomp {u v w : List (Fin R.letters)} {g : R.OMap v w} {f : R.OMap u v}
    (hg : R.OBimod laws g) (hf : R.OBimod laws f) (pg : Q.Nat i g) (pf : Q.Nat i f) :
    Q.Nat i (ocomp laws g f) := by
  unfold TestStrand.Nat at *
  rw [otensor_testProj_ocomp i (Q.proj_idem i) g f hg, ocomp_assoc, pg, ← ocomp_assoc, pf, ocomp_assoc,
    ← otensor_ocomp_testProj i (Q.proj_idem i) g f hf]

/-- **A test passes the identity.** -/
theorem nat_oid (w : List (Fin R.letters)) : Q.Nat i (oid laws w) := by
  unfold TestStrand.Nat
  rw [Q.in_proj i, Q.out_proj i]

/-- **The maps passed by a test are closed under adjoints.** -/
theorem nat_oadj {w w' : List (Fin R.letters)} {g : R.OMap w w'} (hg : R.OBimod laws g)
    (pg : Q.Nat i g) : Q.Nat i (oadj laws g) := by
  unfold TestStrand.Nat at *
  have hP := T.obimod i
  have hga := obimod_oadj laws hg
  have ha : ocomp laws (otensor laws (T.proj i) (oadj laws g)) (oadj laws (Q.pass i w')) =
      ocomp laws (oadj laws (Q.pass i w)) (otensor laws (oadj laws g) (T.proj i)) := by
    have h := congrArg (oadj laws) pg
    rwa [oadj_ocomp, oadj_ocomp, oadj_otensor laws _ _ hP.2.2 hg.2.1, oadj_otensor laws _ _ hg.2.2 hP.2.1,
      T.adj i] at h
  have e1 : ocomp laws (otensor laws (T.proj i) (oadj laws g)) (otensor laws (T.proj i) (oid laws w')) =
      otensor laws (T.proj i) (oadj laws g) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ hP hga, Q.proj_idem i, ocomp_oid_right]
  calc ocomp laws (Q.pass i w) (otensor laws (T.proj i) (oadj laws g))
      = ocomp laws (Q.pass i w) (ocomp laws (otensor laws (T.proj i) (oadj laws g))
          (ocomp laws (oadj laws (Q.pass i w')) (Q.pass i w'))) := by
        rw [(Q.unitary i w').1, e1]
    _ = ocomp laws (ocomp laws (Q.pass i w) (ocomp laws (otensor laws (T.proj i) (oadj laws g))
          (oadj laws (Q.pass i w')))) (Q.pass i w') := by
        rw [ocomp_assoc laws (otensor laws (T.proj i) (oadj laws g)) (oadj laws (Q.pass i w')) (Q.pass i w'),
          ocomp_assoc laws (Q.pass i w) (ocomp laws (otensor laws (T.proj i) (oadj laws g))
            (oadj laws (Q.pass i w'))) (Q.pass i w')]
    _ = ocomp laws (ocomp laws (Q.pass i w) (ocomp laws (oadj laws (Q.pass i w))
          (otensor laws (oadj laws g) (T.proj i)))) (Q.pass i w') := by rw [ha]
    _ = ocomp laws (otensor laws (oadj laws g) (T.proj i)) (Q.pass i w') := by
        rw [ocomp_assoc laws (Q.pass i w) (oadj laws (Q.pass i w)) (otensor laws (oadj laws g) (T.proj i)),
          (Q.unitary i w).2, otensor_ocomp_obimod laws _ _ _ _ hga hP, ocomp_oid_left laws _ hga.1,
          Q.proj_idem i]

/-- **The maps passed by a test are closed under tensor products.** -/
theorem nat_otensor {w₁ w₁' w₂ w₂' : List (Fin R.letters)} {g : R.OMap w₁ w₁'} {h : R.OMap w₂ w₂'}
    (hg : R.OBimod laws g) (hh : R.OBimod laws h) (pg : Q.Nat i g) (ph : Q.Nat i h) :
    Q.Nat i (otensor laws g h) := by
  unfold TestStrand.Nat at *
  have hP := T.obimod i
  have hp1 := Q.obimod i w₁
  have hp2' := Q.obimod i w₂'
  have eR : HEq (ocomp laws (otensor laws (otensor laws g h) (T.proj i)) (Q.pass i (w₁ ++ w₂)))
      (ocomp laws (otensor laws g (otensor laws h (T.proj i)))
        (ocomp laws (otensor laws (oid laws w₁) (Q.pass i w₂))
          (ocast R (List.append_assoc (T.word i) w₁ w₂) (List.append_assoc w₁ (T.word i) w₂)
            (otensor laws (Q.pass i w₁) (oid laws w₂))))) :=
    heq_ocomp rfl (List.append_assoc _ _ _) (List.append_assoc _ _ _) (RecordDatum.heq_otensor_assoc (laws := laws) _ _ _)
      (Q.append i w₁ w₂)
  have e1 : ocomp laws (otensor laws (Q.pass i w₁') (oid laws w₂')) (otensor laws (otensor laws (T.proj i) g) h) =
      ocomp laws (otensor laws (otensor laws g (T.proj i)) h) (otensor laws (Q.pass i w₁) (oid laws w₂)) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_otensor hP hg) (obimod_oid laws _), pg, ocomp_oid_left laws _ hh.1,
      otensor_ocomp_obimod laws _ _ _ _ hp1 hh, ocomp_oid_right]
  have eI : HEq (ocomp laws (ocast R (List.append_assoc (T.word i) w₁' w₂') (List.append_assoc w₁' (T.word i) w₂')
        (otensor laws (Q.pass i w₁') (oid laws w₂'))) (otensor laws (T.proj i) (otensor laws g h)))
      (ocomp laws (otensor laws g (otensor laws (T.proj i) h))
        (ocast R (List.append_assoc (T.word i) w₁ w₂) (List.append_assoc w₁ (T.word i) w₂)
          (otensor laws (Q.pass i w₁) (oid laws w₂)))) := by
    refine (heq_ocomp (List.append_assoc _ _ _).symm (List.append_assoc _ _ _).symm (List.append_assoc _ _ _).symm
      (heq_ocast _ _ _) (RecordDatum.heq_otensor_assoc (laws := laws) _ _ _).symm).trans ?_
    rw [e1]
    exact heq_ocomp (List.append_assoc _ _ _) (List.append_assoc _ _ _) (List.append_assoc _ _ _)
      (RecordDatum.heq_otensor_assoc (laws := laws) _ _ _) (heq_ocast _ _ _).symm
  have eO : ocomp laws (otensor laws (oid laws w₁') (Q.pass i w₂')) (otensor laws g (otensor laws (T.proj i) h)) =
      ocomp laws (otensor laws g (otensor laws h (T.proj i))) (otensor laws (oid laws w₁) (Q.pass i w₂)) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ hg hp2', ocomp_oid_left laws _ hg.1, ph,
      otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_otensor hh hP), ocomp_oid_right]
  apply eq_of_heq
  refine (heq_ocomp rfl rfl (List.append_assoc _ _ _) (Q.append i w₁' w₂') HEq.rfl).trans ?_
  rw [← ocomp_assoc]
  refine (heq_ocomp rfl rfl rfl HEq.rfl eI).trans ?_
  rw [ocomp_assoc, eO, ← ocomp_assoc]
  exact eR.symm


theorem nat_of_heq {u v u' v' : List (Fin R.letters)} (hu : u = u') (hv : v = v') {g : R.OMap u v}
    {g' : R.OMap u' v'} (h : HEq g g') (pg : Q.Nat i g) : Q.Nat i g' := by
  subst hu hv
  cases eq_of_heq h
  exact pg

/-- **The cut of a passed map by a central element acting alike on both sides of the test is passed.** -/
theorem nat_ocut {z : R.Reg → L.K} (hzc : R.IsCentral z) (hzP : ocut R z (T.proj i) = rcut laws z (T.proj i))
    {u v : List (Fin R.letters)} {g : R.OMap u v} (hg : R.LeftLinear g) (pg : Q.Nat i g) :
    Q.Nat i (ocut R z g) := by
  unfold TestStrand.Nat at *
  have hp := Q.obimod i v
  rw [← otensor_rcut_left laws hzc _ _ hg, ← hzP, otensor_ocut_left laws hzc,
    ocomp_ocut_right laws hzc _ _ hp.1 hp.2.1, pg, ocut_ocomp laws, otensor_ocut_left laws hzc]

/-- **A closed map passed by the test acts alike on both sides of it.** -/
theorem nat_closed {x : R.Reg → L.K} (hxc : R.IsCentral x) (pg : Q.Nat i (ocut R x (oid laws []))) :
    ocut R x (T.proj i) = rcut laws x (T.proj i) := by
  unfold TestStrand.Nat at pg
  have hP := T.obimod i
  have hL : HEq (ocomp laws (Q.pass i []) (otensor laws (T.proj i) (ocut R x (oid laws []))))
      (ocomp laws (T.proj i) (rcut laws x (T.proj i))) := by
    refine heq_ocomp (List.append_nil _) (List.append_nil _) (List.nil_append _) (Q.nil i) ?_
    unfold rcut
    exact (heq_ocast _ _ _).symm
  have hR : HEq (ocomp laws (otensor laws (ocut R x (oid laws [])) (T.proj i)) (Q.pass i []))
      (ocomp laws (ocut R x (T.proj i)) (T.proj i)) := by
    refine heq_ocomp (List.append_nil _) rfl rfl (heq_of_eq ?_) (Q.nil i)
    rw [otensor_ocut_left laws hxc, oid_nil_otensor laws _ hP.1]
  have e := eq_of_heq (hL.symm.trans ((heq_of_eq pg).trans hR))
  rw [ocomp_rcut hxc _ _ hP.1 hP, ← ocut_ocomp, Q.proj_idem i] at e
  exact e.symm

/-! ### The maps of the whole lifts passed by a test -/

section Whole

variable {W : R.WholeLifts laws} (hW : W.Laws)

/-- **The passages of the whole types passed by a test**: the test passes the range projections, the products, the
units and the passages through the letters of the whole types, and the cups of the letters. -/
structure WholeNat (Q : TestStrand T) (W : R.WholeLifts laws) : Prop where
  proj : ∀ i t, Q.Nat i (W.proj t)
  mul : ∀ i t, Q.Nat i (W.mul t)
  unit : ∀ i t, Q.Nat i (W.unit t)
  pass : ∀ i t c, Q.Nat i (W.pass t c)
  cup : ∀ i c, Q.Nat i (ocup laws c)

variable {i} (hN : WholeNat Q W)
include hW hN

theorem nat_passPhys (t : W.T) : ∀ w : List (Fin R.letters), Q.Nat i (W.passPhys t w)
  | [] => nat_of_heq i (by simp) (by simp) (W.heq_passPhys_nil t).symm (hN.proj i t)
  | c :: w => nat_of_heq i (by simp) (by simp) (W.heq_passPhys_cons t c w).symm
      (nat_ocomp i (obimod_otensor (obimod_oid laws _) (obimod_passPhys hW t w))
        (obimod_ocast _ _ (obimod_otensor (hW.obimod_pass t c) (obimod_oid laws _)))
        (nat_otensor i (obimod_oid laws _) (obimod_passPhys hW t w) (nat_oid i _) (nat_passPhys t w))
        (nat_ocast i _ _ (nat_otensor i (hW.obimod_pass t c) (obimod_oid laws _) (hN.pass i t c) (nat_oid i _))))

theorem nat_cross (t t' : W.T) : Q.Nat i (W.cross t t') := by
  rw [hW.cross_eq]
  have hPP := obimod_otensor (hW.obimod_proj t') (hW.obimod_proj t)
  have hPP' := obimod_otensor (hW.obimod_proj t) (hW.obimod_proj t')
  exact nat_ocomp i hPP (obimod_ocomp (obimod_passPhys hW t _) hPP')
    (nat_otensor i (hW.obimod_proj t') (hW.obimod_proj t) (hN.proj i t') (hN.proj i t))
    (nat_ocomp i (obimod_passPhys hW t _) hPP' (nat_passPhys hW hN t _)
      (nat_otensor i (hW.obimod_proj t) (hW.obimod_proj t') (hN.proj i t) (hN.proj i t')))

theorem nat_projWord : ∀ U : List W.T, Q.Nat i (W.projWord U)
  | [] => nat_oid i []
  | t :: U => nat_ocast i _ _ (nat_otensor i (hW.obimod_proj t) (obimod_projWord hW U) (hN.proj i t)
      (nat_projWord U))

theorem nat_passWord (c : Fin R.letters) : ∀ U : List W.T, Q.Nat i (W.passWord c U)
  | [] => nat_ocast i _ _ (nat_oid i [c])
  | t :: U => nat_ocast i _ _ (nat_ocomp i (obimod_otensor (hW.obimod_pass t c) (obimod_oid laws _))
      (obimod_ocast _ _ (obimod_otensor (obimod_oid laws _) (obimod_passWord hW c U)))
      (nat_otensor i (hW.obimod_pass t c) (obimod_oid laws _) (hN.pass i t c) (nat_oid i _))
      (nat_ocast i _ _ (nat_otensor i (obimod_oid laws _) (obimod_passWord hW c U) (nat_oid i _)
        (nat_passWord c U))))

omit hW in
theorem nat_cupWord : ∀ w : List (Fin R.letters), Q.Nat i (cupWord laws w)
  | [] => nat_oid i []
  | a :: w => nat_ocast i _ _ (nat_ocomp i
      (obimod_otensor (obimod_oid laws _) (obimod_otensor (obimod_cupWord laws w) (obimod_oid laws _)))
      (obimod_ocup laws a)
      (nat_otensor i (obimod_oid laws _) (obimod_otensor (obimod_cupWord laws w) (obimod_oid laws _))
        (nat_oid i _) (nat_otensor i (obimod_cupWord laws w) (obimod_oid laws _) (nat_cupWord w)
          (nat_oid i _)))
      (hN.cup i a))

omit hW in
theorem nat_unbendMap (w : List (Fin R.letters)) {B : R.OMap w w} (hB : R.OBimod laws B) (pB : Q.Nat i B) :
    Q.Nat i (unbendMap laws w B) :=
  nat_ocomp i (obimod_otensor hB (obimod_oid laws _)) (obimod_cupWord laws w)
    (nat_otensor i hB (obimod_oid laws _) pB (nat_oid i _)) (nat_cupWord hN w)

variable {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base} {Ch : W.LocalCharts rd} (hC : Ch.Laws)
  (hch : ∀ a, Q.Nat i (Ch.chart a))
include hC hch

theorem nat_pathChart : ∀ U : List (Fin p), Q.Nat i (W.pathChart Ch U)
  | [] => nat_oid i []
  | a :: U => by
    have hPU := obimod_pathChart hW hC U
    have hr := obimod_passWord hW (R.dual (base a)) (U.map Ch.ty)
    have hT : R.OBimod laws (pathTail Ch a U) := obimod_pathTail hW hC a U
    have pT : Q.Nat i (pathTail Ch a U) :=
      nat_ocomp i (obimod_otensor hPU (obimod_oid laws _)) (obimod_oadj laws hr)
        (nat_otensor i hPU (obimod_oid laws _) (nat_pathChart U) (nat_oid i _))
        (nat_oadj i hr (nat_passWord hW hN _ _))
    exact nat_ocast i _ _ (nat_ocomp i (obimod_otensor (obimod_oid laws _) hT)
      (obimod_ocast _ _ (obimod_otensor (hC.obimod_chart a) (obimod_oid laws _)))
      (nat_otensor i (obimod_oid laws _) hT (nat_oid i _) pT)
      (nat_ocast i _ _ (nat_otensor i (hC.obimod_chart a) (obimod_oid laws _) (hch a) (nat_oid i _))))

/-- **The bend of a passed endomorphism of a path is passed.** -/
theorem nat_bend (U : List (Fin p)) {B : R.OMap (U.map base) (U.map base)} (hB : R.OBimod laws B)
    (pB : Q.Nat i B) : Q.Nat i (W.bend Ch U B) := by
  have hP := obimod_pathChart hW hC U
  exact nat_ocomp i (obimod_oadj laws hP) (obimod_ocast _ _ (obimod_unbendMap laws _ hB))
    (nat_oadj i hP (nat_pathChart hW hN hC hch U)) (nat_ocast i _ _ (nat_unbendMap hN _ hB pB))

end Whole

end TestStrand

end SymPlGH.Paper.Section15Steps
