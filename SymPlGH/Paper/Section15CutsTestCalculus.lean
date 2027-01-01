module

public import SymPlGH.Paper.Section15CutsTestStrand
public import SymPlGH.Paper.Section15CutsWholeCalculus
public import SymPlGH.Paper.Section15CutsWholeDescent

/-!
# Section 15.12, clause (CU): the calculus at a cut passed by the tests

Over the whole lifts with a strand of the tests (`TestStrand`) that passes the structure maps of the whole lifts
(`TestStrand.WholeNat`), the calculus at a scalar idempotent `e` consists of the cuts by `e` of the neutral maps passed
by every test (`testCutMaps`). It contains the cut structure maps and is closed under composition, tensor product,
adjoint and the bends of the whole letters; its closed maps are the cuts by `e` of the elements of `𝒞`
(`closed_testCutMaps`). When every element of `𝒞` is a number on `e`, it is a calculus at the cut `e`
(`testCutCalculus`), and the member of an atom below `e` descends to it (`testCutDescent`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum
  SymPlGH.Evaluation.Odd.Record.RecordDatum.WholeLifts
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}
  {T : LiftTests R laws} (Q : TestStrand T)

namespace TestStrand

theorem nat_zero (i : T.ι) {u v : List (Fin R.letters)} : Q.Nat i (0 : R.OMap u v) := by
  unfold Nat
  rw [otensor_zero_right', ocomp_zero_right, otensor_zero_left, ocomp_zero_left]

theorem nat_add (i : T.ι) {u v : List (Fin R.letters)} {f g : R.OMap u v} (hf : Q.Nat i f) (hg : Q.Nat i g) :
    Q.Nat i (f + g) := by
  unfold Nat at *
  rw [otensor_add_right, ocomp_add_right, hf, hg, otensor_add_left, ocomp_add_left]

theorem nat_smul (i : T.ι) (k : L.K) {u v : List (Fin R.letters)} {f : R.OMap u v} (hf : Q.Nat i f) :
    Q.Nat i (k • f) := by
  unfold Nat at *
  rw [otensor_smul_right, ocomp_smul_right, hf, otensor_smul_left, ocomp_smul_left]

end TestStrand

variable (W) in
/-- **The neutral maps passed by every test.** -/
def testNeutral (U V : List W.T) : Submodule L.K (R.OMap (W.wword U) (W.wword V)) where
  carrier := {f | W.NeutralMap f ∧ ∀ i, Q.Nat i f}
  add_mem' hf hg := ⟨neutralMap_add hf.1 hg.1, fun i => Q.nat_add i (hf.2 i) (hg.2 i)⟩
  zero_mem' := ⟨neutralMap_zero, fun i => Q.nat_zero i⟩
  smul_mem' k _ hf := ⟨neutralMap_smul k hf.1, fun i => Q.nat_smul i k (hf.2 i)⟩

variable (W) in
/-- **The calculus at `e` passed by the tests**: the cuts by `e` of the neutral maps passed by every test. -/
def testCutMaps (e : R.Reg → L.K) (U V : List W.T) : Submodule L.K (R.OMap (W.wword U) (W.wword V)) :=
  (testNeutral W Q U V).map (ocutLin e (W.wword U) (W.wword V))

variable {Q}

theorem testCutMaps_of_heq {e : R.Reg → L.K} {U₁ V₁ U₂ V₂ : List W.T} (h1 : U₁ = U₂) (h2 : V₁ = V₂)
    {g₁ : R.OMap (W.wword U₁) (W.wword V₁)} {g₂ : R.OMap (W.wword U₂) (W.wword V₂)} (h : HEq g₁ g₂)
    (hg : g₁ ∈ testCutMaps W Q e U₁ V₁) : g₂ ∈ testCutMaps W Q e U₂ V₂ := by
  subst h1 h2
  cases eq_of_heq h
  exact hg

/-- **The closed maps of the calculus**: a map of the empty word in the calculus at `e` is the cut by `e` of an
element of `𝒞`. -/
theorem closed_testCutMaps (hW : W.Laws) {e : R.Reg → L.K} {g : R.OMap (W.wword []) (W.wword [])}
    (hg : g ∈ testCutMaps W Q e [] []) :
    ∃ x, TestScalar W T x ∧ g = ocut R (R.prod e x) (oid laws []) := by
  obtain ⟨f, ⟨hfn, hft⟩, rfl⟩ := hg
  obtain ⟨x, hxS, hfx⟩ := scalar_of_neutral_nil hW (f := (f : R.OMap [] [])) hfn
  refine ⟨x, ⟨hxS, fun i => TestStrand.nat_closed i hxS.1 (hfx ▸ hft i)⟩, ?_⟩
  change ocut R e f = _
  rw [hfx]
  exact ocut_ocut laws e x (oid laws [])

section Bend

variable (hW : W.Laws) (hN : TestStrand.WholeNat Q W)
include hW hN

omit hW in
theorem nat_mulW (i : T.ι) (t : W.T) :
    Q.Nat i (ocast R (wword_pair t t).symm (wword_single t).symm (W.mul t)) :=
  TestStrand.nat_ocast i _ _ (hN.mul i t)

omit hW in
theorem nat_unitW (i : T.ι) (t : W.T) : Q.Nat i (ocast R (u' := W.wword []) rfl (wword_single t).symm (W.unit t)) :=
  TestStrand.nat_ocast i _ _ (hN.unit i t)

theorem nat_crossW (i : T.ι) (t t' : W.T) :
    Q.Nat i (ocast R (wword_pair t t').symm (wword_pair t' t).symm (W.cross t t')) :=
  TestStrand.nat_ocast i _ _ (TestStrand.nat_cross hW hN t t')

theorem cupWW_testNeutral (t : W.T) : cupWW (W := W) t ∈ testNeutral W Q [] [t, t] := by
  have hm := neutralMap_mul hW t
  refine ⟨neutralMap_ocomp hW (neutralMap_unit hW t) (neutralMap_oadj hW hm), fun i => ?_⟩
  exact TestStrand.nat_ocomp i (obimod_oadj laws hm.1) (obimod_ocast _ _ (hW.obimod_unit t))
    (TestStrand.nat_oadj i hm.1 (nat_mulW hN i t)) (nat_unitW hN i t)

/-- **The whole bend keeps the neutral maps passed by every test.** -/
theorem bendW_testNeutral (t : W.T) (V V' : List W.T) {g : R.OMap (W.wword (V ++ [t])) (W.wword V')}
    (hg : g ∈ testNeutral W Q (V ++ [t]) V') : bendW W t V V' g ∈ testNeutral W Q V (V' ++ [t]) := by
  have hc := cupWW_testNeutral hW hN t
  have hπ := neutralMap_projWord hW V
  have hπt := neutralMap_projWord hW [t]
  have hX0 := neutralMap_otensor hW hπ hc.1
  have hX : W.NeutralMap (U := V) (U' := (V ++ [t]) ++ [t]) (ocast R (by simp [wword]) (by simp [wword])
      (ocast R (W.wword_append V []).symm (W.wword_append V [t, t]).symm
        (otensor laws (W.projWord V) (cupWW t)))) :=
    neutralMap_of_heq (List.append_nil V) (by simp) (heq_ocast _ _ _).symm hX0
  have hF := neutralMap_otensor hW hg.1 hπt
  rw [bendW_eq hW t V V' hg.1]
  refine ⟨neutralMap_ocomp hW hX hF, fun i => ?_⟩
  exact TestStrand.nat_ocomp i hF.1 hX.1
    (TestStrand.nat_ocast i _ _ (TestStrand.nat_otensor i hg.1.1 (obimod_projWord hW [t]) (hg.2 i)
      (TestStrand.nat_projWord hW hN [t])))
    (TestStrand.nat_ocast i _ _ (TestStrand.nat_ocast i _ _ (TestStrand.nat_otensor i (obimod_projWord hW V)
      hc.1.1 (TestStrand.nat_projWord hW hN V) (hc.2 i))))

end Bend

/-! ### The calculus at `e` as a calculus at a cut of the neutral side -/

section Calculus

variable (hW : W.Laws) {e : R.Reg → L.K} (he : W.Scalar e) (hee : R.prod e e = e) (hes : R.star e = e)
include hW he hee

omit hW he hee in
theorem testCutMaps_of_testNeutral {U V : List W.T} {f : R.OMap (W.wword U) (W.wword V)}
    (hf : f ∈ testNeutral W Q U V) : ocut R e f ∈ testCutMaps W Q e U V := ⟨f, hf, rfl⟩

omit hW he in
theorem testCutMaps_cut {U V : List W.T} {g : R.OMap (W.wword U) (W.wword V)} (hg : g ∈ testCutMaps W Q e U V) :
    ocut R e g = g := by
  obtain ⟨f, -, rfl⟩ := hg
  change ocut R e (ocut R e f) = ocut R e f
  rw [ocut_ocut laws, hee]

omit hee in
theorem testCutMaps_neutral {U V : List W.T} {g : R.OMap (W.wword U) (W.wword V)} (hg : g ∈ testCutMaps W Q e U V) :
    W.NeutralMap g := by
  obtain ⟨f, hf, rfl⟩ := hg
  exact neutralMap_ocut hW he hf.1

theorem testCutMaps_ocomp {U V X : List W.T} {f : R.OMap (W.wword U) (W.wword V)} {g : R.OMap (W.wword V) (W.wword X)}
    (hf : f ∈ testCutMaps W Q e U V) (hg : g ∈ testCutMaps W Q e V X) : ocomp laws g f ∈ testCutMaps W Q e U X := by
  obtain ⟨f₀, hf₀, rfl⟩ := hf
  obtain ⟨g₀, hg₀, rfl⟩ := hg
  have hb := obimod_ocut he.1 hg₀.1.1
  refine ⟨ocomp laws g₀ f₀, ⟨neutralMap_ocomp hW hf₀.1 hg₀.1,
    fun i => TestStrand.nat_ocomp i hg₀.1.1 hf₀.1.1 (hg₀.2 i) (hf₀.2 i)⟩, ?_⟩
  change ocut R e (ocomp laws g₀ f₀) = ocomp laws (ocut R e g₀) (ocut R e f₀)
  rw [ocomp_ocut_right laws he.1 _ _ hb.1 hb.2.1, ocut_ocomp laws e (ocut R e g₀) f₀, ocut_ocut laws, hee,
    ocut_ocomp laws]

theorem testCutMaps_otensor {U V U' V' : List W.T} {f : R.OMap (W.wword U) (W.wword V)}
    {g : R.OMap (W.wword U') (W.wword V')} (hf : f ∈ testCutMaps W Q e U V) (hg : g ∈ testCutMaps W Q e U' V') :
    ocast R (W.wword_append U U').symm (W.wword_append V V').symm (otensor laws f g) ∈
      testCutMaps W Q e (U ++ U') (V ++ V') := by
  obtain ⟨f₀, hf₀, rfl⟩ := hf
  obtain ⟨g₀, hg₀, rfl⟩ := hg
  refine ⟨ocast R (W.wword_append U U').symm (W.wword_append V V').symm (otensor laws f₀ g₀),
    ⟨neutralMap_otensor hW hf₀.1 hg₀.1, fun i => TestStrand.nat_ocast i _ _
      (TestStrand.nat_otensor i hf₀.1.1 hg₀.1.1 (hf₀.2 i) (hg₀.2 i))⟩, ?_⟩
  change ocut R e (ocast R _ _ (otensor laws f₀ g₀)) = ocast R _ _ (otensor laws (ocut R e f₀) (ocut R e g₀))
  rw [ocut_ocast_eq, otensor_ocut_left laws he.1,
    otensor_ocut_right_of_proj hW he hf₀.1.1 (ocomp_projWord_of_neutral hW hf₀.1) _ hg₀.1.1.1, ocut_ocut laws, hee]

omit hee in
theorem testCutMaps_oadj (hes : R.star e = e) {U V : List W.T} {f : R.OMap (W.wword U) (W.wword V)}
    (hf : f ∈ testCutMaps W Q e U V) : oadj laws f ∈ testCutMaps W Q e V U := by
  obtain ⟨f₀, hf₀, rfl⟩ := hf
  refine ⟨oadj laws f₀, ⟨neutralMap_oadj hW hf₀.1, fun i => TestStrand.nat_oadj i hf₀.1.1 (hf₀.2 i)⟩, ?_⟩
  change ocut R e (oadj laws f₀) = oadj laws (ocut R e f₀)
  rw [oadj_ocut laws he.1 f₀ hf₀.1.1.2.1, hes]

end Calculus

/-! ### The calculus at `e` on the neutral side of the whole lifts -/

section Pieces

variable (hW : W.Laws) (hN : TestStrand.WholeNat Q W) (S : VerShared R laws) {rd₀ : R.PieceReaders S.base} (Ch : W.LocalCharts rd₀)
  (c₀ : R.Reg → L.K) {e : R.Reg → L.K} (he : W.Scalar e) (hee : R.prod e e = e) (hes : R.star e = e)
  (hsc : ∀ x, TestScalar W T x → ∃ k : L.K, R.prod e x = k • e)

include hW hN he in
theorem pieceBend_testMem (V : List (Fin S.pieces)) (b : Fin S.pieces) (V' : List (Fin S.pieces))
    {g : R.OMap (W.wword ((V ++ [b]).map Ch.ty)) (W.wword (V'.map Ch.ty))}
    (hg : g ∈ testCutMaps W Q e ((V ++ [b]).map Ch.ty) (V'.map Ch.ty)) :
    pieceBend S Ch V b V' g ∈ testCutMaps W Q e (V.map Ch.ty) ((V' ++ [b]).map Ch.ty) := by
  have hg' : ocast R (wword_map_append_single S Ch V b) rfl g ∈
      testCutMaps W Q e (V.map Ch.ty ++ [Ch.ty b]) (V'.map Ch.ty) :=
    testCutMaps_of_heq (by simp) rfl (heq_ocast _ _ _).symm hg
  obtain ⟨f, hf, hfg⟩ := hg'
  unfold pieceBend
  rw [← hfg]
  change ocast R rfl _ (bendW W (Ch.ty b) (V.map Ch.ty) (V'.map Ch.ty) (ocut R e f)) ∈ _
  rw [bendW_ocut _ _ _ he.1]
  exact testCutMaps_of_heq rfl (by simp) (heq_ocast _ _ _).symm
    (testCutMaps_of_testNeutral (bendW_testNeutral hW hN (Ch.ty b) (V.map Ch.ty) (V'.map Ch.ty) hf))

include hW he in
theorem pieceBend_testInjective (V : List (Fin S.pieces)) (b : Fin S.pieces) (V' : List (Fin S.pieces))
    {g : R.OMap (W.wword ((V ++ [b]).map Ch.ty)) (W.wword (V'.map Ch.ty))}
    (hg : g ∈ testCutMaps W Q e ((V ++ [b]).map Ch.ty) (V'.map Ch.ty)) (h0 : pieceBend S Ch V b V' g = 0) : g = 0 := by
  have hn : W.NeutralMap (ocast R (wword_map_append_single S Ch V b) rfl g) :=
    neutralMap_of_heq (by simp) rfl (heq_ocast _ _ _).symm (testCutMaps_neutral hW he hg)
  unfold pieceBend at h0
  exact ocast_eq_zero_of _ _ (bendW_injective hW (Ch.ty b) _ _ hn (ocast_eq_zero_of _ _ h0))

include hW he in
theorem testCutMaps_proj {U V : List W.T} {f : R.OMap (W.wword U) (W.wword V)} (hf : f ∈ testCutMaps W Q e U V) :
    ocomp laws (W.projWord V) (ocomp laws f (W.projWord U)) = f := by
  have hn := testCutMaps_neutral hW he hf
  rw [ocomp_projWord_of_neutral hW hn, projWord_ocomp_of_neutral hW hn]

include hW hN he hee hes hsc in
/-- **The calculus at a scalar `e` of the whole lifts passed by the tests**, on the neutral side of the whole lifts:
the cuts by `e` of the neutral maps passed by every test, when every element of `𝒞` is a number on `e`. -/
def testCutCalculus : CutCalculus (phaseAction S Ch c₀) e where
  maps U V := testCutMaps W Q e (U.map Ch.ty) (V.map Ch.ty)
  cut f hf := testCutMaps_cut hee hf
  proj f hf := testCutMaps_proj hW he hf
  bimodule f hf := (testCutMaps_neutral hW he hf).1
  id_mem U := testCutMaps_of_testNeutral ⟨neutralMap_projWord hW _, fun i => TestStrand.nat_projWord hW hN _⟩
  mul_mem a := testCutMaps_of_testNeutral ⟨neutralMap_mul hW (Ch.ty a),
    fun i => nat_mulW hN i (Ch.ty a)⟩
  unit_mem a := testCutMaps_of_testNeutral ⟨neutralMap_unit hW (Ch.ty a),
    fun i => nat_unitW hN i (Ch.ty a)⟩
  symm_mem a c := testCutMaps_of_testNeutral ⟨neutralMap_cross hW (Ch.ty a) (Ch.ty c),
    fun i => nat_crossW hW hN i (Ch.ty a) (Ch.ty c)⟩
  comp_mem f g hf hg := testCutMaps_ocomp hW he hee hf hg
  tensor_mem {U V U' V'} f g hf hg :=
    testCutMaps_of_heq (List.map_append ..).symm (List.map_append ..).symm
      ((heq_ocast _ _ _).trans (heq_ocast _ _ _).symm) (testCutMaps_otensor hW he hee hf hg)
  adj_mem f hf := testCutMaps_oadj hW he hes hf
  scalar g hg := by
    obtain ⟨x, hxL, hgx⟩ := closed_testCutMaps hW hg
    obtain ⟨k, hk⟩ := hsc x hxL
    refine ⟨k, ?_⟩
    rw [hgx, hk, ocut_smul_left]
    rfl
  projWord_nil := rfl
  bend V b V' g := pieceBend S Ch V b V' g
  bend_zero V b V' := pieceBend_zero S Ch V b V'
  bend_mem {V b V'} g hg := pieceBend_testMem hW hN S Ch he V b V' hg
  bend_injective {V b V'} g hg h0 := pieceBend_testInjective hW S Ch he V b V' hg h0
  bend_ocut {V b V'} z hz g := pieceBend_ocut S Ch V b V' hz g

end Pieces

/-! ### The member of an atom below a cut descends to the cut -/

section Descent

variable (hW : W.Laws) {e : R.Reg → L.K} (he : W.Scalar e)
include hW he

theorem testCutMaps_ocut_tensor {z : R.Reg → L.K} (hz : W.Scalar z) (hzz : R.prod z z = z) {U V U' V' : List W.T}
    {f : R.OMap (W.wword U) (W.wword V)} {g : R.OMap (W.wword U') (W.wword V')} (hf : f ∈ testCutMaps W Q e U V)
    (hg : g ∈ testCutMaps W Q e U' V') :
    ocut R z (otensor laws f g) = otensor laws (ocut R z f) (ocut R z g) := by
  have hn := testCutMaps_neutral hW he hf
  have hng := testCutMaps_neutral hW he hg
  rw [otensor_ocut_left laws hz.1, otensor_ocut_right_of_proj hW hz hn.1 (ocomp_projWord_of_neutral hW hn) _
    hng.1.1, ocut_ocut laws, hzz]

end Descent

section Member

variable (hW : W.Laws) (hN : TestStrand.WholeNat Q W) (S : VerShared R laws) {rd₀ : R.PieceReaders S.base}
  (Ch : W.LocalCharts rd₀) (c₀ : R.Reg → L.K) {e : R.Reg → L.K} (he : W.Scalar e) (hee : R.prod e e = e)
  (hes : R.star e = e) (hsc : ∀ x, TestScalar W T x → ∃ k : L.K, R.prod e x = k • e)
  (hec : R.prod e c₀ = e) (hsplit : W.Split) (a : W.Atom) (ha : R.prod a.1 c₀ = a.1)
  (ρ : W.AtomReading Ch.ty S.spin S.parity a) (hρ : ρ.Laws) (hae : R.prod a.1 e = a.1)

include hae hec in
/-- **The member at an atom below the cut descends to the calculus at the cut passed by the tests.** -/
theorem testCutDescent :
    CutDescent (atomMember S Ch c₀ hW hsplit a ha ρ hρ) (testCutCalculus hW hN S Ch c₀ he hee hes hsc) where
  comp_le := hae
  e_central := he.1
  e_idem := hee
  e_star := hes
  e_corner := hec
  maps_to {U V} f hf := by
    have hn := testCutMaps_neutral hW he hf
    exact ⟨neutralMap_ocut hW a.2.1 hn,
      (ocut_ocut laws a.1 a.1 f).trans (congrArg (fun z => ocut R z f) a.2.2.2.1)⟩
  tensor {U V U' V'} f g hf hg := by
    exact (ocut_ocast_eq _ _ _ _).trans
      (congrArg (ocast R _ _) (testCutMaps_ocut_tensor hW he a.2.1 a.2.2.2.1 hf hg))

end Member

section Printed

variable (hW : W.Laws) (hN : TestStrand.WholeNat Q W) (hmin : ∀ a, R.IsAtomIdem a → R.MinimalCentral a)
  (S : VerShared R laws) {rd₀ : R.PieceReaders S.base} (Ch : W.LocalCharts rd₀) (c₀ : R.Reg → L.K)
  {e : R.Reg → L.K} (he : IsPrintedCut W T e)

/-- **The calculus at a cut passed by the tests.** -/
def printedTestCutCalculus : CutCalculus (phaseAction S Ch c₀) e :=
  testCutCalculus hW hN S Ch c₀ he.1.1 he.2.2.1 he.2.1 fun _ hx => printedCut_split hW hmin he hx

variable (hec : R.prod e c₀ = e) (hsplit : W.Split) (a : W.Atom) (ha : R.prod a.1 c₀ = a.1)
  (ρ : W.AtomReading Ch.ty S.spin S.parity a) (hρ : ρ.Laws) (hae : R.prod a.1 e = a.1)

include hec hae in
theorem printedTestCutDescent :
    CutDescent (atomMember S Ch c₀ hW hsplit a ha ρ hρ) (printedTestCutCalculus hW hN hmin S Ch c₀ he) :=
  testCutDescent hW hN S Ch c₀ he.1.1 he.2.2.1 he.2.1 _ hec hsplit a ha ρ hρ hae

/-- **The member at a cut** (step "Cuts and matrices"): its component is the cut, its maps the calculus at the cut
passed by the tests, its matrices those of the member of an atom below it. -/
def printedTestCutMember : PhaseComp (phaseAction S Ch c₀) :=
  PhaseComp.toCut (atomMember S Ch c₀ hW hsplit a ha ρ hρ) (printedTestCutCalculus hW hN hmin S Ch c₀ he)
    (printedTestCutDescent hW hN hmin S Ch c₀ he hec hsplit a ha ρ hρ hae)

end Printed

end SymPlGH.Paper.Section15Steps
