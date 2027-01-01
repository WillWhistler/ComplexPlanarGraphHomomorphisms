module

public import SymPlGH.Paper.Section15CutsTestCalculus
public import SymPlGH.Paper.Section15CutsRealizationDescent

/-!
# Section 15.12: the densities at a cut, read through the calculus passed by the tests

At a cut `e`, the compressed density `D` of a tree state (or of a cap system) is a bimodule endomorphism of its path,
cut by `e`, compressed by the readers, passed by every whole type and by every test. Its bend `bend_U D` is then a
neutral state passed by every test, and its cut by `e` lies in the calculus at `e` passed by the tests and acts as `D`
(`exists_testCut_state`). Cut by an atom `a ≤ e` it is the bend of the density at `a`, so it is the state of the
member at `a` acting as that density, or zero when the path dies from `a` (`ocut_atom_testCut_state`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum
  SymPlGH.Evaluation.Odd.Record.RecordDatum.WholeLifts
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}
  {T : LiftTests R laws} {Q : TestStrand T}

section State

variable (hW : W.Laws) (hN : TestStrand.WholeNat Q W) {S : VerShared R laws} {rd₀ : R.PieceReaders S.base}
  {Ch : W.LocalCharts rd₀} (hC : Ch.Laws) (hRdL : W.ReaderLaws rd₀) (hrb : ∀ a, R.OBimod laws (rd₀ a))
  (snake : R.Snake) (hch : ∀ i a, Q.Nat i (Ch.chart a)) {e : R.Reg → L.K} (he : W.Scalar e)

include hW hN hC hRdL hrb snake hch he in
/-- **The cut of the bend of a density passed by the whole types and the tests is in the calculus at the cut and acts
as the density.** -/
theorem exists_testCut_state (U : List (Fin S.pieces)) {B : R.OMap (U.map S.base) (U.map S.base)}
    (hB : R.OBimod laws B) (hBe : ocut R e B = B)
    (hRd : ocomp laws (readerWord laws rd₀ U) (ocomp laws B (readerWord laws rd₀ U)) = B)
    (hP : ∀ t, W.PassesMap t B) (hNat : ∀ i, Q.Nat i B) :
    ocut R e (W.bend Ch U B) ∈ testCutMaps W Q e [] (U.map Ch.ty) ∧
      W.act Ch U (ocut R e (W.bend Ch U B)) = B := by
  refine ⟨⟨W.bend Ch U B, ⟨neutralMap_bend hW hC U hB hP, fun i =>
    TestStrand.nat_bend hW hN hC (hch i) U hB (hNat i)⟩, rfl⟩, ?_⟩
  rw [act_bend_ocut hW hC hRdL hrb snake U he.1 hB hRd, hBe]

variable (hri : ∀ a, ocomp laws (rd₀ a) (rd₀ a) = rd₀ a)
  (hlsupp : ∀ (a : Fin S.pieces) (e : W.Atom), W.reach rd₀ a e ≠ none → R.prod e.1 (Ch.leftSupp a) = e.1)
  (hreach : ∀ (a : Fin S.pieces) (e : W.Atom), ocut R e.1 (rd₀ a) ≠ 0 → W.reach rd₀ a e ≠ none)

include hW hC hrb snake hri hlsupp hreach in
/-- **Cut by an atom, the bend of a density acting as the density at the atom is the state of the atom, or zero.** -/
theorem ocut_atom_bend (U : List (Fin S.pieces)) (a : W.Atom) {B : R.OMap (U.map S.base) (U.map S.base)}
    {y : R.OMap [] (W.wword (U.map Ch.ty))} (hy : W.NeutralAt a (U := []) y)
    (hact : W.act Ch U y = ocut R a.1 B) :
    ocut R a.1 (W.bend Ch U B) = y ∨ ocut R a.1 (W.bend Ch U B) = 0 := by
  have e1 : ocut R a.1 (W.bend Ch U B) = ocut R a.1 (W.bend Ch U (W.act Ch U y)) := by
    rw [hact, bend_ocut hW hC U a.2.1.1, ocut_ocut laws, a.2.2.2.1]
  rcases h : W.trm rd₀ a U with _ | k
  · exact Or.inr (e1.trans (bend_act_dead hW hC hrb snake hri hreach U h hy.1))
  · exact Or.inl (e1.trans ((bend_act_live hW hC hrb snake hri hlsupp U h hy.1).trans hy.2))

end State

/-- The cut by a central idempotent of a composite of bimodule maps is the composite of the cuts. -/
theorem ocut_ocomp_both {z : R.Reg → L.K} (hz : R.IsCentral z) (hzz : R.prod z z = z) {u v w : List (Fin R.letters)}
    {g : R.OMap v w} {f : R.OMap u v} (hg : R.OBimod laws g) :
    ocut R z (ocomp laws g f) = ocomp laws (ocut R z g) (ocut R z f) := by
  have hb := obimod_ocut hz hg
  rw [ocomp_ocut_right laws hz _ _ hb.1 hb.2.1, ocut_ocomp laws z (ocut R z g) f, ocut_ocut laws, hzz, ocut_ocomp laws]

/-- **The compressed density at `e`, cut by `a ≤ e`, is the compressed density at `a`.** -/
theorem ocut_density_cut {a e : R.Reg → L.K} (ha : R.IsCentral a) (haa : R.prod a a = a) (hec : R.IsCentral e)
    (hae : R.prod a e = a)
    {u : List (Fin R.letters)} {P X : R.OMap u u} (hP : R.OBimod laws P) (hX : R.OBimod laws X) :
    ocut R a (ocomp laws (ocut R e P) (ocomp laws (ocut R e X) (ocut R e P))) =
      ocomp laws (ocut R a P) (ocomp laws (ocut R a X) (ocut R a P)) := by
  have he : ∀ Y : R.OMap u u, ocut R a (ocut R e Y) = ocut R a Y := fun Y => by rw [ocut_ocut laws, hae]
  rw [ocut_ocomp_both ha haa (obimod_ocut hec hP), ocut_ocomp_both ha haa (obimod_ocut hec hX), he, he]

/-- **The compressed density at `e` is cut by `e`.** -/
theorem ocut_density_self {e : R.Reg → L.K} (hee : R.prod e e = e) {u : List (Fin R.letters)} (P X : R.OMap u u) :
    ocut R e (ocomp laws (ocut R e P) (ocomp laws (ocut R e X) (ocut R e P))) =
      ocomp laws (ocut R e P) (ocomp laws (ocut R e X) (ocut R e P)) := by
  rw [ocut_ocomp laws, ocut_ocut laws, hee]

theorem obimod_readerWord_shared {S : VerShared R laws} (hSr : ∀ b, R.OBimod laws (S.reader b)) :
    ∀ U : List (Fin S.pieces), R.OBimod laws (readerWord laws S.reader U)
  | [] => obimod_oid laws []
  | b :: U => obimod_otensor (hSr b) (obimod_readerWord_shared hSr U)

/-! ### The densities at a cut -/

section Densities

variable (hW : W.Laws) (hN : TestStrand.WholeNat Q W) (S : VerShared R laws) {rd₀ : R.PieceReaders S.base}
  (Ch : W.LocalCharts rd₀) (c₀ : R.Reg → L.K) {e : R.Reg → L.K} (he : W.Scalar e) (hee : R.prod e e = e)
  (hes : R.star e = e) (hsc : ∀ x, TestScalar W T x → ∃ k : L.K, R.prod e x = k • e)
  (hec : R.prod e c₀ = e) (hsplit : W.Split) (a : W.Atom) (ha : R.prod a.1 c₀ = a.1)
  (ρ : W.AtomReading Ch.ty S.spin S.parity a) (hρ : ρ.Laws) (hae : R.prod a.1 e = a.1)
  (hC : Ch.Laws) (hRdL : W.ReaderLaws rd₀) (hrb : ∀ b, R.OBimod laws (rd₀ b)) (snake : R.Snake)
  (hch : ∀ i b, Q.Nat i (Ch.chart b)) (hri : ∀ b, ocomp laws (rd₀ b) (rd₀ b) = rd₀ b)
  (hlsupp : ∀ (b : Fin S.pieces) (e : W.Atom), W.reach rd₀ b e ≠ none → R.prod e.1 (Ch.leftSupp b) = e.1)
  (hreach : ∀ (b : Fin S.pieces) (e : W.Atom), ocut R e.1 (rd₀ b) ≠ 0 → W.reach rd₀ b e ≠ none)
  (hSr : ∀ b, R.OBimod laws (S.reader b))
  {P : PhaseRecipe R laws} {E : TreeEncoding P} (Rl : (atomMember S Ch c₀ hW hsplit a ha ρ hρ).Realizes P E)

include hC hRdL hrb snake hch hri hlsupp hreach hSr in
/-- **The densities at a cut come from the calculus at the cut passed by the tests**: when the compressed densities
at the cut of the tree states and cap systems of the inputs are compressed by the readers of the charts and passed by
every whole type and every test, they are the actions of the cuts of their bends, which cut by the atom are realized
states of the member at the atom read as multiples of the product densities, or zero. -/
theorem testCutDensities
    (htree : ∀ (x : ShapedInput R) (hx : Rl.inputs x),
      let t := ocast R rfl (Rl.pieceWord_base x (Rl.inputs_dom x hx)).symm
        (Evaluation.Odd.Record.termOf R laws x.tree x.treeLabels)
      let B := (PhaseComp.toCut (atomMember S Ch c₀ hW hsplit a ha ρ hρ) (testCutCalculus hW hN S Ch c₀ he hee hes hsc)
        (testCutDescent hW hN S Ch c₀ he hee hes hsc hec hsplit a ha ρ hρ hae)).stateDensity (Rl.pieceWord x) t
      R.OBimod laws (ocomp laws t (oadj laws t)) ∧
        ocomp laws (readerWord laws rd₀ (Rl.pieceWord x)) (ocomp laws B (readerWord laws rd₀ (Rl.pieceWord x))) = B ∧
        (∀ s, W.PassesMap s B) ∧ ∀ i, Q.Nat i B)
    (hcap : ∀ (x : ShapedInput R) (hx : Rl.inputs x),
      let c := ocast R (Rl.pieceWord_base x (Rl.inputs_dom x hx)).symm rfl
        (Evaluation.Odd.Record.termOf R laws x.caps x.capLabels)
      let B := (PhaseComp.toCut (atomMember S Ch c₀ hW hsplit a ha ρ hρ) (testCutCalculus hW hN S Ch c₀ he hee hes hsc)
        (testCutDescent hW hN S Ch c₀ he hee hes hsc hec hsplit a ha ρ hρ hae)).costateDensity (Rl.pieceWord x) c
      R.OBimod laws (ocomp laws (oadj laws c) c) ∧
        ocomp laws (readerWord laws rd₀ (Rl.pieceWord x)) (ocomp laws B (readerWord laws rd₀ (Rl.pieceWord x))) = B ∧
        (∀ s, W.PassesMap s B) ∧ ∀ i, Q.Nat i B) :
    CutDensities (testCutDescent hW hN S Ch c₀ he hee hes hsc hec hsplit a ha ρ hρ hae) Rl where
  tree x hx := by
    obtain ⟨hX, hRd, hP, hNat⟩ := htree x hx
    have hRW := obimod_readerWord_shared hSr (Rl.pieceWord x)
    have hB := obimod_ocomp (obimod_ocut he.1 hRW) (obimod_ocomp (obimod_ocut he.1 hX) (obimod_ocut he.1 hRW))
    obtain ⟨hmem, hact⟩ := exists_testCut_state hW hN hC hRdL hrb snake hch he (Rl.pieceWord x) hB
      (ocut_density_self hee _ _) hRd hP hNat
    obtain ⟨ya, hyd, hya, c, -, hom⟩ := Rl.tree_spans x hx
    have hyN : W.NeutralAt a (U := []) ya := Rl.realization.dom_le _ _ hyd
    have hacta := hya.trans (ocut_density_cut a.2.1.1 a.2.2.2.1 he.1 hae hRW hX).symm
    refine ⟨_, hmem, hact, ?_⟩
    have e1 : ∀ Z : R.OMap [] (W.wword ((Rl.pieceWord x).map Ch.ty)), ocut R a.1 (ocut R e Z) = ocut R a.1 Z :=
      fun Z => by rw [ocut_ocut laws, hae]
    rcases ocut_atom_bend hW hC hrb snake hri hlsupp hreach (Rl.pieceWord x) a hyN hacta with h | h
    · refine ⟨?_, c, ?_⟩
      · exact ((e1 _).trans h) ▸ hyd
      · rw [show ocut R (atomMember S Ch c₀ hW hsplit a ha ρ hρ).comp _ = ya from (e1 _).trans h]
        exact hom
    · refine ⟨?_, 0, ?_⟩
      · exact ((e1 _).trans h) ▸ Submodule.zero_mem _
      · refine (congrArg (Rl.realization.omega' [] (Rl.pieceWord x)) ((e1 _).trans h)).trans ?_
        exact (LinearMap.map_zero _).trans (zero_smul _ _).symm
  cap x hx := by
    obtain ⟨hX, hRd, hP, hNat⟩ := hcap x hx
    have hRW := obimod_readerWord_shared hSr (Rl.pieceWord x)
    have hB := obimod_ocomp (obimod_ocut he.1 hRW) (obimod_ocomp (obimod_ocut he.1 hX) (obimod_ocut he.1 hRW))
    obtain ⟨hmem, hact⟩ := exists_testCut_state hW hN hC hRdL hrb snake hch he (Rl.pieceWord x) hB
      (ocut_density_self hee _ _) hRd hP hNat
    obtain ⟨ya, hyd, hya, c, -, hom⟩ := Rl.cap_spans x hx
    have hyN : W.NeutralAt a (U := []) ya := Rl.realization.dom_le _ _ hyd
    have hacta := hya.trans (ocut_density_cut a.2.1.1 a.2.2.2.1 he.1 hae hRW hX).symm
    refine ⟨_, hmem, hact, ?_⟩
    have e1 : ∀ Z : R.OMap [] (W.wword ((Rl.pieceWord x).map Ch.ty)), ocut R a.1 (ocut R e Z) = ocut R a.1 Z :=
      fun Z => by rw [ocut_ocut laws, hae]
    rcases ocut_atom_bend hW hC hrb snake hri hlsupp hreach (Rl.pieceWord x) a hyN hacta with h | h
    · refine ⟨?_, c, ?_⟩
      · exact ((e1 _).trans h) ▸ hyd
      · rw [show ocut R (atomMember S Ch c₀ hW hsplit a ha ρ hρ).comp _ = ya from (e1 _).trans h]
        exact hom
    · refine ⟨?_, 0, ?_⟩
      · exact ((e1 _).trans h) ▸ Submodule.zero_mem _
      · refine (congrArg (Rl.realization.omega' [] (Rl.pieceWord x)) ((e1 _).trans h)).trans ?_
        exact (LinearMap.map_zero _).trans (zero_smul _ _).symm

end Densities

end SymPlGH.Paper.Section15Steps
