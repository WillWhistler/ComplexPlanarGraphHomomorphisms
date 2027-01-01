module

public import SymPlGH.Paper.Section15CutsPrintedEntryForm
public import SymPlGH.Paper.Section15EntryFormAtCut

/-!
# Theorem 15.20 at the cuts of `𝒞`, at a corner passing the readers

At a corner `K` passing the readers of the shared data (the corner of the route, with its charts of the cut readers,
their laws and the reach), a cut `e` of `𝒞` below the corner and an atom `a ≤ e`, the laws of the readers that the
descent of the densities uses are those of the corner: the cut readers are bimodule maps, idempotent, passed by every
whole type, the left supports contain the reached atoms; the readers of the shared data cut by `e` are the cut readers
cut by `e` (`ocut_readerWord_corner`), and the readers of the charts absorb the compressed densities at `e`
(`readerWord_absorb_density`).

* `cut_le_corner`: **a cut of `𝒞` meeting a corner in `𝒞` in an atom lies below it** (minimality).
* `printedCornerDensities`: the densities at the cut from the calculus at the cut passed by the tests, when the tests
  pass the cut readers, the charts, and the densities of the states and cap systems, and the whole types pass the
  densities.
* `entryForm_printedCorner`: **the form of one entry at the cut** through the realization at the cut.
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

/-- **A cut of `𝒞` meeting an element of `𝒞` that is a self-adjoint idempotent in an atom lies below it.** -/
theorem cut_le_corner {e c : R.Reg → L.K} (he : IsPrintedCut W T e) (hc : TestScalar W T c) (hcs : R.star c = c)
    (hcc : R.prod c c = c) (a : W.Atom) (hae : R.prod a.1 e = a.1) (hac : R.prod a.1 c = a.1) :
    R.prod e c = e := by
  have hz : TestScalar W T (R.prod e c) := testScalar_prod he.1 hc
  have hec : R.IsCentral e := he.1.1.1
  have hcC : R.IsCentral c := hc.1.1
  have hzs : R.star (R.prod e c) = R.prod e c := by
    rw [star_prod laws, he.2.1, hcs, prod_comm_of_central hcC]
  have hzz : R.prod (R.prod e c) (R.prod e c) = R.prod e c := by
    rw [R.prod_assoc laws, ← R.prod_assoc laws c, prod_comm_of_central hcC e, R.prod_assoc laws e, hcc,
      ← R.prod_assoc laws, he.2.2.1]
  have h1 : R.prod e (R.prod e c) = R.prod e c := by rw [← R.prod_assoc laws, he.2.2.1]
  rcases he.2.2.2.2 _ hz hzs hzz h1 with h | h
  · exfalso
    have : R.prod a.1 (R.prod e c) = a.1 := by rw [← R.prod_assoc laws, hae, hac]
    rw [h, prod_zero_right'] at this
    exact a.2.2.2.2.1 this.symm
  · exact h

section Corner

variable {S : VerShared R laws} (K : W.PassingCorner S) {e : R.Reg → L.K}

/-- The readers of the shared data cut by a central element below the corner are the cut readers cut by it. -/
theorem ocut_readerWord_corner (hec : R.prod e K.c = e) (U : List (Fin S.pieces)) :
    ocut R e (readerWord laws S.reader U) = ocut R e (readerWord laws K.rd U) := by
  have hrd : K.rd = cutReaders R K.c S.reader := funext K.hrd
  rw [hrd, ocut_readerWord_cutReaders K.hc K.hci S.obimod_reader K.hpass hec U]

/-- **The readers of the charts absorb a compressed density at a central element below the corner.** -/
theorem readerWord_absorb_density (hec : R.prod e K.c = e) (hee : R.IsCentral e) (U : List (Fin S.pieces))
    (X : R.OMap (U.map S.base) (U.map S.base)) :
    ocomp laws (readerWord laws K.rd U) (ocomp laws (ocomp laws (ocut R e (readerWord laws S.reader U))
      (ocomp laws (ocut R e X) (ocut R e (readerWord laws S.reader U)))) (readerWord laws K.rd U)) =
    ocomp laws (ocut R e (readerWord laws S.reader U)) (ocomp laws (ocut R e X) (ocut R e (readerWord laws S.reader U))) := by
  have hb := obimod_readerWord_of laws (PassingCorner.obimod_rd K) U
  have hi := readerWord_idem_of laws (PassingCorner.obimod_rd K) (EntryForm.PassingCorner.rd_idem K) U
  rw [ocut_readerWord_corner K hec U]
  have eL : ocomp laws (readerWord laws K.rd U) (ocut R e (readerWord laws K.rd U)) = ocut R e (readerWord laws K.rd U) := by
    rw [ocomp_ocut_right laws hee _ _ hb.1 hb.2.1, hi]
  have eR : ocomp laws (ocut R e (readerWord laws K.rd U)) (readerWord laws K.rd U) = ocut R e (readerWord laws K.rd U) := by
    rw [← ocut_ocomp, hi]
  rw [ocomp_assoc, ocomp_assoc, eL, ← ocomp_assoc, ← ocomp_assoc, eR]

end Corner

section Readers

variable {S : VerShared R laws} {rd : R.PieceReaders S.base} (hrb : ∀ b, R.OBimod laws (rd b))
include hrb

theorem readerWordRd_nat (i : T.ι) (hn : ∀ b, Q.Nat i (rd b)) :
    ∀ U : List (Fin S.pieces), Q.Nat i (readerWord laws rd U)
  | [] => TestStrand.nat_oid i []
  | b :: U => TestStrand.nat_otensor i (hrb b) (obimod_readerWord_of laws hrb U) (hn b) (readerWordRd_nat i hn U)

theorem densityRd_nat (i : T.ι) (hn : ∀ b, Q.Nat i (rd b)) {e : R.Reg → L.K} (hec : R.IsCentral e)
    (heP : ocut R e (T.proj i) = rcut laws e (T.proj i)) (U : List (Fin S.pieces))
    {X : R.OMap (U.map S.base) (U.map S.base)} (hX : R.OBimod laws X) (pX : Q.Nat i X) :
    Q.Nat i (ocomp laws (ocut R e (readerWord laws rd U)) (ocomp laws (ocut R e X)
      (ocut R e (readerWord laws rd U)))) := by
  have hRW := obimod_readerWord_of laws hrb U
  have pR := TestStrand.nat_ocut i hec heP hRW.1 (readerWordRd_nat hrb i hn U)
  exact TestStrand.nat_ocomp i (obimod_ocut hec hRW) (obimod_ocomp (obimod_ocut hec hX) (obimod_ocut hec hRW)) pR
    (TestStrand.nat_ocomp i (obimod_ocut hec hX) (obimod_ocut hec hRW) (TestStrand.nat_ocut i hec heP hX.1 pX) pR)

variable (hW : W.Laws)
include hW

theorem readerWordRd_passes (s : W.T) (hp : ∀ b, W.PassesMap s (rd b)) :
    ∀ U : List (Fin S.pieces), W.PassesMap s (readerWord laws rd U)
  | [] => passes_oid hW s []
  | b :: U => passes_otensor hW (hrb b) (obimod_readerWord_of laws hrb U) (hp b) (readerWordRd_passes s hp U)

theorem densityRd_passes (s : W.T) (hp : ∀ b, W.PassesMap s (rd b)) {e : R.Reg → L.K} (he : W.Scalar e)
    (U : List (Fin S.pieces)) {X : R.OMap (U.map S.base) (U.map S.base)} (hX : R.OBimod laws X)
    (pX : W.PassesMap s X) :
    W.PassesMap s (ocomp laws (ocut R e (readerWord laws rd U)) (ocomp laws (ocut R e X)
      (ocut R e (readerWord laws rd U)))) := by
  have hRW := obimod_readerWord_of laws hrb U
  have pRW : W.PassesMap s (readerWord laws rd U) := readerWordRd_passes hrb hW s hp U
  have pR := passes_ocut_scalar hW he hRW.1 pRW
  exact passes_ocomp hW (obimod_ocut he.1 hRW) (obimod_ocomp (obimod_ocut he.1 hX) (obimod_ocut he.1 hRW)) pR
    (passes_ocomp hW (obimod_ocut he.1 hX) (obimod_ocut he.1 hRW) (passes_ocut_scalar hW he hX.1 pX) pR)

end Readers

section Printed

variable (hW : W.Laws) (hN : TestStrand.WholeNat Q W) (hmin : ∀ a, R.IsAtomIdem a → R.MinimalCentral a)
  {S : VerShared R laws} (K : W.PassingCorner S) (snake : R.Snake)
  {e : R.Reg → L.K} (he : IsPrintedCut W T e) (hec : R.prod e K.c = e) (hsplit : W.Split) (a : W.Atom)
  (ha : R.prod a.1 K.c = a.1) (ρ : W.AtomReading K.Ch.ty S.spin S.parity a) (hρ : ρ.Laws) (hae : R.prod a.1 e = a.1)
  (hch : ∀ i b, Q.Nat i (K.Ch.chart b)) (hKn : ∀ i b, Q.Nat i (K.rd b))
  {P : PhaseRecipe R laws} {E : TreeEncoding P} (Rl : (atomMember S K.Ch K.c hW hsplit a ha ρ hρ).Realizes P E)

include snake hch hKn in
/-- **The densities at a cut of `𝒞` below a corner come from the calculus at the cut passed by the tests**, when the
tests pass the cut readers and the charts of the corner and the densities of the states and cap systems of the
inputs, and the whole types pass those densities. -/
theorem printedCornerDensities
    (htree : ∀ (x : ShapedInput R) (hx : Rl.inputs x),
      let t := ocast R rfl (Rl.pieceWord_base x (Rl.inputs_dom x hx)).symm
        (Evaluation.Odd.Record.termOf R laws x.tree x.treeLabels)
      R.OBimod laws (ocomp laws t (oadj laws t)) ∧ (∀ s, W.PassesMap s (ocomp laws t (oadj laws t))) ∧
        ∀ i, Q.Nat i (ocomp laws t (oadj laws t)))
    (hcap : ∀ (x : ShapedInput R) (hx : Rl.inputs x),
      let c := ocast R (Rl.pieceWord_base x (Rl.inputs_dom x hx)).symm rfl
        (Evaluation.Odd.Record.termOf R laws x.caps x.capLabels)
      R.OBimod laws (ocomp laws (oadj laws c) c) ∧ (∀ s, W.PassesMap s (ocomp laws (oadj laws c) c)) ∧
        ∀ i, Q.Nat i (ocomp laws (oadj laws c) c)) :
    CutDensities (printedTestCutDescent hW hN hmin S K.Ch K.c he hec hsplit a ha ρ hρ hae) Rl := by
  have hrb := K.obimod_rd
  have hlsupp : ∀ (b : Fin S.pieces) (e : W.Atom), W.reach K.rd b e ≠ none → R.prod e.1 (K.Ch.leftSupp b) = e.1 :=
    fun b e h => prod_leftSupp_of_reach_ne hW K.hCh snake K.hR hrb b e h
  have hfacts : ∀ (U : List (Fin S.pieces)) (X : R.OMap (U.map S.base) (U.map S.base)), R.OBimod laws X →
      (∀ s, W.PassesMap s X) → (∀ i, Q.Nat i X) →
      let B := ocomp laws (ocut R e (readerWord laws S.reader U)) (ocomp laws (ocut R e X)
        (ocut R e (readerWord laws S.reader U)))
      ocomp laws (readerWord laws K.rd U) (ocomp laws B (readerWord laws K.rd U)) = B ∧
        (∀ s, W.PassesMap s B) ∧ ∀ i, Q.Nat i B := by
    intro U X hX hP hNt
    refine ⟨readerWord_absorb_density K hec he.1.1.1 U X, ?_, ?_⟩
    · intro s
      rw [ocut_readerWord_corner K hec U]
      exact densityRd_passes hrb hW s (fun b => passes_reader hW K.hR s b) he.1.1 U hX (hP s)
    · intro i
      rw [ocut_readerWord_corner K hec U]
      exact densityRd_nat hrb i (hKn i) he.1.1.1 (he.1.2 i) U hX (hNt i)
  exact testCutDensities hW hN S K.Ch K.c he.1.1 he.2.2.1 he.2.1 (fun _ hx => printedCut_split hW hmin he hx) hec
    hsplit a ha ρ hρ hae K.hCh K.hR hrb snake hch (EntryForm.PassingCorner.rd_idem K) hlsupp K.hreach
    S.obimod_reader Rl
    (fun x hx => by
      obtain ⟨hX, hP, hNt⟩ := htree x hx
      obtain ⟨h1, h2, h3⟩ := hfacts _ _ hX hP hNt
      exact ⟨hX, h1, h2, h3⟩)
    (fun x hx => by
      obtain ⟨hX, hP, hNt⟩ := hcap x hx
      obtain ⟨h1, h2, h3⟩ := hfacts _ _ hX hP hNt
      exact ⟨hX, h1, h2, h3⟩)

end Printed

end SymPlGH.Paper.Section15Steps
