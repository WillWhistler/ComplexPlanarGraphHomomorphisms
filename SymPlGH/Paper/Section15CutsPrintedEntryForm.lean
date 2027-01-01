module

public import SymPlGH.Paper.Section15CutsTestDensities
public import SymPlGH.Paper.Section15EntryForm
public import SymPlGH.Evaluation.Odd.Record.Bent.BentNeutralCut

/-!
# Theorem 15.20 at the cuts of `𝒞`: the form of one entry at every cut under `h`

For a cut `e` of the algebra `𝒞` (a minimal projection, `IsPrintedCut`) and an atom `a` of the scalars of the whole
lifts below it, the member at `a` descends to the member at `e` (`printedTestCutMember`), with the matrices at `e`
those at `a` of the cuts by `a`. Its realization of the phase data (`PhaseComp.Realizes.toCut`) reads the densities
of the inputs at `e` through the calculus at `e` passed by the tests, and every input of the realization at `a` has
the form of one entry at `e` (`entryForm_printedCut`).

* `density_passes`, `density_nat`: the compressed density at `e` of a state passed by the whole types and by the
  tests, with readers passed by them, is passed by them.
* `entryForm_printedCut`: **the form of one entry at a cut of `𝒞`** (Theorem 15.20, "for every cut `e` under `h`").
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

section Facts

variable {S : VerShared R laws} (hSr : ∀ b, R.OBimod laws (S.reader b))
include hSr

theorem readerWord_nat (i : T.ι) (hn : ∀ b, Q.Nat i (S.reader b)) :
    ∀ U : List (Fin S.pieces), Q.Nat i (readerWord laws S.reader U)
  | [] => TestStrand.nat_oid i []
  | b :: U => TestStrand.nat_otensor i (hSr b) (obimod_readerWord_shared hSr U) (hn b) (readerWord_nat i hn U)

variable (hW : W.Laws)
include hW

theorem readerWord_passes (s : W.T) (hp : ∀ b, W.PassesMap s (S.reader b)) :
    ∀ U : List (Fin S.pieces), W.PassesMap s (readerWord laws S.reader U)
  | [] => passes_oid hW s []
  | b :: U => passes_otensor hW (hSr b) (obimod_readerWord_shared hSr U) (hp b) (readerWord_passes s hp U)

omit hW in
/-- **The compressed density at a cut is passed by a test** passing the readers and the state, the cut lying in `𝒞`. -/
theorem density_nat (i : T.ι) (hn : ∀ b, Q.Nat i (S.reader b)) {e : R.Reg → L.K} (hec : R.IsCentral e)
    (heP : ocut R e (T.proj i) = rcut laws e (T.proj i)) (U : List (Fin S.pieces)) {X : R.OMap (U.map S.base) (U.map S.base)}
    (hX : R.OBimod laws X) (pX : Q.Nat i X) :
    Q.Nat i (ocomp laws (ocut R e (readerWord laws S.reader U)) (ocomp laws (ocut R e X)
      (ocut R e (readerWord laws S.reader U)))) := by
  have hRW := obimod_readerWord_shared hSr U
  have pR := TestStrand.nat_ocut i hec heP hRW.1 (readerWord_nat hSr i hn U)
  exact TestStrand.nat_ocomp i (obimod_ocut hec hRW) (obimod_ocomp (obimod_ocut hec hX) (obimod_ocut hec hRW)) pR
    (TestStrand.nat_ocomp i (obimod_ocut hec hX) (obimod_ocut hec hRW) (TestStrand.nat_ocut i hec heP hX.1 pX) pR)

/-- **The compressed density at a scalar is passed by a whole type** passing the readers and the state. -/
theorem density_passes (s : W.T) (hp : ∀ b, W.PassesMap s (S.reader b)) {e : R.Reg → L.K} (he : W.Scalar e)
    (U : List (Fin S.pieces)) {X : R.OMap (U.map S.base) (U.map S.base)} (hX : R.OBimod laws X)
    (pX : W.PassesMap s X) :
    W.PassesMap s (ocomp laws (ocut R e (readerWord laws S.reader U)) (ocomp laws (ocut R e X)
      (ocut R e (readerWord laws S.reader U)))) := by
  have hRW := obimod_readerWord_shared hSr U
  have pR := passes_ocut_scalar hW he hRW.1 (readerWord_passes hSr hW s hp U)
  exact passes_ocomp hW (obimod_ocut he.1 hRW) (obimod_ocomp (obimod_ocut he.1 hX) (obimod_ocut he.1 hRW)) pR
    (passes_ocomp hW (obimod_ocut he.1 hX) (obimod_ocut he.1 hRW) (passes_ocut_scalar hW he hX.1 pX) pR)

end Facts

section EntryForm

variable (hW : W.Laws) (hN : TestStrand.WholeNat Q W) (hmin : ∀ a, R.IsAtomIdem a → R.MinimalCentral a)
  (S : VerShared R laws) {rd₀ : R.PieceReaders S.base} (Ch : W.LocalCharts rd₀) (c₀ : R.Reg → L.K)
  {e : R.Reg → L.K} (he : IsPrintedCut W T e) (hec : R.prod e c₀ = e) (hsplit : W.Split) (a : W.Atom)
  (ha : R.prod a.1 c₀ = a.1) (ρ : W.AtomReading Ch.ty S.spin S.parity a) (hρ : ρ.Laws) (hae : R.prod a.1 e = a.1)
  (hC : Ch.Laws) (hRdL : W.ReaderLaws rd₀) (hrb : ∀ b, R.OBimod laws (rd₀ b)) (snake : R.Snake)
  (hch : ∀ i b, Q.Nat i (Ch.chart b)) (hri : ∀ b, ocomp laws (rd₀ b) (rd₀ b) = rd₀ b)
  (hlsupp : ∀ (b : Fin S.pieces) (e : W.Atom), W.reach rd₀ b e ≠ none → R.prod e.1 (Ch.leftSupp b) = e.1)
  (hreach : ∀ (b : Fin S.pieces) (e : W.Atom), ocut R e.1 (rd₀ b) ≠ 0 → W.reach rd₀ b e ≠ none)
  (hSr : ∀ b, R.OBimod laws (S.reader b)) (hSp : ∀ s b, W.PassesMap s (S.reader b))
  (hSn : ∀ i b, Q.Nat i (S.reader b))
  (hRd : ∀ (U : List (Fin S.pieces)) (X : R.OMap (U.map S.base) (U.map S.base)),
    ocomp laws (readerWord laws rd₀ U) (ocomp laws (ocomp laws (ocut R e (readerWord laws S.reader U))
      (ocomp laws (ocut R e X) (ocut R e (readerWord laws S.reader U)))) (readerWord laws rd₀ U)) =
    ocomp laws (ocut R e (readerWord laws S.reader U)) (ocomp laws (ocut R e X) (ocut R e (readerWord laws S.reader U))))
  {P : PhaseRecipe R laws} {E : TreeEncoding P} (Rl : (atomMember S Ch c₀ hW hsplit a ha ρ hρ).Realizes P E)

include hC hRdL hrb snake hch hri hlsupp hreach hSr hSp hSn hRd in
/-- **The densities at a cut of `𝒞` come from the calculus at the cut passed by the tests**, when the tree states
and the cap systems of the inputs and the readers are passed by the whole types and by the tests. -/
theorem printedCutDensities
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
    CutDensities (printedTestCutDescent hW hN hmin S Ch c₀ he hec hsplit a ha ρ hρ hae) Rl :=
  testCutDensities hW hN S Ch c₀ he.1.1 he.2.2.1 he.2.1 (fun _ hx => printedCut_split hW hmin he hx) hec hsplit a ha
    ρ hρ hae hC hRdL hrb snake hch hri hlsupp hreach hSr Rl
    (fun x hx => by
      obtain ⟨hX, hP, hNt⟩ := htree x hx
      exact ⟨hX, hRd _ _, fun s => density_passes hSr hW s (hSp s) he.1.1 _ hX (hP s),
        fun i => density_nat hSr i (hSn i) he.1.1.1 (he.1.2 i) _ hX (hNt i)⟩)
    (fun x hx => by
      obtain ⟨hX, hP, hNt⟩ := hcap x hx
      exact ⟨hX, hRd _ _, fun s => density_passes hSr hW s (hSp s) he.1.1 _ hX (hP s),
        fun i => density_nat hSr i (hSn i) he.1.1.1 (he.1.2 i) _ hX (hNt i)⟩)

/-- **The form of one entry at a cut of `𝒞`** (Theorem 15.20, for every cut `e` under `h`): through the realization
of the phase data at the member of the cut, every input of the realization at an atom below the cut has the form of one
entry; its densities at the cut are read at the cut as multiples of the graded densities of the products of listed
vectors of its pair, the multiple vanishing only with the density at the cut. -/
theorem entryForm_printedCut (hD : CutDensities (printedTestCutDescent hW hN hmin S Ch c₀ he hec hsplit a ha ρ hρ hae) Rl)
    (x : ShapedInput R) (hx : Rl.inputs x) :
    EntryForm.EntryFormAt (PhaseComp.Realizes.toCut (printedTestCutDescent hW hN hmin S Ch c₀ he hec hsplit a ha ρ hρ hae)
      Rl hD) x :=
  EntryForm.entryFormAt_of_inputs _ x hx

end EntryForm

end SymPlGH.Paper.Section15Steps
