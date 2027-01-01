module

public import SymPlGH.Paper.Section15EntryFormEveryTreeMap
public import SymPlGH.Paper.Section15CutsTwoLetterTests
public import SymPlGH.Paper.Section15CutsTestDensities

/-!
# The form of one entry for every tree map at every printed cut (Section 15, Theorem 15.20)

Theorem 15.20 reads the projection of every tree map `u` at every cut `E` under `h`. A printed cut `E`
(`IsPrintedCut`, a minimal projection of the algebra `𝒞` of the scalars passing the tests) contains an atom `a` of the
scalars of the whole lifts (`exists_atom_le_printedCut`), and the form of one entry at `a`
(`EntryRouteClassInputs.FormAtEveryTreeMap`) is carried to `E`, with the same common list, the same block list and
the same printer:

* the density at `a` is the density at `E` cut by `a` (`ocut_density_cut`), and the two have the same signed
  coordinates in the chart carried from `a = α_g a'` (`chartAt_ocut_atom`);
* the trace of the density at `E` is `reading(u^* u)` times the trace of `E` (`trace_cutStateDensity_eq_reading`);
* the density at `E` vanishes when `u`, cut by the root, vanishes (`cutStateDensity_eq_zero_of_root`), so the
  densities at `a` and at `E` vanish together.

* `EntryRouteClassInputs.FormAtEveryPrintedCut`, `EntryRouteClassInputs.entryForm_everyPrintedCut`,
  `entryForm_everyPrintedCut`: Theorem 15.20 for every tree map at every printed cut under `h`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.EntryForm

open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Evaluation.Odd.Record
open RecordDatum RecordDatum.WholeLifts
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker
open SymPlGH.Paper.Section15Steps (LiftTests IsPrintedCut exists_atom_le_printedCut)

section Transport

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}

/-- **The density of a state cut by `z` under the root vanishes with the state cut by the root**, for a state
twisted by the unit. -/
theorem cutStateDensity_eq_zero_of_root (V : VerShared R laws) {z : R.Reg → L.K} (hz : R.IsCentral z)
    (hzr : R.prod z R.root = z) (U : List (Fin V.pieces)) (t : R.OMap [] (U.map V.base))
    (htw : R.Twisted laws 1 (atUnit (R.regAlgebra laws) t))
    (h0 : atUnit (R.regAlgebra laws) t * R.cutMat R.root = 0) : cutStateDensity laws V z U t = 0 := by
  have hLL : R.LeftLinear (cutStateDensity laws V z U t) :=
    leftLinear_ocomp_of_left laws (leftLinear_ocut_central laws hz (leftLinear_readerWord (laws := laws) V.reader U)) _
  refine eq_zero_of_atUnit (laws := laws) hLL ?_
  have hD : atUnit (R.regAlgebra laws) (cutStateDensity laws V z U t) =
      ((R.leftMul z ⊗ₖ 1) * atUnit (R.regAlgebra laws) (readerWord laws V.reader U)) *
        (((R.leftMul z ⊗ₖ 1) * (atUnit (R.regAlgebra laws) t * R.adj (atUnit (R.regAlgebra laws) t))) *
          ((R.leftMul z ⊗ₖ 1) * atUnit (R.regAlgebra laws) (readerWord laws V.reader U))) := by
    unfold cutStateDensity pieceProj
    rw [atUnit_ocomp, atUnit_ocomp, atUnit_ocut, atUnit_ocut, atUnit_ocomp, atUnit_oadj]
  have hET : (R.leftMul z ⊗ₖ (1 : Matrix (WordIdx R.letterDim (U.map V.base)) (WordIdx R.letterDim (U.map V.base)) L.K))
      * atUnit (R.regAlgebra laws) t = atUnit (R.regAlgebra laws) t * R.cutMat z := by
    have h := htw z
    rw [R.leftMulR_eq laws, R.leftMulR_eq laws, laws.slotAction_one, Matrix.one_mulVec] at h
    rw [← h]
    congr 1
    ext ⟨i, ⟨⟩⟩ ⟨j, ⟨⟩⟩
    simp [RecordDatum.cutMat, Matrix.kroneckerMap_apply]
  have hrz : R.prod R.root z = z := by rw [← prod_comm_of_central hz R.root, hzr]
  have hE0 : (R.leftMul z ⊗ₖ (1 : Matrix (WordIdx R.letterDim (U.map V.base)) (WordIdx R.letterDim (U.map V.base)) L.K))
      * atUnit (R.regAlgebra laws) t = 0 := by
    rw [hET, ← hrz, ← cutMat_mul laws, ← Matrix.mul_assoc, h0, Matrix.zero_mul]
  rw [hD, ← Matrix.mul_assoc (R.leftMul z ⊗ₖ 1), hE0, Matrix.zero_mul, Matrix.zero_mul, Matrix.mul_zero]

/-- **The chart carried from `a' ` reads a density cut by `a = α_g a'` as the density.** -/
theorem chartAt_ocut_atom (hW : W.Laws) {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base}
    {sp : Fin p → ℕ} {par : Fin p → ℕ → ZMod 2} {Ch : W.LocalCharts rd} (hC : Ch.Laws) {e' : W.Atom}
    (ρ : W.AtomReading Ch.ty sp par e') (g : R.Perms) {a : R.Reg → L.K} (hac : R.IsCentral a)
    (hae : a = R.slotAction g *ᵥ e'.1) (U : List (Fin p)) (D : R.OMap (U.map base) (U.map base)) :
    chartAt Ch ρ g U (ocut R a D) = chartAt Ch ρ g U D := by
  unfold chartAt
  rw [otwist_ocut laws g⁻¹ hac, hae, PhaseMember.slotAction_cancel_inv laws, WholeLifts.bend_ocut hW hC U e'.2.1.1,
    ocut_ocut laws, e'.2.2.2.1]

end Transport

section Route

open SymPlGH.Evaluation.Odd.Overlap (RawProductPair rawProductPairBits)

variable {p : ℕ} {Pp : Presentation p p} {Rp : ResiduePalette Pp} {D : FramedProductData Pp Rp} {period : ℕ}

/-- **The form of one entry for every tree map at every printed cut under `h`** (Theorem 15.20, 15-oddweight lines
4190–4235): one finite list of homogeneous unit vectors and, for every family of tests `T`, at every printed cut `E`
of `T` under the root `h` (`IsPrintedCut`), an atom `a ≤ E` of the scalars of the whole lifts with the data at `a`
(`a = α_g a'`) and a program `tp`, fixed before the input, such that for every input `x₀` of the datum with natural
letter caps and every tree map `u = readAll t₀` into its string, with labels of top label one:
* the word `U` of pieces of `u` is the string `T`, and the twisted readers of `U` fix `u`;
* the density of `u` at `E` has the form of one entry (`FormAt`) in the chart carried from `a`, with the block list
  `bl` at the nonempty clusters of the vertices of `u`, covering every position once;
* the printed zero test `b` and scalar `s = reading(u^* u)` (`PrintedScalar`), `b` deciding whether `u`, cut by the
  root, vanishes;
* `tp` prints `U`, `bl`, `b` and `s` from the token word of `u` and the codes of its labels. -/
def EntryRouteClassInputs.FormAtEveryPrintedCut {I : OddRecordInputs D period}
    {hatoms : ∀ a, I.datum.IsAtomIdem a → I.datum.MinimalCentral a} (A : EntryRouteClassInputs I hatoms)
    (c₀ : (I.datum.adjoinWire A.W).Reg → I.L.K) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (vec : ι → List ℕ → ℂ),
    (∀ j, ∃ (n : ℕ) (sp : Fin n → ℕ) (par : Fin n → ℕ → ZMod 2) (M : List (Fin n)),
      Spinor.Homogeneous par (fun s : WordIdx sp M => vec j (wordIdxNats s)) ∧
        ∑ s : WordIdx sp M, star (vec j (wordIdxNats s)) * vec j (wordIdxNats s) = 1 ∧
        ∀ l, (∀ s : WordIdx sp M, wordIdxNats s ≠ l) → vec j l = 0) ∧
    ∀ (T : LiftTests (I.datum.adjoinWire A.W) (adjoinWire_laws I.laws A.hW)) (E : (I.datum.adjoinWire A.W).Reg → I.L.K), IsPrintedCut (WireCell.lifts A.C) T E →
      (I.datum.adjoinWire A.W).prod E (I.datum.adjoinWire A.W).root = E →
      ∃ (a : (WireCell.lifts A.C).Atom) (_ha : (I.datum.adjoinWire A.W).prod a.1 E = a.1)
        (g : (I.datum.adjoinWire A.W).Perms) (e' : (WireCell.lifts A.C).Atom)
        (S : VerShared (I.datum.adjoinWire A.W) (adjoinWire_laws I.laws A.hW))
        (K : (WireCell.lifts A.C).PassingCorner S) (_hK : (I.datum.adjoinWire A.W).prod e'.1 K.c = e'.1)
        (ρ : (WireCell.lifts A.C).AtomReading K.Ch.ty S.spin S.parity e')
        (pa : (a : Fin (I.datum.adjoinWire A.W).letters) → Option (Fin ((I.datum.adjoinWire A.W).readerCount a)) → Fin S.pieces)
        (tp : ∀ {d : ℕ} (_code : (I.datum.adjoinWire A.W).Perms ↪ Fin d),
          Program (List ExprToken × List (Fin d))
            ((List (Fin S.pieceAlphabet.types) × List (Fin S.blockCount × List ℕ)) × (Bool × I.L.K))
            (prodBitEncoding tokensBits (listBitEncoding (finBitEncoding d)))
            (prodBitEncoding (prodBitEncoding (listBitEncoding (finBitEncoding S.pieceAlphabet.types))
              (listBitEncoding (prodBitEncoding (finBitEncoding S.blockCount) (listBitEncoding natBitEncoding))))
              (prodBitEncoding boolBitEncoding (fieldBits I.L)))),
        a.1 = (I.datum.adjoinWire A.W).slotAction g *ᵥ e'.1 ∧
        (I.datum.adjoinWire A.W).prod e'.1 c₀ = e'.1 ∧ ρ.Laws ∧
        ∀ (x₀ : ShapedInput I.datum), I.datum.LetterCapInput I.laws x₀ →
        ∀ (t₀ : Expr I.datum.signature [] x₀.word) (ht₀ : Bend.IsFlatTreeState t₀)
          (ℓ : Expr.Labels I.datum.Perms I.datum.readerCount (Bend.readAll t₀)),
          I.datum.topLabel (Bend.readAll t₀) ℓ = 1 →
          ∃ (hU : (S.pieceWordAt pa ((treeMapInput A.W x₀ t₀ ht₀ ℓ).moved g⁻¹)).map S.base = (treeMapInput A.W x₀ t₀ ht₀ ℓ).word)
            (bl : List (Fin S.blockCount × List ℕ)) (b : Bool) (s : I.L.K),
            (∀ y : ShapedInput (I.datum.adjoinWire A.W), y.word = (treeMapInput A.W x₀ t₀ ht₀ ℓ).word →
              (∀ q < y.word.length, (I.datum.adjoinWire A.W).readSlot (treeVertices (I.datum.adjoinWire A.W).slotAct ((treeMapInput A.W x₀ t₀ ht₀ ℓ).moved g⁻¹).tree
                  ((treeMapInput A.W x₀ t₀ ht₀ ℓ).moved g⁻¹).treeLabels) q =
                (I.datum.adjoinWire A.W).readSlot (treeVertices (I.datum.adjoinWire A.W).slotAct (y.moved g⁻¹).tree (y.moved g⁻¹).treeLabels) q) →
              (S.pieceWordAt pa ((treeMapInput A.W x₀ t₀ ht₀ ℓ).moved g⁻¹)) = S.pieceWordAt pa (y.moved g⁻¹)) ∧
            ocomp (adjoinWire_laws I.laws A.hW) (readerWord (adjoinWire_laws I.laws A.hW) (S.slotTwist g).reader (S.pieceWordAt pa ((treeMapInput A.W x₀ t₀ ht₀ ℓ).moved g⁻¹)))
                (ocast (I.datum.adjoinWire A.W) rfl hU.symm
                  (Record.termOf (I.datum.adjoinWire A.W) (adjoinWire_laws I.laws A.hW) (treeMapInput A.W x₀ t₀ ht₀ ℓ).tree (treeMapInput A.W x₀ t₀ ht₀ ℓ).treeLabels)) =
              (ocast (I.datum.adjoinWire A.W) rfl hU.symm
                  (Record.termOf (I.datum.adjoinWire A.W) (adjoinWire_laws I.laws A.hW) (treeMapInput A.W x₀ t₀ ht₀ ℓ).tree (treeMapInput A.W x₀ t₀ ht₀ ℓ).treeLabels)) ∧
            FormAt S K.Ch ρ g E (S.pieceWordAt pa ((treeMapInput A.W x₀ t₀ ht₀ ℓ).moved g⁻¹))
              (cutStateDensity (adjoinWire_laws I.laws A.hW) (S.slotTwist g) E (S.pieceWordAt pa ((treeMapInput A.W x₀ t₀ ht₀ ℓ).moved g⁻¹))
                (ocast (I.datum.adjoinWire A.W) rfl hU.symm
                  (Record.termOf (I.datum.adjoinWire A.W) (adjoinWire_laws I.laws A.hW) (treeMapInput A.W x₀ t₀ ht₀ ℓ).tree (treeMapInput A.W x₀ t₀ ht₀ ℓ).treeLabels))) bl
              (fun k => ∃ j, vec j = S.blockCoeff k) ∧
            bl.map Prod.snd = ((treeVertices (I.datum.adjoinWire A.W).slotAct ((treeMapInput A.W x₀ t₀ ht₀ ℓ).moved g⁻¹).tree
              ((treeMapInput A.W x₀ t₀ ht₀ ℓ).moved g⁻¹).treeLabels).map TreeVertex.positions).filter (fun ps => decide (0 < ps.length)) ∧
            (allPositions (treeVertices (I.datum.adjoinWire A.W).slotAct ((treeMapInput A.W x₀ t₀ ht₀ ℓ).moved g⁻¹).tree
              ((treeMapInput A.W x₀ t₀ ht₀ ℓ).moved g⁻¹).treeLabels)).Perm (List.range (treeMapInput A.W x₀ t₀ ht₀ ℓ).word.length) ∧
            PrintedScalar S K.Ch ρ g E (S.pieceWordAt pa ((treeMapInput A.W x₀ t₀ ht₀ ℓ).moved g⁻¹))
              (cutStateDensity (adjoinWire_laws I.laws A.hW) (S.slotTwist g) E (S.pieceWordAt pa ((treeMapInput A.W x₀ t₀ ht₀ ℓ).moved g⁻¹))
                (ocast (I.datum.adjoinWire A.W) rfl hU.symm
                  (Record.termOf (I.datum.adjoinWire A.W) (adjoinWire_laws I.laws A.hW) (treeMapInput A.W x₀ t₀ ht₀ ℓ).tree (treeMapInput A.W x₀ t₀ ht₀ ℓ).treeLabels))) bl b s ∧
            s = ∑ i, (I.datum.adjoinWire A.W).reading i * (I.datum.adjoinWire A.W).gramValue
                (atUnit ((I.datum.adjoinWire A.W).regAlgebra (adjoinWire_laws I.laws A.hW))
                  (ocast (I.datum.adjoinWire A.W) rfl hU.symm
                  (Record.termOf (I.datum.adjoinWire A.W) (adjoinWire_laws I.laws A.hW) (treeMapInput A.W x₀ t₀ ht₀ ℓ).tree (treeMapInput A.W x₀ t₀ ht₀ ℓ).treeLabels))) i ∧
            (b = true ↔ (atUnit ((I.datum.adjoinWire A.W).regAlgebra (adjoinWire_laws I.laws A.hW))
                  (ocast (I.datum.adjoinWire A.W) rfl hU.symm
                  (Record.termOf (I.datum.adjoinWire A.W) (adjoinWire_laws I.laws A.hW) (treeMapInput A.W x₀ t₀ ht₀ ℓ).tree (treeMapInput A.W x₀ t₀ ht₀ ℓ).treeLabels))) *
                  (I.datum.adjoinWire A.W).cutMat (I.datum.adjoinWire A.W).root = 0) ∧
            ∀ {d : ℕ} (code : (I.datum.adjoinWire A.W).Perms ↪ Fin d) (hrd : ∀ a, (I.datum.adjoinWire A.W).readerCount a ≤ d),
              (tp code).run ((wembExpr A.W (Bend.readAll t₀)).tokens,
                  Expr.encode code hrd (wembExpr A.W (Bend.readAll t₀)) (wembLabels A.W (Bend.readAll t₀) ℓ)) =
                (((S.pieceWordAt pa ((treeMapInput A.W x₀ t₀ ht₀ ℓ).moved g⁻¹)), bl), (b, s))

/-- **The form of one entry for every tree map at every printed cut under `h`** from the form at the atoms: at an atom
`a` below the cut, the density at `a` is that at the cut cut by `a`, read in the same chart, and the two vanish
together. -/
theorem EntryRouteClassInputs.FormAtEveryTreeMap.everyPrintedCut {I : OddRecordInputs D period}
    {hatoms : ∀ a, I.datum.IsAtomIdem a → I.datum.MinimalCentral a} {A : EntryRouteClassInputs I hatoms}
    {c₀ : (I.datum.adjoinWire A.W).Reg → I.L.K} (h : EntryRouteClassInputs.FormAtEveryTreeMap A c₀)
    (hRS : I.datum.RootScalarAt I.laws) : EntryRouteClassInputs.FormAtEveryPrintedCut A c₀ := by
  classical
  have hWl := WireCell.lifts_laws A.hC
  obtain ⟨ι, hfin, vec, hvec, hall⟩ := h
  refine ⟨ι, hfin, vec, hvec, fun T E hE hEh => ?_⟩
  let _ : Fintype (WireCell.lifts A.C).Atom := @Fintype.ofFinite _ (WireCell.lifts A.C).finite_atom
  obtain ⟨a, ha⟩ := exists_atom_le_printedCut hE
  obtain ⟨g, e', S, K, hK, ρ, pa, tp, hae, hc, hρ, hx⟩ := hall a
  refine ⟨a, ha, g, e', S, K, hK, ρ, pa, tp, hae, hc, hρ, fun x₀ hx₀ t₀ ht₀ ℓ h1 => ?_⟩
  obtain ⟨hU, bl, b, s, hfix, hsel, hF, hpart, hcov, hP, hs', hz', htp⟩ := hx x₀ hx₀ t₀ ht₀ ℓ h1
  have hEc : (I.datum.adjoinWire A.W).IsCentral E := hE.1.1.1
  have hEs : (I.datum.adjoinWire A.W).star E = E := hE.2.1
  have hEE : (I.datum.adjoinWire A.W).prod E E = E := hE.2.2.1
  have hac : (I.datum.adjoinWire A.W).IsCentral a.1 := a.2.1.1
  have haa : (I.datum.adjoinWire A.W).prod a.1 a.1 = a.1 := a.2.2.2.1
  have haroot : (I.datum.adjoinWire A.W).prod a.1 (I.datum.adjoinWire A.W).root = a.1 := by
    calc (I.datum.adjoinWire A.W).prod a.1 (I.datum.adjoinWire A.W).root
        = (I.datum.adjoinWire A.W).prod ((I.datum.adjoinWire A.W).prod a.1 E) (I.datum.adjoinWire A.W).root := by
          rw [ha]
      _ = a.1 := by rw [(I.datum.adjoinWire A.W).prod_assoc (adjoinWire_laws I.laws A.hW), hEh, ha]
  have htop : (I.datum.adjoinWire A.W).topLabel (treeMapInput A.W x₀ t₀ ht₀ ℓ).tree
      (treeMapInput A.W x₀ t₀ ht₀ ℓ).treeLabels = 1 :=
    (topLabel_wembExpr A.W (Bend.readAll t₀) ℓ).trans h1
  obtain ⟨htw, hRT, -⟩ := ocast_state_facts (adjoinWire_laws I.laws A.hW) hU.symm _
    (twisted_termOf (R := I.datum.adjoinWire A.W) (laws := adjoinWire_laws I.laws A.hW)
      (treeMapInput A.W x₀ t₀ ht₀ ℓ).tree (treeMapInput A.W x₀ t₀ ht₀ ℓ).treeLabels)
    (RootTermR.term (laws := adjoinWire_laws I.laws A.hW) (treeMapInput A.W x₀ t₀ ht₀ ℓ).tree
      (treeMapInput A.W x₀ t₀ ht₀ ℓ).treeLabels)
  rw [htop] at htw
  have hroot := rootScalar_wire_tree (W := A.W) (laws := I.laws) (hW := A.hW) hRS
    (treeMapInput_dom A.W x₀ t₀ ht₀ ℓ hx₀) hU.symm
  have htrE := trace_cutStateDensity_eq_reading (adjoinWire_laws I.laws A.hW) (S.slotTwist g) hEc hEE hEs _ _ hsel
    htw hRT hroot (by rw [inv_one, (adjoinWire_laws I.laws A.hW).slotAction_one, Matrix.one_mulVec]; exact hEh)
  have htrE' : Matrix.trace (atUnit ((I.datum.adjoinWire A.W).regAlgebra (adjoinWire_laws I.laws A.hW))
      (cutStateDensity (adjoinWire_laws I.laws A.hW) (S.slotTwist g) E
        (S.pieceWordAt pa ((treeMapInput A.W x₀ t₀ ht₀ ℓ).moved g⁻¹))
        (ocast (I.datum.adjoinWire A.W) rfl hU.symm (Record.termOf (I.datum.adjoinWire A.W)
          (adjoinWire_laws I.laws A.hW) (treeMapInput A.W x₀ t₀ ht₀ ℓ).tree
          (treeMapInput A.W x₀ t₀ ht₀ ℓ).treeLabels)))) =
      s * Matrix.trace ((I.datum.adjoinWire A.W).leftMul E) := by
    rw [hs' haroot]
    exact htrE
  have hPb := obimod_readerWord_of (adjoinWire_laws I.laws A.hW) (S.slotTwist g).obimod_reader
    (S.pieceWordAt pa ((treeMapInput A.W x₀ t₀ ht₀ ℓ).moved g⁻¹))
  have hXb0 := obimod_ocomp_oadj_twisted _ (twisted_termOf (R := I.datum.adjoinWire A.W)
      (laws := adjoinWire_laws I.laws A.hW) (treeMapInput A.W x₀ t₀ ht₀ ℓ).tree
      (treeMapInput A.W x₀ t₀ ht₀ ℓ).treeLabels)
    (olin_termOf (adjoinWire_laws I.laws A.hW) (treeMapInput A.W x₀ t₀ ht₀ ℓ).tree
      (treeMapInput A.W x₀ t₀ ht₀ ℓ).treeLabels)
    ((I.datum.adjoinWire A.W).term_leftLinear (adjoinWire_laws I.laws A.hW) (treeMapInput A.W x₀ t₀ ht₀ ℓ).tree
      (treeMapInput A.W x₀ t₀ ht₀ ℓ).treeLabels)
  have hXb : (I.datum.adjoinWire A.W).OBimod (adjoinWire_laws I.laws A.hW)
      (ocomp (adjoinWire_laws I.laws A.hW)
        (ocast (I.datum.adjoinWire A.W) rfl hU.symm (Record.termOf (I.datum.adjoinWire A.W)
          (adjoinWire_laws I.laws A.hW) (treeMapInput A.W x₀ t₀ ht₀ ℓ).tree (treeMapInput A.W x₀ t₀ ht₀ ℓ).treeLabels))
        (oadj (adjoinWire_laws I.laws A.hW) (ocast (I.datum.adjoinWire A.W) rfl hU.symm (Record.termOf
          (I.datum.adjoinWire A.W) (adjoinWire_laws I.laws A.hW) (treeMapInput A.W x₀ t₀ ht₀ ℓ).tree
          (treeMapInput A.W x₀ t₀ ht₀ ℓ).treeLabels)))) := by
    generalize hU.symm = hh at hXb0 ⊢
    revert hh
    generalize (S.pieceWordAt pa ((treeMapInput A.W x₀ t₀ ht₀ ℓ).moved g⁻¹)).map S.base = w
    intro hh
    subst hh
    exact hXb0
  have hcut := (Section15Steps.ocut_density_cut hac haa hEc ha hPb hXb).symm
  set DE := cutStateDensity (adjoinWire_laws I.laws A.hW) (S.slotTwist g) E
    (S.pieceWordAt pa ((treeMapInput A.W x₀ t₀ ht₀ ℓ).moved g⁻¹))
    (ocast (I.datum.adjoinWire A.W) rfl hU.symm (Record.termOf (I.datum.adjoinWire A.W)
      (adjoinWire_laws I.laws A.hW) (treeMapInput A.W x₀ t₀ ht₀ ℓ).tree (treeMapInput A.W x₀ t₀ ht₀ ℓ).treeLabels))
    with hDE
  set DA := cutStateDensity (adjoinWire_laws I.laws A.hW) (S.slotTwist g) a.1
    (S.pieceWordAt pa ((treeMapInput A.W x₀ t₀ ht₀ ℓ).moved g⁻¹))
    (ocast (I.datum.adjoinWire A.W) rfl hU.symm (Record.termOf (I.datum.adjoinWire A.W)
      (adjoinWire_laws I.laws A.hW) (treeMapInput A.W x₀ t₀ ht₀ ℓ).tree (treeMapInput A.W x₀ t₀ ht₀ ℓ).treeLabels))
    with hDA
  have hcutD : DA = ocut (I.datum.adjoinWire A.W) a.1 DE := hcut
  have hchart : chartAt K.Ch ρ g (S.pieceWordAt pa ((treeMapInput A.W x₀ t₀ ht₀ ℓ).moved g⁻¹)) DA =
      chartAt K.Ch ρ g (S.pieceWordAt pa ((treeMapInput A.W x₀ t₀ ht₀ ℓ).moved g⁻¹)) DE := by
    rw [hcutD]
    exact chartAt_ocut_atom hWl K.hCh ρ g hac hae _ DE
  obtain ⟨hb, hs0, -, hch⟩ := hP
  have hzero : DA = 0 ↔ DE = 0 := by
    refine ⟨fun h0 => cutStateDensity_eq_zero_of_root (S.slotTwist g) hEc hEh _ _ htw
      ((hz' haroot).1 (hb.2 h0)), fun h0 => ?_⟩
    rw [hcutD, h0, ocut_zero]
  refine ⟨hU, bl, b, s, hfix, hsel, ?_, hpart, hcov, ⟨hb.trans hzero, hs0.trans hzero, htrE', hchart.symm.trans hch⟩,
    hs' haroot, hz' haroot, htp⟩
  obtain ⟨hsites, μ, -, -, hrest⟩ := hF
  refine ⟨hsites, I.L.complexEmbedding s, fun h0 => hzero.1 (hs0.1 ((map_eq_zero _).1 h0)),
    hchart.symm.trans hch, fun hD => ?_⟩
  obtain ⟨hallb, hn, -⟩ := hrest fun h0 => hD (hzero.1 h0)
  exact ⟨hallb, hn, s, rfl, htrE'⟩

/-- **Theorem 15.20 for every tree map at every printed cut under `h`**: `EntryRouteClassInputs.FormAtEveryPrintedCut`
holds at every atom `c₀` of the scalars passing the embedded letters read as one, when the datum with the wire adjoined
has the snake identities and standard bends and the datum has the root scalar law. -/
theorem EntryRouteClassInputs.entryForm_everyPrintedCut {I : OddRecordInputs D period}
    {hatoms : ∀ a, I.datum.IsAtomIdem a → I.datum.MinimalCentral a} (A : EntryRouteClassInputs I hatoms)
    {c₀ : (I.datum.adjoinWire A.W).Reg → I.L.K}
    (hc₀ : ((WireCell.lifts A.C).scalarLetterAlgebra (WireCell.lifts_laws A.hC) (Set.range wemb)).IsAtom c₀)
    (hζ : ∑ i, (I.datum.adjoinWire A.W).reading i * c₀ i = 1) (hs : (I.datum.adjoinWire A.W).Snake)
    (hb : (I.datum.adjoinWire A.W).StandardBends) (hRS : I.datum.RootScalarAt I.laws) :
    EntryRouteClassInputs.FormAtEveryPrintedCut A c₀ :=
  (EntryRouteClassInputs.entryForm_everyTreeMap A hc₀ hζ hs hb hRS).everyPrintedCut hRS

/-- **Theorem 15.20 for every tree map at every printed cut, at every record frame**: at every record frame of the codes
of the verification component, the fused record inputs `I` have inputs `A` of the route at the class corners and an
atom `c₀` of the scalars passing the embedded letters read as one, and at every such atom the form of one entry holds
for every tree map at every printed cut under `h` (`EntryRouteClassInputs.FormAtEveryPrintedCut`). -/
theorem entryForm_everyPrintedCut {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P}
    {D : FramedProductData P Rp} {s : ℕ} (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s)
    (finite : C.HasFiniteRawType) (roots : D.ConjugationRoots)
    (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
    [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
    (N : FrobNewCodes S) (Np : N.Placement) (hN : RNatCodes cell Np)
    {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
    (X : ResolvedChargedData D (2 ^ s) R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
      (SymPlGH.Even.Record.pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
    (E : X.ExtendedReaders) {q' : ℕ}
    (CL : RecordCodeLegs (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum
      (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).laws q')
    (PF : PhysicalFrame (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum q')
    (hF : RNatFrameFacts cell Np R' (cell.cellFrameSlot N Cd false cell.lastSlotL)
      (cell.cellFrameSlot N Cd true cell.lastSlotR) X E CL PF) :
    let I := X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws
    ∃ A : EntryRouteClassInputs I hF.atoms,
      (∃ c₀ : (I.datum.adjoinWire A.W).Reg → I.L.K,
        ((WireCell.lifts A.C).scalarLetterAlgebra (WireCell.lifts_laws A.hC) (Set.range wemb)).IsAtom c₀ ∧
          ∑ i, (I.datum.adjoinWire A.W).reading i * c₀ i = 1) ∧
      ∀ (c₀ : (I.datum.adjoinWire A.W).Reg → I.L.K),
        ((WireCell.lifts A.C).scalarLetterAlgebra (WireCell.lifts_laws A.hC) (Set.range wemb)).IsAtom c₀ →
        ∑ i, (I.datum.adjoinWire A.W).reading i * c₀ i = 1 → EntryRouteClassInputs.FormAtEveryPrintedCut A c₀ := by
  intro I
  obtain ⟨A, hex, hall⟩ := entryForm_everyTreeMap C hs finite roots pair S cell N Np hN R' X E CL PF hF
  exact ⟨A, hex, fun c₀ hc₀ hζ => (hall c₀ hc₀ hζ).everyPrintedCut hF.rootScalar⟩

end Route

end SymPlGH.Paper.EntryForm
