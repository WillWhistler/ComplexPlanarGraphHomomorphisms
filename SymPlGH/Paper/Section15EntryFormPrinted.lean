module

public import SymPlGH.Paper.Section15EntryFormAtCut
public import SymPlGH.Paper.Section15EntryScalarTraces
public import SymPlGH.Evaluation.Odd.Overlap.Programs.ZeroTestProgram
public import SymPlGH.Evaluation.Odd.Phase.TreePairProgram

/-!
# The printer of the form of one entry: the zero test and the scalar (Section 15, Theorem 15.20)

Theorem 15.20 ends with a polynomial-time procedure which decides, from the tree of a tree map `u` with its tensors
and labels, whether the density vanishes, and otherwise prints the number `reading(u^* u)` and the indices of the
listed vectors. The indices are printed by the program of `EntryRouteClassInputs.FormAtEveryCut`. The scalar of the
form at the cut `e = α_g e'` is the trace of the density over the trace of `e` (`FormAt`), and the trace of the
density is the trace of the cut density at `e'` of the input moved by `g⁻¹`
(`trace_cutStateDensity_moved_eq_densTrace`, `trace_cutCostateDensity_moved_eq_densTrace`), which is printed
(`treeDensTracePrinted_of`, `capDensTracePrinted_of`). A fixed field element, the inverse of the trace of `e`, is the
only one inverted.

* `PrintedScalar`: the zero test of the density and its scalar, with the density read as the scalar times the graded
  projection of the product vector of the blocks;
* `printedScalar_of_formAt`: the form of one entry gives the printed scalar from the trace of the density;
* `entryScalarPrinter`: the zero test of a printed trace and the trace times a fixed scalar;
* `EntryRouteClassInputs.FormAtEveryCutPrinted`, `EntryRouteClassInputs.entryForm_atEveryCut_printed`,
  `entryForm_atEveryCut_printed`: the form of one entry at every cut with the printer of the zero tests, the scalars
  and the indices; at a cut `e ≤ h`, for top label one, the scalar of the tree density is `reading(u^* u)` for the tree state `u`,
  that of the cap density is `reading(u^* u)` for the selected cup state `u = Θ_U c^*`, and the zero test of either
  decides whether `u`, cut by the root `h`, vanishes.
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

section Traces

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}
  {S : VerShared R laws}

/-- **The trace of the tree density at `α_g e'` is the trace of the cut density at `e'` of the input moved by
`g⁻¹`**, read by the readers cut by a corner passing them above `e'`. -/
theorem trace_cutStateDensity_moved_eq_densTrace (K : W.PassingCorner S) {e' : W.Atom}
    (hK : R.prod e'.1 K.c = e'.1) (g : R.Perms) (x : ShapedInput R) (U : List (Fin S.pieces))
    (hU : U.map S.base = x.word) :
    Matrix.trace (atUnit (R.regAlgebra laws) (cutStateDensity laws (S.slotTwist g) (R.slotAction g *ᵥ e'.1) U
        (ocast R rfl hU.symm (Record.termOf R laws x.tree x.treeLabels)))) =
      densTrace laws K.rd e' U (termOn laws U hU (x.moved g⁻¹).tree (x.moved g⁻¹).treeLabels) := by
  have hLL : R.LeftLinear (cutStateDensity laws S e'.1 U (ocast R rfl hU.symm
      (Record.termOf R laws (x.moved g⁻¹).tree (x.moved g⁻¹).treeLabels))) :=
    leftLinear_ocomp_of_left laws
      (leftLinear_ocut_central laws e'.2.1.1 (leftLinear_readerWord (laws := laws) S.reader U)) _
  rw [cutStateDensity_moved S g e'.2.1.1 x U hU, otwist_eq_moveRef laws g hLL]
  exact (trace_atUnit_moveRef laws g _).trans (trace_cutStateDensity_eq_densTrace K hK U _)

/-- **The trace of the cap density at `α_g e'` is the trace of the cut density at `e'` of the cup state of the input
moved by `g⁻¹`**, read by the readers cut by a corner passing them above `e'`. -/
theorem trace_cutCostateDensity_moved_eq_densTrace (K : W.PassingCorner S) {e' : W.Atom}
    (hK : R.prod e'.1 K.c = e'.1) (g : R.Perms) (x : ShapedInput R) (U : List (Fin S.pieces))
    (hU : U.map S.base = x.word) :
    Matrix.trace (atUnit (R.regAlgebra laws) (cutCostateDensity laws (S.slotTwist g) (R.slotAction g *ᵥ e'.1) U
        (ocast R hU.symm rfl (Record.termOf R laws x.caps x.capLabels)))) =
      densTrace laws K.rd e' U (cupOn laws U hU (x.moved g⁻¹).caps (x.moved g⁻¹).capLabels) := by
  have hadj : ∀ {w w' : List (Fin R.letters)} (h : w = w') (f : R.OMap w []),
      oadj laws (ocast R h rfl f) = ocast R rfl h (oadj laws f) := by
    intro w w' h f
    subst h
    rfl
  have hLL : R.LeftLinear (cutCostateDensity laws S e'.1 U (ocast R hU.symm rfl
      (Record.termOf R laws (x.moved g⁻¹).caps (x.moved g⁻¹).capLabels))) :=
    leftLinear_ocomp_of_left laws
      (leftLinear_ocut_central laws e'.2.1.1 (leftLinear_readerWord (laws := laws) S.reader U)) _
  rw [cutCostateDensity_moved S g e'.2.1.1 x U hU, otwist_eq_moveRef laws g hLL]
  refine (trace_atUnit_moveRef laws g _).trans <| (trace_cutCostateDensity_eq_densTrace K hK U _
    (leftLinear_ocast _ _ (leftLinear_termOf' laws _ _))).trans ?_
  rw [hadj]
  rfl

end Traces

section Scalar

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}

/-- **The printed scalar of the form of one entry**: the flag `b` is the zero test of the physical density `D`,
the scalar `s` vanishes only with `D`, the trace of `D` is `s` times the trace of the cut `z`, and `D` is read, in the
coordinates at the cut carried by the slot twist `g` from the reading `ρ`, as `s` times the graded projection of the
product vector of the block list. -/
def PrintedScalar (S : VerShared R laws) {rd : R.PieceReaders S.base} (Ch : W.LocalCharts rd) {e' : W.Atom}
    (ρ : W.AtomReading Ch.ty S.spin S.parity e') (g : R.Perms) (z : R.Reg → L.K) (U : List (Fin S.pieces))
    (D : R.OMap (U.map S.base) (U.map S.base)) (bl : List (Fin S.blockCount × List ℕ)) (b : Bool) (s : L.K) :
    Prop :=
  (b = true ↔ D = 0) ∧ (s = 0 ↔ D = 0) ∧
    Matrix.trace (atUnit (R.regAlgebra laws) D) = s * Matrix.trace (R.leftMul z) ∧
    chartAt Ch ρ g U D = L.complexEmbedding s • vecMulVec (blockSpinor S U bl) (star (blockSpinor S U bl))

/-- **The form of one entry gives the printed scalar from the trace of the density**: when the trace of the cut is
not zero, the density vanishes exactly when its trace does, and the scalar is the trace of the density over the trace
of the cut. -/
theorem printedScalar_of_formAt {S : VerShared R laws} {rd : R.PieceReaders S.base} {Ch : W.LocalCharts rd}
    {e' : W.Atom} {ρ : W.AtomReading Ch.ty S.spin S.parity e'} {g : R.Perms} {z : R.Reg → L.K}
    {U : List (Fin S.pieces)} {D : R.OMap (U.map S.base) (U.map S.base)} {bl : List (Fin S.blockCount × List ℕ)}
    {Listed : Fin S.blockCount → Prop} (hF : FormAt S Ch ρ g z U D bl Listed)
    (hz : Matrix.trace (R.leftMul z) ≠ 0) {t : L.K} (ht : Matrix.trace (atUnit (R.regAlgebra laws) D) = t)
    {b : Bool} (hb : b = true ↔ t = 0) :
    PrintedScalar S Ch ρ g z U D bl b (t * (Matrix.trace (R.leftMul z))⁻¹) := by
  obtain ⟨-, μ, hμ0, hch, hrest⟩ := hF
  have hA0 : atUnit (R.regAlgebra laws) (0 : R.OMap (U.map S.base) (U.map S.base)) = 0 := by
    ext p q
    simp [atUnit]
  have hD0 : D = 0 → t = 0 := fun h => by
    rw [← ht, h, hA0, Matrix.trace_zero]
  have hiff : D = 0 ↔ t = 0 := by
    refine ⟨hD0, fun h0 => ?_⟩
    by_contra hD
    obtain ⟨-, -, c, hμ, hc⟩ := hrest hD
    rw [ht, h0] at hc
    have hc0 : c = 0 := (mul_eq_zero.mp hc.symm).resolve_right hz
    exact hD (hμ0 (by rw [hμ, hc0, map_zero]))
  have hs0 : t * (Matrix.trace (R.leftMul z))⁻¹ = 0 ↔ D = 0 := by
    rw [hiff, mul_eq_zero, or_iff_left (inv_ne_zero hz)]
  refine ⟨hb.trans hiff.symm, hs0, ?_, ?_⟩
  · rw [ht, mul_assoc, inv_mul_cancel₀ hz, mul_one]
  · by_cases hD : D = 0
    · have h0 : chartAt Ch ρ g U D = 0 := by
        rw [hD]
        unfold chartAt
        rw [otwist_zero', bend_zero, ocut_zero, AtomReading.op_zero]
      rw [h0, hs0.mpr hD, map_zero, zero_smul]
    · obtain ⟨-, -, c, hμ, hc⟩ := hrest hD
      have hct : t * (Matrix.trace (R.leftMul z))⁻¹ = c := by
        rw [← ht, hc, mul_assoc, mul_inv_cancel₀ hz, mul_one]
      rw [hch, hμ, hct]

variable {I : Type} {IE : BitEncoding I}

/-- **The zero test and the scaled value of a printed trace**: from a program printing a trace `t`, the program printing
whether `t = 0` and `t κ` for a fixed scalar `κ`. -/
def entryScalarPrinter (tp : Program I L.K IE (fieldBits L)) (κ : L.K) :
    Program I (Bool × L.K) IE (prodBitEncoding boolBitEncoding (fieldBits L)) :=
  ((Overlap.Doubling.zeroFlag L).comp tp).fanout (Phase.pairMulProgram L tp (constant IE (fieldBits L) κ))

theorem entryScalarPrinter_run (tp : Program I L.K IE (fieldBits L)) (κ : L.K) (i : I) :
    (entryScalarPrinter tp κ).run i = ((Overlap.Doubling.zeroFlag L).run (tp.run i), tp.run i * κ) := by
  unfold entryScalarPrinter
  rw [Program.fanout_run]
  rfl

end Scalar

section Route

open SymPlGH.Evaluation.Odd.Overlap (RawProductPair rawProductPairBits)

variable {p : ℕ} {Pp : Presentation p p} {Rp : ResiduePalette Pp} {D : FramedProductData Pp Rp} {period : ℕ}

/-- **The form of one entry at every cut with its printer** (Theorem 15.20): `EntryRouteClassInputs.FormAtEveryCut`,
and at every atom `e` a program `sc`, fixed before the input with the data at `e`, such that every input `x` of the
domain that passes the gate and is read has, for its tree density and its cap density at `e`, the block lists at the
clusters of the vertices of the tree and of the caps, the tree state fixed by the twisted readers, a zero test and a
scalar (`PrintedScalar`), printed by `sc` from the token word of `x` and the codes of its labels; at a cut `e ≤ h`, for a tree map `u` of top label one (the tree state, or the selected cup state; both have
top label one when the cap term is nonzero), the scalar is `reading(u^* u)` and the zero test decides whether `u` cut
by the root vanishes. -/
def EntryRouteClassInputs.FormAtEveryCutPrinted {I : OddRecordInputs D period}
    {hatoms : ∀ a, I.datum.IsAtomIdem a → I.datum.MinimalCentral a} (A : EntryRouteClassInputs I hatoms)
    (c₀ : (I.datum.adjoinWire A.W).Reg → I.L.K) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (vec : ι → List ℕ → ℂ),
    (∀ j, ∃ (n : ℕ) (sp : Fin n → ℕ) (par : Fin n → ℕ → ZMod 2) (M : List (Fin n)),
      Spinor.Homogeneous par (fun s : WordIdx sp M => vec j (wordIdxNats s)) ∧
        ∑ s : WordIdx sp M, star (vec j (wordIdxNats s)) * vec j (wordIdxNats s) = 1 ∧
        ∀ l, (∀ s : WordIdx sp M, wordIdxNats s ≠ l) → vec j l = 0) ∧
    ∀ e : (WireCell.lifts A.C).Atom,
      ∃ (g : (I.datum.adjoinWire A.W).Perms) (e' : (WireCell.lifts A.C).Atom)
        (S : VerShared (I.datum.adjoinWire A.W) (adjoinWire_laws I.laws A.hW))
        (K : (WireCell.lifts A.C).PassingCorner S) (_hK : (I.datum.adjoinWire A.W).prod e'.1 K.c = e'.1)
        (ρ : (WireCell.lifts A.C).AtomReading K.Ch.ty S.spin S.parity e')
        (pa : (a : Fin (I.datum.adjoinWire A.W).letters) →
          Option (Fin ((I.datum.adjoinWire A.W).readerCount a)) → Fin S.pieces)
        (ov : ∀ {d : ℕ} (_code : (I.datum.adjoinWire A.W).Perms ↪ Fin d),
          Program (List ExprToken × List (Fin d)) (RawProductPair S.pieceAlphabet S.blockCount)
            (prodBitEncoding tokensBits (listBitEncoding (finBitEncoding d)))
            (rawProductPairBits S.pieceAlphabet S.blockCount))
        (sc : ∀ {d : ℕ} (_code : (I.datum.adjoinWire A.W).Perms ↪ Fin d),
          Program (List ExprToken × List (Fin d)) ((Bool × I.L.K) × (Bool × I.L.K))
            (prodBitEncoding tokensBits (listBitEncoding (finBitEncoding d)))
            (prodBitEncoding (prodBitEncoding boolBitEncoding (fieldBits I.L))
              (prodBitEncoding boolBitEncoding (fieldBits I.L)))),
        e.1 = (I.datum.adjoinWire A.W).slotAction g *ᵥ e'.1 ∧
        (I.datum.adjoinWire A.W).prod e'.1 c₀ = e'.1 ∧ ρ.Laws ∧
        ∀ x : ShapedInput (I.datum.adjoinWire A.W), x.gate → x.IsRead → wembLetterDom A.W I.laws x →
          ∃ (hU : (S.pieceWordAt pa (x.moved g⁻¹)).map S.base = x.word) (blT blC : List (Fin S.blockCount × List ℕ))
            (bT bC : Bool) (sT sC : I.L.K),
            ((I.datum.adjoinWire A.W).termX (adjoinWire_laws I.laws A.hW) x.caps x.capLabels ≠ 0 →
              (I.datum.adjoinWire A.W).topLabel x.caps x.capLabels = 1 ∧ (I.datum.adjoinWire A.W).topLabel x.tree x.treeLabels = 1) ∧
            FormAt S K.Ch ρ g e.1 (S.pieceWordAt pa (x.moved g⁻¹))
              (cutStateDensity (adjoinWire_laws I.laws A.hW) (S.slotTwist g) e.1 (S.pieceWordAt pa (x.moved g⁻¹))
                (ocast (I.datum.adjoinWire A.W) rfl hU.symm
                  (Record.termOf (I.datum.adjoinWire A.W) (adjoinWire_laws I.laws A.hW) x.tree x.treeLabels))) blT
              (fun k => ∃ j, vec j = S.blockCoeff k) ∧
            blT.map Prod.snd = (treeVertices (I.datum.adjoinWire A.W).slotAct (x.moved g⁻¹).tree
              (x.moved g⁻¹).treeLabels).map TreeVertex.positions ∧
            ocomp (adjoinWire_laws I.laws A.hW)
                (readerWord (adjoinWire_laws I.laws A.hW) (S.slotTwist g).reader (S.pieceWordAt pa (x.moved g⁻¹)))
                (ocast (I.datum.adjoinWire A.W) rfl hU.symm
                  (Record.termOf (I.datum.adjoinWire A.W) (adjoinWire_laws I.laws A.hW) x.tree x.treeLabels)) =
              ocast (I.datum.adjoinWire A.W) rfl hU.symm
                (Record.termOf (I.datum.adjoinWire A.W) (adjoinWire_laws I.laws A.hW) x.tree x.treeLabels) ∧
            PrintedScalar S K.Ch ρ g e.1 (S.pieceWordAt pa (x.moved g⁻¹))
              (cutStateDensity (adjoinWire_laws I.laws A.hW) (S.slotTwist g) e.1 (S.pieceWordAt pa (x.moved g⁻¹))
                (ocast (I.datum.adjoinWire A.W) rfl hU.symm
                  (Record.termOf (I.datum.adjoinWire A.W) (adjoinWire_laws I.laws A.hW) x.tree x.treeLabels))) blT
              bT sT ∧
            ((I.datum.adjoinWire A.W).topLabel x.tree x.treeLabels = 1 → (I.datum.adjoinWire A.W).prod e.1 (I.datum.adjoinWire A.W).root = e.1 →
              sT = ∑ i, (I.datum.adjoinWire A.W).reading i * (I.datum.adjoinWire A.W).gramValue
                (atUnit ((I.datum.adjoinWire A.W).regAlgebra (adjoinWire_laws I.laws A.hW))
                  (ocast (I.datum.adjoinWire A.W) rfl hU.symm
                    (Record.termOf (I.datum.adjoinWire A.W) (adjoinWire_laws I.laws A.hW) x.tree x.treeLabels))) i) ∧
            ((I.datum.adjoinWire A.W).topLabel x.tree x.treeLabels = 1 → (I.datum.adjoinWire A.W).prod e.1 (I.datum.adjoinWire A.W).root = e.1 →
              (bT = true ↔ (atUnit ((I.datum.adjoinWire A.W).regAlgebra (adjoinWire_laws I.laws A.hW))
                  (ocast (I.datum.adjoinWire A.W) rfl hU.symm
                    (Record.termOf (I.datum.adjoinWire A.W) (adjoinWire_laws I.laws A.hW) x.tree x.treeLabels))) * (I.datum.adjoinWire A.W).cutMat (I.datum.adjoinWire A.W).root = 0)) ∧
            FormAt S K.Ch ρ g e.1 (S.pieceWordAt pa (x.moved g⁻¹))
              (cutCostateDensity (adjoinWire_laws I.laws A.hW) (S.slotTwist g) e.1 (S.pieceWordAt pa (x.moved g⁻¹))
                (ocast (I.datum.adjoinWire A.W) hU.symm rfl
                  (Record.termOf (I.datum.adjoinWire A.W) (adjoinWire_laws I.laws A.hW) x.caps x.capLabels))) blC
              (fun k => ∃ j, vec j = S.blockCoeff k) ∧
            (blC.map Prod.snd).reverse = (capVertices (x.moved g⁻¹).caps (x.moved g⁻¹).capLabels
              (List.range x.word.length)).reverse.map CapVertex.positions ∧
            PrintedScalar S K.Ch ρ g e.1 (S.pieceWordAt pa (x.moved g⁻¹))
              (cutCostateDensity (adjoinWire_laws I.laws A.hW) (S.slotTwist g) e.1 (S.pieceWordAt pa (x.moved g⁻¹))
                (ocast (I.datum.adjoinWire A.W) hU.symm rfl
                  (Record.termOf (I.datum.adjoinWire A.W) (adjoinWire_laws I.laws A.hW) x.caps x.capLabels))) blC
              bC sC ∧
            ((I.datum.adjoinWire A.W).topLabel x.caps x.capLabels = 1 → (I.datum.adjoinWire A.W).prod e.1 (I.datum.adjoinWire A.W).root = e.1 →
              sC = ∑ i, (I.datum.adjoinWire A.W).reading i * (I.datum.adjoinWire A.W).gramValue (atUnit ((I.datum.adjoinWire A.W).regAlgebra (adjoinWire_laws I.laws A.hW))
                  (ocomp (adjoinWire_laws I.laws A.hW)
                    (readerWord (adjoinWire_laws I.laws A.hW) (S.slotTwist g).reader (S.pieceWordAt pa (x.moved g⁻¹)))
                    (oadj (adjoinWire_laws I.laws A.hW) (ocast (I.datum.adjoinWire A.W) hU.symm rfl
                      (Record.termOf (I.datum.adjoinWire A.W) (adjoinWire_laws I.laws A.hW) x.caps x.capLabels))))) i) ∧
            ((I.datum.adjoinWire A.W).topLabel x.caps x.capLabels = 1 → (I.datum.adjoinWire A.W).prod e.1 (I.datum.adjoinWire A.W).root = e.1 →
              (bC = true ↔ (atUnit ((I.datum.adjoinWire A.W).regAlgebra (adjoinWire_laws I.laws A.hW))
                  (ocomp (adjoinWire_laws I.laws A.hW)
                    (readerWord (adjoinWire_laws I.laws A.hW) (S.slotTwist g).reader (S.pieceWordAt pa (x.moved g⁻¹)))
                    (oadj (adjoinWire_laws I.laws A.hW) (ocast (I.datum.adjoinWire A.W) hU.symm rfl
                      (Record.termOf (I.datum.adjoinWire A.W) (adjoinWire_laws I.laws A.hW) x.caps x.capLabels))))) * (I.datum.adjoinWire A.W).cutMat (I.datum.adjoinWire A.W).root = 0)) ∧
            ∀ {d : ℕ} (code : (I.datum.adjoinWire A.W).Perms ↪ Fin d),
              (∀ a, (I.datum.adjoinWire A.W).readerCount a ≤ d) →
              ∀ z : Fin (Expr.arity x.expr) → Fin d, Expr.decode code x.expr (List.ofFn z) = some (x.labels, []) →
                (ov code).run (x.expr.tokens, List.ofFn z) = (S.pieceWordAt pa (x.moved g⁻¹), (blT, blC)) ∧
                (sc code).run (x.expr.tokens, List.ofFn z) = ((bT, sT), (bC, sC))

/-- **The printer from the form at every cut** (Theorem 15.20): at the atom `e = α_g e'`, the program printing the
trace of the cut density at `e'`, composed with the relabelling by `g⁻¹`, followed by the zero test and the product with
the inverse of the trace of `e`, prints the zero test and the scalar of the tree density and of the cap density. -/
theorem EntryRouteClassInputs.FormAtEveryCut.printed {I : OddRecordInputs D period}
    {hatoms : ∀ a, I.datum.IsAtomIdem a → I.datum.MinimalCentral a} {A : EntryRouteClassInputs I hatoms}
    {c₀ : (I.datum.adjoinWire A.W).Reg → I.L.K} (h : EntryRouteClassInputs.FormAtEveryCut A c₀)
    (hs : (I.datum.adjoinWire A.W).Snake) : EntryRouteClassInputs.FormAtEveryCutPrinted A c₀ := by
  classical
  have hWl := WireCell.lifts_laws A.hC
  have hr := (I.datum.adjoinWire A.W).rdim_pos (adjoinWire_laws I.laws A.hW)
  obtain ⟨ι, hfin, vec, hvec, hall⟩ := h
  refine ⟨ι, hfin, vec, hvec, fun e => ?_⟩
  obtain ⟨g, e', S, K, hK, ρ, pa, ov, hee, hc, hρ, hx⟩ := hall e
  have hT : ∀ (d : ℕ) (code : (I.datum.adjoinWire A.W).Perms ↪ Fin d),
      ∃ program : Program (List ExprToken × List (Fin d)) I.L.K
          (prodBitEncoding tokensBits (listBitEncoding (finBitEncoding d))) (fieldBits I.L),
        (∀ a, (I.datum.adjoinWire A.W).readerCount a ≤ d) →
          ∀ (x : ShapedInput (I.datum.adjoinWire A.W)) (z : Fin (Expr.arity x.expr) → Fin d),
          ∀ hw : (S.pieceWordAt pa x).map S.base = x.word,
            Expr.decode code x.expr (List.ofFn z) = some (x.labels, []) →
            program.run (x.expr.tokens, List.ofFn z) =
              densTrace (adjoinWire_laws I.laws A.hW) K.rd e' (S.pieceWordAt pa x)
                (termOn (adjoinWire_laws I.laws A.hW) (S.pieceWordAt pa x) hw x.tree x.treeLabels) :=
    fun d code => treeDensTracePrinted_of hr hWl K.hCh K.hR K.obimod_rd (PassingCorner.rd_idem K)
      (PassingCorner.rd_adj K) hs ρ pa code
  have hC : ∀ (d : ℕ) (code : (I.datum.adjoinWire A.W).Perms ↪ Fin d),
      ∃ program : Program (List ExprToken × List (Fin d)) I.L.K
          (prodBitEncoding tokensBits (listBitEncoding (finBitEncoding d))) (fieldBits I.L),
        (∀ a, (I.datum.adjoinWire A.W).readerCount a ≤ d) →
          ∀ (x : ShapedInput (I.datum.adjoinWire A.W)) (z : Fin (Expr.arity x.expr) → Fin d),
          ∀ hw : (S.pieceWordAt pa x).map S.base = x.word,
            Expr.decode code x.expr (List.ofFn z) = some (x.labels, []) →
            program.run (x.expr.tokens, List.ofFn z) =
              densTrace (adjoinWire_laws I.laws A.hW) K.rd e' (S.pieceWordAt pa x)
                (cupOn (adjoinWire_laws I.laws A.hW) (S.pieceWordAt pa x) hw x.caps x.capLabels) :=
    fun d code => capDensTracePrinted_of hr hWl K.hCh K.hR K.obimod_rd (PassingCorner.rd_idem K)
      (PassingCorner.rd_adj K) hs ρ pa code
  choose Tt hTt using hT
  choose Tc hTc using hC
  have hz : Matrix.trace ((I.datum.adjoinWire A.W).leftMul e.1) ≠ 0 :=
    trace_leftMul_ne_zero (adjoinWire_laws I.laws A.hW) e.2.2.2.1 e.2.2.1 e.2.2.2.2.1
  let κ : I.L.K := (Matrix.trace ((I.datum.adjoinWire A.W).leftMul e.1))⁻¹
  refine ⟨g, e', S, K, hK, ρ, pa, ov, @fun d code =>
    (entryScalarPrinter ((Tt d code).comp (movedLabelsProgram code g⁻¹)) κ).fanout
      (entryScalarPrinter ((Tc d code).comp (movedLabelsProgram code g⁻¹)) κ), hee, hc, hρ, fun x hg hr' hd => ?_⟩
  obtain ⟨hU, blT, blC, htops, hFT, hpT, hprT, hRT, hZT, hFC, hpC, hRC, hZC, hov⟩ := hx x hg hr' hd
  have hU' : (S.pieceWordAt pa (x.moved g⁻¹)).map S.base = (x.moved g⁻¹).word := hU
  set dT := densTrace (adjoinWire_laws I.laws A.hW) K.rd e' (S.pieceWordAt pa (x.moved g⁻¹))
    (termOn (adjoinWire_laws I.laws A.hW) (S.pieceWordAt pa (x.moved g⁻¹)) hU'
      (x.moved g⁻¹).tree (x.moved g⁻¹).treeLabels) with hdT
  set dC := densTrace (adjoinWire_laws I.laws A.hW) K.rd e' (S.pieceWordAt pa (x.moved g⁻¹))
    (cupOn (adjoinWire_laws I.laws A.hW) (S.pieceWordAt pa (x.moved g⁻¹)) hU'
      (x.moved g⁻¹).caps (x.moved g⁻¹).capLabels) with hdC
  have htT : Matrix.trace (atUnit ((I.datum.adjoinWire A.W).regAlgebra (adjoinWire_laws I.laws A.hW))
      (cutStateDensity (adjoinWire_laws I.laws A.hW) (S.slotTwist g) e.1 (S.pieceWordAt pa (x.moved g⁻¹))
        (ocast (I.datum.adjoinWire A.W) rfl hU.symm
          (Record.termOf (I.datum.adjoinWire A.W) (adjoinWire_laws I.laws A.hW) x.tree x.treeLabels)))) = dT := by
    rw [hee]
    exact trace_cutStateDensity_moved_eq_densTrace K hK g x _ hU
  have htC : Matrix.trace (atUnit ((I.datum.adjoinWire A.W).regAlgebra (adjoinWire_laws I.laws A.hW))
      (cutCostateDensity (adjoinWire_laws I.laws A.hW) (S.slotTwist g) e.1 (S.pieceWordAt pa (x.moved g⁻¹))
        (ocast (I.datum.adjoinWire A.W) hU.symm rfl
          (Record.termOf (I.datum.adjoinWire A.W) (adjoinWire_laws I.laws A.hW) x.caps x.capLabels)))) = dC := by
    rw [hee]
    exact trace_cutCostateDensity_moved_eq_densTrace K hK g x _ hU
  have hPT := printedScalar_of_formAt hFT hz htT (Overlap.Doubling.zeroFlag_run dT)
  have hPC := printedScalar_of_formAt hFC hz htC (Overlap.Doubling.zeroFlag_run dC)
  have hsT : ∀ h1 h0, dT * κ = _ := fun h1 h0 => by rw [← htT, hRT h1 h0, mul_assoc, mul_inv_cancel₀ hz, mul_one]
  have hsC : ∀ h1 h0, dC * κ = _ := fun h1 h0 => by rw [← htC, hRC h1 h0, mul_assoc, mul_inv_cancel₀ hz, mul_one]
  refine ⟨hU, blT, blC, (Overlap.Doubling.zeroFlag I.L).run dT, (Overlap.Doubling.zeroFlag I.L).run dC,
    dT * κ, dC * κ, htops, hFT, hpT, hprT, hPT, hsT,
    fun h1 h0 => (hPT.1.trans hPT.2.1.symm).trans (by rw [hsT h1 h0]; exact (hZT).symm),
    hFC, hpC, hPC, hsC, fun h1 h0 => (hPC.1.trans hPC.2.1.symm).trans (by rw [hsC h1 h0]; exact (hZC).symm),
    @fun d code hrd z hz' => ⟨hov code hrd z hz', ?_⟩⟩
  · obtain ⟨z', hrun, hz''⟩ := movedLabelsProgram_input code hrd g⁻¹ x z hz'
    rw [Program.fanout_run, entryScalarPrinter_run, entryScalarPrinter_run, Program.comp_run, Program.comp_run, hrun,
      hTt d code hrd (x.moved g⁻¹) z' hU' hz'', hTc d code hrd (x.moved g⁻¹) z' hU' hz'']

/-- **The form of one entry at every cut with its printer** (Theorem 15.20): `EntryRouteClassInputs.FormAtEveryCutPrinted`
holds at every atom `c₀` of the scalars passing the embedded letters read as one, when the datum with the wire adjoined
has the snake identities and standard bends and the datum has the root scalar law. -/
theorem EntryRouteClassInputs.entryForm_atEveryCut_printed {I : OddRecordInputs D period}
    {hatoms : ∀ a, I.datum.IsAtomIdem a → I.datum.MinimalCentral a} (A : EntryRouteClassInputs I hatoms)
    {c₀ : (I.datum.adjoinWire A.W).Reg → I.L.K}
    (hc₀ : ((WireCell.lifts A.C).scalarLetterAlgebra (WireCell.lifts_laws A.hC) (Set.range wemb)).IsAtom c₀)
    (hζ : ∑ i, (I.datum.adjoinWire A.W).reading i * c₀ i = 1) (hs : (I.datum.adjoinWire A.W).Snake)
    (hb : (I.datum.adjoinWire A.W).StandardBends) (hRS : I.datum.RootScalarAt I.laws) :
    EntryRouteClassInputs.FormAtEveryCutPrinted A c₀ :=
  (EntryRouteClassInputs.entryForm_atEveryCut A hc₀ hζ hs hb hRS).printed hs

/-- **Theorem 15.20 with its printer**: at every record frame of the codes of the verification component, the fused
record inputs `I` have inputs `A` of the route at the class corners and an atom `c₀` of the scalars passing the embedded
letters read as one, and at every such atom the form of one entry holds at every cut, with one finite list, the printed
block lists and the printed zero tests and scalars (`EntryRouteClassInputs.FormAtEveryCutPrinted`). -/
theorem entryForm_atEveryCut_printed {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P}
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
        ∑ i, (I.datum.adjoinWire A.W).reading i * c₀ i = 1 → EntryRouteClassInputs.FormAtEveryCutPrinted A c₀ := by
  intro I
  obtain ⟨hsn, hbe, ⟨A⟩⟩ := nonempty_entryRouteClassInputs_atFrames C hs finite roots pair S cell N Np hN R' X E CL PF hF
  exact ⟨A, exists_scalarLetterAtom_reads (W := WireCell.lifts A.C) (WireCell.lifts_laws A.hC) (Set.range wemb),
    fun c₀ hc₀ hζ => EntryRouteClassInputs.entryForm_atEveryCut_printed A hc₀ hζ (adjoinWire_snake hsn A.hW)
      (adjoinWire_standardBends hbe A.hW) hF.rootScalar⟩

end Route

end SymPlGH.Paper.EntryForm
