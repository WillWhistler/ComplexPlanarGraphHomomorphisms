module

public import SymPlGH.Evaluation.Odd.Record.R.RNatCapTestsOf
public import SymPlGH.Evaluation.Odd.Record.Cap.CapSameStates
public import SymPlGH.Evaluation.Odd.Record.Whole.WholePrefixLaws
public import SymPlGH.Evaluation.Odd.Record.WindowFusedReading
public import SymPlGH.Evaluation.Odd.Record.LetterAtoms
public import SymPlGH.Evaluation.Odd.Record.Cap.CapWindowCut
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeDictionary
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeLiftsAvail
public import SymPlGH.Evaluation.Odd.Record.PhaseActionWhole
public import SymPlGH.Evaluation.Odd.Record.Wire.WirePrinters
public import SymPlGH.Evaluation.Odd.Record.LegsX.FusedMates
public import SymPlGH.Evaluation.Odd.Record.LegsX.FusedWire
public import SymPlGH.Evaluation.Odd.Record.LegsX.FusedBendSys

@[expose] public section

attribute [local simp] Function.swap

/-!
# The inputs of the cap tests at the fused datum of every record frame

Lemmas 15.17 and 15.23.

At the fused datum `R` of a record frame, with the wire `V` of Lemma 15.17 adjoined (`R⁺ = R.adjoinWire W`), the cap
tests are computed at the cut `e = h c` of the root `h` by an atom `c` of the scalar algebra passing the physical
letters, read by `ζ` as `1`: the readers of the shared data, whose pieces lie over the embedded letters, are cut by
`c`, the cut `e` is the sum of the atoms below it (`exists_sum_atomsBelow`), the prefix test is the
disjunction over these atoms and the kernel test is decided from the window states at the same atoms
(`exists_kpProgram_of_states`).

* `adjoinWire_pivotalBends'`: the pivotal relation of the bends at `R⁺` from the one at `R` and the one of the wire.
* `RNatCapFrameInputs`: the data at `R⁺` that the two tests consume.
* `rootAtomPrefixInputs_of`, `rootKernelWembInputs_of`: the inputs of the two tests from these data.
* `rnatCapTestInputs_of`: the inputs of the cap tests at every record frame.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Even.Record (pointReaders)
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum RecordDatum.WholeLifts
open Bend (IsFlatTreeState readAll)

local notation "TKL" => listBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))
local notation "NB" => natBitEncoding
local notation "BB" => boolBitEncoding

/-! ## The pivotal bends at the datum with the wire -/

section Pivotal

variable {L : ExactFieldPresentation} {R : RecordDatum L} (W : R.WireLetters)

/-- **The bends of the datum with the wire are pivotal** when those of the datum are and the caps of the wire letters
are the adjoints of the cups of their duals. -/
theorem adjoinWire_pivotalBends' (hp : R.PivotalBends')
    (hw : HEq ((R.adjoinWire W).cap wireDual) ((R.adjoinWire W).adj ((R.adjoinWire W).cup RecordDatum.wire)))
    (hw' : HEq ((R.adjoinWire W).cap RecordDatum.wire) ((R.adjoinWire W).adj ((R.adjoinWire W).cup wireDual))) :
    (R.adjoinWire W).PivotalBends' := by
  refine ⟨fun a => ?_, fun a => ?_⟩
  · refine Fin.cases rfl (Fin.cases rfl fun b => ?_) a
    show wemb (R.dual (R.dual b)) = wemb b
    rw [hp.1 b]
  · refine Fin.cases hw (Fin.cases hw' fun b => ?_) a
    exact hp.2 b

/-! ## The letters of the spine at the images of the shaped inputs -/

end Pivotal


/-! ## The cut readers of distinct pieces over one letter -/

/-- **The cut readers of distinct pieces over the same letter are orthogonal** when the readers are. -/
theorem cutReaders_orth {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {p : ℕ}
    {base : Fin p → Fin R.letters} {rd : R.PieceReaders base} {c : R.Reg → L.K} (hc : R.IsCentral c)
    (hrb : ∀ a, R.OBimod laws (rd a))
    (horth : ∀ (a a' : Fin p) (hb : base a' = base a), a ≠ a' →
      ocomp laws (rd a) (ocast R (congrArg (fun x => [x]) hb) (congrArg (fun x => [x]) hb) (rd a')) = 0)
    (a a' : Fin p) (hb : base a' = base a) (hne : a ≠ a') :
    ocomp laws (cutReaders R c rd a)
      (ocast R (congrArg (fun x => [x]) hb) (congrArg (fun x => [x]) hb) (cutReaders R c rd a')) = 0 := by
  show ocomp laws (ocut R c (rd a)) (ocast R _ _ (ocut R c (rd a'))) = 0
  rw [← ocut_ocast, ← ocut_ocomp, ocomp_ocut_right laws hc _ _ (hrb a).1 (hrb a).2.1, ocut_ocut laws,
    horth a a' hb hne, ocut_zero]

namespace ResolvedChargedData

variable {qP : ℕ} {P : Presentation qP qP} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {slots : σ → ℕ} {k : ℕ}
  {Fr : ResolvedFrame (SlotPerm slots) k} {Lt : ResolvedLetters Fr (2 * period) (fun _ => qP)}
  {letterSort : Fin (2 * period) → σ}
  {lrd : (a : Fin (2 * period)) → Fin (slots (letterSort a)) → Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  (X : ResolvedChargedData D period Fr Lt letterSort lrd) (srt : Fin 2 → X.base.sorts)
  (reader : ∀ k, Fin (X.base.slots (srt k)) →
    Matrix (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf k))
      (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf k)) X.L.K)

section Sys

variable (rs : (k : Fin 2) → ReaderSystem X.base.slots (srt k))
  (rdr : ∀ k, Fin (rs k).n →
    Matrix (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf k))
      (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf k)) X.L.K)

/-- **The wire of Lemma 15.17 read at the bend datum of the fused datum with a reader system.** -/
abbrev fusedBendWireSys (s : Bool) :
    ((X.fusedSys srt rs rdr).bendDatum (X.fused_dual_dualSys srt rs rdr)).WireLetters :=
  (X.fusedWireSys srt rs rdr s).toBend (X.fused_dual_dualSys srt rs rdr)

/-- The fused bend wire of a reader system on a side satisfies the wire laws. -/
theorem fusedBendWire_lawsSys (s : Bool) : (X.fusedBendWireSys srt rs rdr s).Laws :=
  WireLetters.Laws.toBend (X.fused_dual_dualSys srt rs rdr) (X.fusedWire_lawsSys srt rs rdr s)

/-- **The caps of the wire letters are the adjoints of the cups of their duals**, with a reader system:
the cups and caps of the charged datum are the coordinate pairings (`chargedResolvedLift_cup_genuine`,
`chargedResolvedLift_cap_genuine`). -/
theorem fusedBendWire_capsSys (s : Bool) :
    HEq ((((X.fusedSys srt rs rdr).bendDatum (X.fused_dual_dualSys srt rs rdr)).adjoinWire
        (X.fusedBendWireSys srt rs rdr s)).cap wireDual)
      ((((X.fusedSys srt rs rdr).bendDatum (X.fused_dual_dualSys srt rs rdr)).adjoinWire
        (X.fusedBendWireSys srt rs rdr s)).adj ((((X.fusedSys srt rs rdr).bendDatum
          (X.fused_dual_dualSys srt rs rdr)).adjoinWire (X.fusedBendWireSys srt rs rdr s)).cup RecordDatum.wire)) ∧
    HEq ((((X.fusedSys srt rs rdr).bendDatum (X.fused_dual_dualSys srt rs rdr)).adjoinWire
        (X.fusedBendWireSys srt rs rdr s)).cap RecordDatum.wire)
      ((((X.fusedSys srt rs rdr).bendDatum (X.fused_dual_dualSys srt rs rdr)).adjoinWire
        (X.fusedBendWireSys srt rs rdr s)).adj ((((X.fusedSys srt rs rdr).bendDatum
          (X.fused_dual_dualSys srt rs rdr)).adjoinWire (X.fusedBendWireSys srt rs rdr s)).cup wireDual)) := by
  have hcup := chargedResolvedLift_cup_genuine period (recordPresentation D X.ι) (recordPalette D period X.ι)
    X.fields X.block X.invRoot X.seed letterSort Fr Lt lrd X.h X.e X.L X.f X.conj X.hf
  have hcap := chargedResolvedLift_cap_genuine period (recordPresentation D X.ι) (recordPalette D period X.ι)
    X.fields X.block X.invRoot X.seed letterSort Fr Lt lrd X.h X.e X.L X.f X.conj X.hf
  constructor <;> refine heq_of_eq ?_ <;> ext ⟨⟩ ⟨y, x, ⟨⟩⟩
  · change _ = X.conj ((((X.fusedSys srt rs rdr).bendDatum (X.fused_dual_dualSys srt rs rdr)).adjoinWire
      (X.fusedBendWireSys srt rs rdr s)).cup RecordDatum.wire (y, (x, ())) ())
    erw [hcap, hcup]
    split_ifs with h1 h2 h2
    · exact (map_one X.conj).symm
    · exact absurd (Fin.ext (congrArg Fin.val h1).symm) h2
    · exact absurd (Fin.ext (congrArg Fin.val h2).symm) h1
    · exact (map_zero X.conj).symm
  · change _ = X.conj ((((X.fusedSys srt rs rdr).bendDatum (X.fused_dual_dualSys srt rs rdr)).adjoinWire
      (X.fusedBendWireSys srt rs rdr s)).cup wireDual (y, (x, ())) ())
    erw [hcap, hcup]
    split_ifs with h1 h2 h2
    · exact (map_one X.conj).symm
    · exact absurd (Fin.ext (congrArg Fin.val h1).symm) h2
    · exact absurd (Fin.ext (congrArg Fin.val h2).symm) h1
    · exact (map_zero X.conj).symm

end Sys

end ResolvedChargedData

/-! ## The data of the cap tests at `R⁺` -/

section Inputs

variable {p : ℕ} {P : Presentation p p} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}

/-- The cut `e = h c` of the root by `c`. -/
abbrev rootCut (I : OddRecordInputs D period) (c : I.datum.Reg → I.L.K) : I.datum.Reg → I.L.K :=
  I.datum.prod I.datum.root c

/-- **The data of the cap tests at `R⁺`** (Section 15): the whole lifts, the
shared data of the verification, an idempotent scalar `c` of the whole lifts with `h c` a scalar, `ζ(h c) = 1` and the
trace ratio of the windows at `e = h c`, the charts of the readers cut by `c` with their laws, a reading at every atom
below `c`, the data of the prefix test at the atoms below `e`, the laws of the window at the atoms below `e` with their
readings, the window states there, and the programs of the kernel test on the windows. -/
structure RNatCapFrameInputs (I : OddRecordInputs D period) (W : I.datum.WireLetters) (hWl : W.Laws) : Type 1 where
  Wh : (I.datum.adjoinWire W).WholeLifts (adjoinWire_laws I.laws hWl)
  hW : Wh.Laws
  V : VerShared (I.datum.adjoinWire W) (adjoinWire_laws I.laws hWl)
  ha : V.BlockCoeffAlgebraic
  hr : ∀ a, (I.datum.adjoinWire W).readerCount a ≤ I.d
  pieceAt : (b : Fin I.datum.letters) → Option (Fin (I.datum.readerCount b)) → Fin V.pieces
  pa : (b : Fin (I.datum.letters + 2)) → Option (Fin ((I.datum.adjoinWire W).readerCount b)) → Fin V.pieces
  hpa : ∀ b o, pa (wemb b) o = pieceAt b o
  c : I.datum.Reg → I.L.K
  hcS : Wh.Scalar c
  hcc : I.datum.prod c c = c
  heS : Wh.Scalar (I.datum.prod I.datum.root c)
  hζ : ∑ i, I.datum.reading i * rootCut I c i = 1
  hwin : ∀ {w : List (Fin (I.datum.letters + 2))} (t : Expr (I.datum.adjoinWire W).signature [] w)
    (c' : Expr (I.datum.adjoinWire W).signature w []), WembDom W I.laws I.datum.IsLetterCap t c' →
    ∀ (ℓ ℓ' : Expr.Labels (I.datum.adjoinWire W).Perms (I.datum.adjoinWire W).readerCount
      (Expr.comp (readAll t) c')) (n : ℕ),
      (I.datum.adjoinWire W).topLabel _ ℓ = 1 → (I.datum.adjoinWire W).topLabel _ ℓ' = 1 →
      (I.datum.adjoinWire W).rootMat.trace *
          Matrix.trace ((I.datum.adjoinWire W).spineWin (adjoinWire_laws I.laws hWl) (rootCut I c)
              (Expr.comp (readAll t) c') ℓ n *
            (I.datum.adjoinWire W).spineWin (adjoinWire_laws I.laws hWl) (rootCut I c)
              (Expr.comp (readAll t) c') ℓ' n) =
        ((I.datum.adjoinWire W).cutMat (rootCut I c)).trace *
          Matrix.trace ((I.datum.adjoinWire W).spineWin (adjoinWire_laws I.laws hWl) (I.datum.adjoinWire W).root
              (Expr.comp (readAll t) c') ℓ n *
            (I.datum.adjoinWire W).spineWin (adjoinWire_laws I.laws hWl) (I.datum.adjoinWire W).root
              (Expr.comp (readAll t) c') ℓ' n)
  Ch : Wh.LocalCharts (cutReaders (I.datum.adjoinWire W) c V.reader)
  hC : Ch.Laws
  hRd : Wh.ReaderLaws (cutReaders (I.datum.adjoinWire W) c V.reader)
  hlsupp : ∀ (a : Fin V.pieces) (e : Wh.Atom), Wh.reach (cutReaders (I.datum.adjoinWire W) c V.reader) a e ≠ none →
    (I.datum.adjoinWire W).prod e.1 (Ch.leftSupp a) = e.1
  hread : ∀ e : Wh.Atom, I.datum.prod e.1 c = e.1 → ∃ ρ : Wh.AtomReading Ch.ty V.spin V.parity e, ρ.Laws
  data : ∀ i : AtomsBelow Wh (rootCut I c),
    WholeLifts.AtomPrefixData W I.laws hWl I.datum.IsLetterCap Ch I.code hr pa i.1 c
  hL : WindowLawsFused Wh V Ch c
  ρ : ∀ i : AtomsBelow Wh c, Wh.AtomReading Ch.ty V.spin V.parity i.1
  hρ : ∀ i, (ρ i).Laws
  Q : Fin (I.datum.adjoinWire W).signature.coupons → Prop
  hPQ : ∀ k, I.datum.IsLetterCap k → Q (wembCoupon W k)
  pairAt : AtomsBelow Wh c → AtomsBelow Wh c → List (Fin V.pieces) →
    (e : Expr (I.datum.adjoinWire W).signature [] []) →
    Expr.Labels (I.datum.adjoinWire W).Perms (I.datum.adjoinWire W).readerCount e → ℕ →
    Overlap.RawProductPair V.pieceAlphabet V.blockCount
  hst : ∀ a, V.CapWindowStatesAt (windowReadingFused Wh V Ch c hL ρ hρ)
    (leftOfSel (wembSel W (I.datum.pieceOfTable pieceAt)))
    (wembSel W (I.datum.pieceOfTable pieceAt)) (WembDom W I.laws I.datum.IsLetterCap) pairAt Q a
  qp : AtomsBelow Wh c → AtomsBelow Wh c → AtomsBelow Wh c →
    Program ((ℕ × (List ExprToken × List (Fin I.d))) × List (Fin I.d)) Bool
      (prodBitEncoding (prodBitEncoding NB (prodBitEncoding TKL (listBitEncoding (finBitEncoding I.d))))
        (listBitEncoding (finBitEncoding I.d))) BB
  hqp : ∀ {w : List (Fin (I.datum.letters + 2))} (t : Expr (I.datum.adjoinWire W).signature [] w)
    (c' : Expr (I.datum.adjoinWire W).signature w []), WembDom W I.laws I.datum.IsLetterCap t c' →
    ∀ (ℓ ℓ' : Expr.Labels (I.datum.adjoinWire W).Perms (I.datum.adjoinWire W).readerCount
      (Expr.comp (readAll t) c')) (j : ℕ), j < (I.datum.adjoinWire W).capCount c' →
      (I.datum.adjoinWire W).topLabel _ ℓ = 1 → (I.datum.adjoinWire W).topLabel _ ℓ' = 1 →
      (I.datum.adjoinWire W).lastLab (Expr.comp (readAll t) c') ℓ (j + 1) = 1 →
      (I.datum.adjoinWire W).lastLab (Expr.comp (readAll t) c') ℓ' (j + 1) = 1 → ∀ a a' k : AtomsBelow Wh c,
      (I.datum.adjoinWire W).prod a.1.1 (rootCut I c) = a.1.1 →
      (I.datum.adjoinWire W).prod a'.1.1 (rootCut I c) = a'.1.1 →
      (∃ s, (I.datum.adjoinWire W).spineNZ (adjoinWire_laws I.laws hWl) (Expr.comp (readAll t) c') ℓ
        ((I.datum.adjoinWire W).cutStart a.1.1 s) (j + 1)) →
      (∃ s, (I.datum.adjoinWire W).spineNZ (adjoinWire_laws I.laws hWl) (Expr.comp (readAll t) c') ℓ'
        ((I.datum.adjoinWire W).cutStart a'.1.1 s) (j + 1)) →
      trmBelow hL.hclose a (leftOfSel (wembSel W (I.datum.pieceOfTable pieceAt))
        (Expr.comp (readAll t) c') ℓ j) = some k →
      trmBelow hL.hclose a' (leftOfSel (wembSel W (I.datum.pieceOfTable pieceAt))
        (Expr.comp (readAll t) c') ℓ' j) = some k →
      V.capWindowPiecesOf (wembSel W (I.datum.pieceOfTable pieceAt) (readAll t) ℓ.2.1)
          (Expr.comp (readAll t) c') ℓ j =
        V.capWindowPiecesOf (wembSel W (I.datum.pieceOfTable pieceAt) (readAll t) ℓ'.2.1)
          (Expr.comp (readAll t) c') ℓ' j →
      (((qp a a' k).run ((j, ((Expr.comp (readAll t) c').tokens, Expr.encode I.code hr _ ℓ)),
          Expr.encode I.code hr _ ℓ') = true) ↔
        ∑ s, ∑ s', star (windowDensityC (S := V.pieceAlphabet) V.blockCoeff
            (pairAt a k (leftOfSel (wembSel W (I.datum.pieceOfTable pieceAt))
              (Expr.comp (readAll t) c') ℓ j) (Expr.comp (readAll t) c') ℓ j) (capWindowPos _ ℓ j)
            (V.capWindowPiecesOf (wembSel W (I.datum.pieceOfTable pieceAt) (readAll t) ℓ.2.1)
              (Expr.comp (readAll t) c') ℓ j) s s') *
          windowDensityC (S := V.pieceAlphabet) V.blockCoeff
            (pairAt a' k (leftOfSel (wembSel W (I.datum.pieceOfTable pieceAt))
              (Expr.comp (readAll t) c') ℓ' j) (Expr.comp (readAll t) c') ℓ' j) (capWindowPos _ ℓ' j)
            (V.capWindowPiecesOf (wembSel W (I.datum.pieceOfTable pieceAt) (readAll t) ℓ.2.1)
              (Expr.comp (readAll t) c') ℓ j) s s' ≠ 0)

namespace RNatCapFrameInputs

variable {I : OddRecordInputs D period} {W : I.datum.WireLetters} {hWl : W.Laws} (A : RNatCapFrameInputs I W hWl)

/-- **The cut `e = h c` is a nonzero self-adjoint central idempotent below the root, a scalar of the whole lifts.** -/
theorem rootCut_laws :
    I.datum.IsCentral (rootCut I A.c) ∧ I.datum.prod (rootCut I A.c) (rootCut I A.c) = rootCut I A.c ∧
      I.datum.prod I.datum.root (rootCut I A.c) = rootCut I A.c ∧ I.datum.star (rootCut I A.c) = rootCut I A.c ∧
      rootCut I A.c ≠ 0 ∧ A.Wh.Scalar (rootCut I A.c) := by
  obtain ⟨heC, hee, heh⟩ := prod_root_cut I.laws A.hcS.1 A.hcc
  refine ⟨heC, hee, heh, star_eq_of_centralIdem I.laws heC hee, fun h0 => ?_, A.heS⟩
  have h := A.hζ
  rw [h0] at h
  simp at h

/-- **The atoms below the cut**, summing to it (`exists_sum_atomsBelow`). -/
def atoms : Finset (AtomsBelow A.Wh (rootCut I A.c)) :=
  Classical.choose (exists_sum_atomsBelow A.rootCut_laws.2.2.2.2.2 A.rootCut_laws.2.2.2.1 A.rootCut_laws.2.1)

/-- The root cut is the sum of the atoms. -/
theorem sum_atoms : rootCut I A.c = ∑ a ∈ A.atoms, a.1.1 :=
  Classical.choose_spec
    (exists_sum_atomsBelow A.rootCut_laws.2.2.2.2.2 A.rootCut_laws.2.2.2.1 A.rootCut_laws.2.1)

/-- The cut `c` is self-adjoint. -/
theorem star_c : (I.datum.adjoinWire W).star A.c = A.c :=
  star_eq_of_centralIdem (adjoinWire_laws I.laws hWl) A.hcS.1 A.hcc

/-- **The data of the prefix tests at the atoms below the cut** (Section 15), at the readers
cut by `c`. -/
def prefixInputs (hs : I.datum.Snake) (hb : I.datum.StandardBends) (hp : (I.datum.adjoinWire W).PivotalBends') :
    RootAtomPrefixInputs I :=
  haveI := A.Wh.finite_atom
  have hrb := obimod_cutReaders A.hcS.1 A.V.obimod_reader
  have hri := cutReaders_idem A.hcS.1 A.hcc A.V.obimod_reader A.V.reader_idem
  have hra := cutReaders_adj A.hcS.1 A.V.obimod_reader A.star_c A.V.oadj_reader
  have hs' := adjoinWire_snake hs hWl
  { W := W
    hWl := hWl
    Wh := A.Wh
    V := A.V
    rd := cutReaders (I.datum.adjoinWire W) A.c A.V.reader
    Ch := A.Ch
    hW := A.hW
    hC := A.hC
    hRd := A.hRd
    hrb := hrb
    hri := hri
    hra := hra
    snake := hs'
    hb := adjoinWire_standardBends hb hWl
    hp := hp
    hlsupp := A.hlsupp
    z := A.c
    hT := transportFacts_of A.hW A.hC A.hRd hrb hri hra hs'
    hw3 := w3Facts_of A.hW A.hC A.hRd hrb hri hra hs'
    hrf := readingFacts_of A.hW A.hC A.hRd hrb hri hra hs' A.c A.hread
    fin := Fintype.ofFinite _
    ha := A.ha
    hr := A.hr
    pieceAt := A.pieceAt
    pa := A.pa
    hpa := A.hpa
    e := rootCut I A.c
    heC := A.rootCut_laws.1
    hee := A.rootCut_laws.2.1
    heh := A.rootCut_laws.2.2.1
    he0 := A.rootCut_laws.2.2.2.2.1
    ι := A.atoms
    finι := inferInstance
    M := Fintype.card A.atoms
    eι := Fintype.equivFin A.atoms
    atomOf := fun i => i.1.1
    hsum := (Finset.sum_coe_sort A.atoms fun a => a.1.1).trans A.sum_atoms.symm
    hle := fun i => by rw [prod_comm_of_central A.rootCut_laws.1]; exact i.1.2
    data := fun i => A.data i.1 }

/-- **The prefix test at the atoms below the cut as a program**, from the data of the prefix tests. -/
theorem exists_atomsPrefixProgram (hs : I.datum.Snake) (hb : I.datum.StandardBends)
    (hp : (I.datum.adjoinWire W).PivotalBends') :
    ∃ pt : Program ((ℕ × (List ExprToken × List (Fin I.d))) × ℕ) Bool
      (prodBitEncoding (prodBitEncoding NB (prodBitEncoding TKL (listBitEncoding (finBitEncoding I.d)))) NB) BB,
      ∀ {w : List (Fin (I.datum.letters + 2))} (t : Expr (I.datum.adjoinWire W).signature [] w)
        (c' : Expr (I.datum.adjoinWire W).signature w []), WembDom W I.laws I.datum.IsLetterCap t c' →
        ∀ (ℓ : Expr.Labels (I.datum.adjoinWire W).Perms (I.datum.adjoinWire W).readerCount
          (Expr.comp (readAll t) c')) (n : ℕ),
          n ≤ (I.datum.adjoinWire W).capCount c' → (I.datum.adjoinWire W).topLabel _ ℓ = 1 →
          (I.datum.adjoinWire W).lastLab (Expr.comp (readAll t) c') ℓ (n + 1) = 1 → ∀ i : A.atoms,
            (pt.run ((n, ((Expr.comp (readAll t) c').tokens, Expr.encode I.code A.hr _ ℓ)),
                (Fintype.equivFin A.atoms i).val) = true ↔
              ∃ s, (I.datum.adjoinWire W).spineNZ (adjoinWire_laws I.laws hWl) (Expr.comp (readAll t) c') ℓ
                ((I.datum.adjoinWire W).cutStart i.1.1.1 s) (n + 1)) := by
  let B := A.prefixInputs hs hb hp
  let _ : Fintype B.Wh.Atom := B.fin
  let _ : Fintype B.ι := B.finι
  exact WholeLifts.exists_atomPrefixProgram B.W I.laws B.hWl I.datum.IsLetterCap B.hW B.hC B.hRd B.hrb B.hri B.hra
    B.snake B.hb B.hp B.hlsupp B.hT B.hw3 B.hrf (fun _ hk => hk) B.ha I.code B.hr B.pieceAt B.pa B.hpa B.eι
    B.atomOf
    B.data

include A in
/-- **The kernel test at the root** (Section 15): from the window states at the atoms below the cut,
the trace ratio of the cut (`trace_spineWin_cut_eq`), the prefix tests at the atoms, the printers of the left word and
the window, and the tests of the pairings. -/
theorem nonempty_kernelInputs (hs : I.datum.Snake) (hb : I.datum.StandardBends)
    (hp : (I.datum.adjoinWire W).PivotalBends') : Nonempty (RootKernelWembInputs I) := by
  classical
  have : Finite A.Wh.Atom := A.Wh.finite_atom
  have : Fintype (windowReadingFused A.Wh A.V A.Ch A.c A.hL A.ρ A.hρ).Atom :=
    @Fintype.ofFinite (AtomsBelow A.Wh A.c) inferInstance
  have hec : I.datum.prod (rootCut I A.c) A.c = rootCut I A.c := by
    show I.datum.prod (I.datum.prod I.datum.root A.c) A.c = I.datum.prod I.datum.root A.c
    rw [I.datum.prod_assoc I.laws, A.hcc]
  let emb := atomsBelowMap (W := A.Wh) hec
  have hs' := adjoinWire_snake hs hWl
  have hb' := adjoinWire_standardBends hb hWl
  have hself := star_root_of_laws (adjoinWire_laws I.laws hWl)
  have hroot0 : I.datum.root ≠ 0 := fun h0 => A.rootCut_laws.2.2.2.2.1 (by
    show I.datum.prod I.datum.root A.c = 0
    rw [h0]
    ext i
    simp [RecordDatum.prod])
  have hρ₀ : (I.datum.adjoinWire W).rootMat.trace ≠ 0 :=
    trace_cutMat_ne_zero (adjoinWire_laws I.laws hWl) hself (adjoinWire_laws I.laws hWl).root_idem hroot0
  have hρ₁ : ((I.datum.adjoinWire W).cutMat (rootCut I A.c)).trace ≠ 0 :=
    trace_cutMat_ne_zero (adjoinWire_laws I.laws hWl) A.rootCut_laws.2.2.2.1 A.rootCut_laws.2.1
      A.rootCut_laws.2.2.2.2.1
  obtain ⟨pt, hpt⟩ := A.exists_atomsPrefixProgram hs hb hp
  obtain ⟨lp, hlp⟩ := exists_leftPrinter_wemb W I.laws I.datum.IsLetterCap I.code A.hr A.pieceAt
  obtain ⟨wp, hwp⟩ := exists_windowPrinter_wemb W I.laws I.datum.IsLetterCap I.code A.hr A.pieceAt
  let eA : AtomsBelow A.Wh A.c → ℕ := fun a =>
    if h : ∃ b ∈ A.atoms, b.1 = a.1 then (Fintype.equivFin A.atoms ⟨h.choose, h.choose_spec.1⟩).val else 0
  obtain ⟨kp, hkp⟩ := VerShared.exists_kpProgram_of_states
    (windowReadingFused A.Wh A.V A.Ch A.c A.hL A.ρ A.hρ) hs' hb' hself (A.atoms.map emb) (rootCut I A.c)
    A.rootCut_laws.2.2.2.1 A.rootCut_laws.2.1 (A.sum_atoms.trans (Finset.sum_map A.atoms emb fun a => a.1.1).symm)
    (leftOfSel (wembSel W (I.datum.pieceOfTable A.pieceAt))) (wembSel W (I.datum.pieceOfTable A.pieceAt))
    (WembDom W I.laws I.datum.IsLetterCap) A.pairAt A.Q (fun a _ => A.hst a)
    (I.datum.adjoinWire W).rootMat.trace ((I.datum.adjoinWire W).cutMat (rootCut I A.c)).trace hρ₀ hρ₁
    (fun t c' hdom _ _ _ _ ℓ ℓ' j _ h1 h2 _ _ => A.hwin t c' hdom ℓ ℓ' (j + 1) h1 h2)
    I.code A.hr pt eA
    (fun t c' hdom _ _ _ _ ℓ j hj htop hlast a ha => by
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp ha
      have hex : ∃ b' ∈ A.atoms, b'.1 = (emb b).1 := ⟨b, hb, rfl⟩
      have e1 : eA (emb b) = (Fintype.equivFin A.atoms ⟨b, hb⟩).val := by
        show (if h : ∃ b' ∈ A.atoms, b'.1 = (emb b).1 then
          (Fintype.equivFin A.atoms ⟨h.choose, h.choose_spec.1⟩).val else 0) = _
        rw [dite_eq_left_of_eq_true (eq_true hex)]
        exact congrArg (fun x => (Fintype.equivFin A.atoms x).val)
          (Subtype.ext (Subtype.ext hex.choose_spec.2))
      have h := hpt t c' hdom ℓ j hj.le htop hlast ⟨b, hb⟩
      rw [← e1] at h
      exact h)
    lp (fun t c' hdom _ _ _ _ ℓ j _ _ _ => hlp t c' hdom ℓ j)
    wp (fun t c' hdom _ _ _ _ ℓ j _ _ _ => (hwp t c' hdom ℓ j).trans rfl)
    A.qp (fun t c' hdom _ _ _ _ ℓ ℓ' j hj h1 h2 h3 h4 a ha a' ha' k hs₁ hs₂ hk hk' hwin =>
      A.hqp t c' hdom ℓ ℓ' j hj h1 h2 h3 h4 a a' k
        (by obtain ⟨b, -, rfl⟩ := Finset.mem_map.mp ha; exact b.2)
        (by obtain ⟨b, -, rfl⟩ := Finset.mem_map.mp ha'; exact b.2) hs₁ hs₂ hk hk' hwin)
  exact ⟨{
    W := W
    hWl := hWl
    hr := A.hr
    kp := kp
    hkp := fun t c' hdom ℓ ℓ' j hj h1 h2 h3 h4 _ _ => by
      obtain ⟨ht, hc, hn, hu⟩ := shapes_of_wembDom W I.laws hWl A.hPQ hdom
      exact hkp t c' hdom ht hc hn hu ℓ ℓ' j hj h1 h2 h3 h4 }⟩

end RNatCapFrameInputs

end Inputs

/-! ## The inputs of the cap tests at every record frame -/

/-- **The inputs of the cap tests at every record frame** (Lemma 15.23): from the data of the
cap tests at `R⁺` at the fused datum of every record frame, with the wire of Lemma 15.17 on a shore. -/
theorem rnatCapTestInputs_of
    (h : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)), 1 < s → ∀ finite : C.HasFiniteRawType, D.ConjugationRoots →
        ∀ (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (N : FrobNewCodes S) (Np : N.Placement), RNatCodes cell Np →
          ∀ {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
            (X : ResolvedChargedData D (2 ^ s) R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
              (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
            (E : X.ExtendedReaders) {q' : ℕ}
            (CL : RecordCodeLegs (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum
              (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).laws q')
            (PF : PhysicalFrame (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum q'),
            RNatFrameFacts cell Np R' (cell.cellFrameSlot N Cd false cell.lastSlotL)
                (cell.cellFrameSlot N Cd true cell.lastSlotR) X E CL PF →
              ∃ sh : Bool, Nonempty (RNatCapFrameInputs (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws)
                (X.fusedBendWireSys E.srt E.rs E.readerL sh) (X.fusedBendWire_lawsSys E.srt E.rs E.readerL sh))) :
    RNatCapTestInputs where
  prefixTests := by
    intro q P Rp D s C hs finite roots pair _ _ S cell N Np hN Cd k' R' X E q' CL PF hF
    obtain ⟨sh, ⟨A⟩⟩ := h C hs finite roots pair S cell N Np hN R' X E CL PF hF
    exact ⟨A.prefixInputs (X.fusedBend_snakeSys E.srt E.rs E.readerL) hF.bends
      (adjoinWire_pivotalBends' _ (X.fusedBend_pivotalBends'Sys E.srt E.rs E.readerL)
        (X.fusedBendWire_capsSys E.srt E.rs E.readerL sh).1
        (X.fusedBendWire_capsSys E.srt E.rs E.readerL sh).2)⟩
  kernelTests := by
    intro q P Rp D s C hs finite roots pair _ _ S cell N Np hN Cd k' R' X E q' CL PF hF
    obtain ⟨sh, ⟨A⟩⟩ := h C hs finite roots pair S cell N Np hN R' X E CL PF hF
    exact A.nonempty_kernelInputs (X.fusedBend_snakeSys E.srt E.rs E.readerL) hF.bends
      (adjoinWire_pivotalBends' _ (X.fusedBend_pivotalBends'Sys E.srt E.rs E.readerL)
        (X.fusedBendWire_capsSys E.srt E.rs E.readerL sh).1
        (X.fusedBendWire_capsSys E.srt E.rs E.readerL sh).2)

end SymPlGH.Evaluation.Odd.Record
