module

public import SymPlGH.Evaluation.Odd.Record.R.RNatCapTestInputsRoute
public import SymPlGH.Evaluation.Odd.Record.Atom.AtomFamilyCutInputs
public import SymPlGH.Evaluation.Odd.Record.Wire.WireSlotShared
public import SymPlGH.Evaluation.Odd.Record.Wire.WireSpineWindows
public import SymPlGH.Evaluation.Odd.Record.PhysElemLawsAtomAt

/-!
# The data of the cap tests at `R⁺` from an atom of the scalars passing the embedded letters

Lemmas 15.17 and 15.23.

At the datum `R⁺ = R.adjoinWire W` with whole lifts whose scalar algebra the field splits, take an atom `c` below the
root of the scalars passing the embedded letters read by `ζ` as `1` (Section 15: `c` an atom of `C♮`, `e = h c = c`),
shared data of the verification with its pieces over the embedded letters and orthogonal readers
over each letter, and lawful local charts of its readers cut by `c` (`CapFrameBase`). Then:

* the cut `e = h c` is read as `1`, since `ζ` is a character of the centre with `ζ(h) = 1` (`CapFrameBase.hζ`);
* the window comparison at `e` holds (`trace_spineWin_cut_eq_wemb`, `c` passing every letter of `R`);
* the laws of the window at the atoms below `c` and below `e` hold (`CapFrameBase.windowLaws`): the cut readers are
  idempotent self-adjoint bimodule maps, orthogonal over each letter (`cutReaders_orth`), the atoms below a scalar
  passing the embedded letters are closed under their paths (`closedBelow_of_letterCentralOn`), and the transport
  laws hold
  (`atomTransport_of`);
* an atom reached through a piece lies under the left support of its chart (`prod_leftSupp_of_reach_ne`).

With lawful readings at the atoms below `c`, the data of the prefix tests at the atoms below `e`, the window states,
and the programs of the kernel test at these readings (`CapFrameTests`), the data of the cap tests at `R⁺` follow
(`CapFrameTests.toInputs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Codes
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum RecordDatum.WholeLifts
open Bend (readAll)

local notation "TKL" => listBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))
local notation "NB" => natBitEncoding
local notation "BB" => boolBitEncoding

section Parts

variable {p : ℕ} {P : Presentation p p} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}

/-- **The base data of the cap tests at `R⁺`** (Section 15): whole lifts with their laws,
the field splitting their scalar algebra; shared data of the verification with algebraic block
coefficients, its pieces over the embedded letters and its readers orthogonal over each letter, the reader counts
within the codes and the pieces of the letters of `R` over them; an atom `c` of the scalars passing the embedded
letters read as `1`, whose cut `h c` of the root is a scalar of the whole lifts; and lawful local charts of the readers
cut by `c` passing the whole lifts. -/
structure CapFrameBase (I : OddRecordInputs D period) (W : I.datum.WireLetters) (hWl : W.Laws) : Type 1 where
  Wh : (I.datum.adjoinWire W).WholeLifts (adjoinWire_laws I.laws hWl)
  hW : Wh.Laws
  hsplit : Wh.Split
  V : VerShared (I.datum.adjoinWire W) (adjoinWire_laws I.laws hWl)
  ha : V.BlockCoeffAlgebraic
  hemb : ∀ a, V.base a ∈ Set.range wemb
  horth : ∀ (a a' : Fin V.pieces) (hb : V.base a' = V.base a), a ≠ a' →
    ocomp (adjoinWire_laws I.laws hWl) (V.reader a)
      (ocast (I.datum.adjoinWire W) (congrArg (fun x => [x]) hb) (congrArg (fun x => [x]) hb) (V.reader a')) = 0
  hr : ∀ a, (I.datum.adjoinWire W).readerCount a ≤ I.d
  pieceAt : (b : Fin I.datum.letters) → Option (Fin (I.datum.readerCount b)) → Fin V.pieces
  hpb : ∀ b o, V.base (pieceAt b o) = wemb b
  pa : (b : Fin (I.datum.letters + 2)) → Option (Fin ((I.datum.adjoinWire W).readerCount b)) → Fin V.pieces
  hpa : ∀ b o, pa (wemb b) o = pieceAt b o
  c : I.datum.Reg → I.L.K
  hc : (Wh.scalarLetterAlgebra hW (Set.range wemb)).IsAtom c
  hζc : ∑ i, I.datum.reading i * c i = 1
  heS : Wh.Scalar (I.datum.prod I.datum.root c)
  Ch : Wh.LocalCharts (cutReaders (I.datum.adjoinWire W) c V.reader)
  hC : Ch.Laws
  hRd : Wh.ReaderLaws (cutReaders (I.datum.adjoinWire W) c V.reader)

namespace CapFrameBase

variable {I : OddRecordInputs D period} {W : I.datum.WireLetters} {hWl : W.Laws} (B : CapFrameBase I W hWl)

/-- The atom `c` is a scalar of the whole lifts. -/
theorem hcS : B.Wh.Scalar B.c := B.hc.1.2

/-- The atom `c` is idempotent. -/
theorem hcc : I.datum.prod B.c B.c = B.c := B.hc.2.2.1

/-- The atom `c` is self-adjoint. -/
theorem hcs : (I.datum.adjoinWire W).star B.c = B.c := B.hc.2.1

/-- The atom `c` is central on the embedded letters. -/
theorem hc_l : (I.datum.adjoinWire W).LetterCentralOn (adjoinWire_laws I.laws hWl) (Set.range wemb) B.c := B.hc.1.1

/-- The atom `c` is central. -/
theorem hcC : (I.datum.adjoinWire W).IsCentral B.c := B.hc.1.1.1

/-- **The atom passes the readers of the pieces**, which lie over the embedded letters. -/
theorem hc_rd (a : Fin B.V.pieces) :
    ocut (I.datum.adjoinWire W) B.c (B.V.reader a) = rcut (adjoinWire_laws I.laws hWl) B.c (B.V.reader a) :=
  ocut_eq_rcut_of_letterCentralOn B.hc_l (fun b hb => by rw [List.mem_singleton.mp hb]; exact B.hemb a) _
    (B.V.obimod_reader a)

/-- The atom passes every letter of the datum. -/
theorem hcR : I.datum.LetterCentral I.laws B.c := letterCentral_of_range_wemb I.laws hWl B.hc_l

/-- **The cut `e = h c` is read as `1`**: `ζ` is a character of the centre with `ζ(h) = 1`. -/
theorem hζ : ∑ i, I.datum.reading i * rootCut I B.c i = 1 := by
  show ∑ i, I.datum.reading i * I.datum.prod I.datum.root B.c i = 1
  rw [I.laws.reading_mul _ _ I.laws.root_central B.hcR.1, I.laws.reading_root, one_mul, B.hζc]

/-- **The window comparison at the cut** (Lemma 15.23, `trace_spineWin_cut_eq_wemb`). -/
theorem hwin (hs : I.datum.Snake) (hb : I.datum.StandardBends) (hRS : I.datum.RootScalarAt I.laws)
    {w : List (Fin (I.datum.letters + 2))} (t : Expr (I.datum.adjoinWire W).signature [] w)
    (c' : Expr (I.datum.adjoinWire W).signature w []) (hd : WembDom W I.laws I.datum.IsLetterCap t c')
    (ℓ ℓ' : Expr.Labels (I.datum.adjoinWire W).Perms (I.datum.adjoinWire W).readerCount
      (Expr.comp (readAll t) c')) (n : ℕ)
    (h1 : (I.datum.adjoinWire W).topLabel _ ℓ = 1) (h2 : (I.datum.adjoinWire W).topLabel _ ℓ' = 1) :
    (I.datum.adjoinWire W).rootMat.trace *
        Matrix.trace ((I.datum.adjoinWire W).spineWin (adjoinWire_laws I.laws hWl) (rootCut I B.c)
            (Expr.comp (readAll t) c') ℓ n *
          (I.datum.adjoinWire W).spineWin (adjoinWire_laws I.laws hWl) (rootCut I B.c)
            (Expr.comp (readAll t) c') ℓ' n) =
      ((I.datum.adjoinWire W).cutMat (rootCut I B.c)).trace *
        Matrix.trace ((I.datum.adjoinWire W).spineWin (adjoinWire_laws I.laws hWl) (I.datum.adjoinWire W).root
            (Expr.comp (readAll t) c') ℓ n *
          (I.datum.adjoinWire W).spineWin (adjoinWire_laws I.laws hWl) (I.datum.adjoinWire W).root
            (Expr.comp (readAll t) c') ℓ' n) :=
  trace_spineWin_cut_eq_wemb W I.laws hWl hs hb hRS (star_root_of_laws I.laws) B.hcR B.hcc t c' hd ℓ ℓ' n h1 h2

end CapFrameBase

/-- **The base data of the cap tests at `R⁺` at a corner passing the readers** (Section 15): as
`CapFrameBase`, with the corner `c` a central self-adjoint idempotent scalar passing the readers
of the pieces in place of an atom passing the embedded letters. -/
structure CapFrameBasePass (I : OddRecordInputs D period) (W : I.datum.WireLetters) (hWl : W.Laws) : Type 1 where
  Wh : (I.datum.adjoinWire W).WholeLifts (adjoinWire_laws I.laws hWl)
  hW : Wh.Laws
  hsplit : Wh.Split
  V : VerShared (I.datum.adjoinWire W) (adjoinWire_laws I.laws hWl)
  ha : V.BlockCoeffAlgebraic
  horth : ∀ (a a' : Fin V.pieces) (hb : V.base a' = V.base a), a ≠ a' →
    ocomp (adjoinWire_laws I.laws hWl) (V.reader a)
      (ocast (I.datum.adjoinWire W) (congrArg (fun x => [x]) hb) (congrArg (fun x => [x]) hb) (V.reader a')) = 0
  hr : ∀ a, (I.datum.adjoinWire W).readerCount a ≤ I.d
  pieceAt : (b : Fin I.datum.letters) → Option (Fin (I.datum.readerCount b)) → Fin V.pieces
  hpb : ∀ b o, V.base (pieceAt b o) = wemb b
  pa : (b : Fin (I.datum.letters + 2)) → Option (Fin ((I.datum.adjoinWire W).readerCount b)) → Fin V.pieces
  hpa : ∀ b o, pa (wemb b) o = pieceAt b o
  c : I.datum.Reg → I.L.K
  hcC : (I.datum.adjoinWire W).IsCentral c
  hcc : I.datum.prod c c = c
  hcs : (I.datum.adjoinWire W).star c = c
  hcS : Wh.Scalar c
  hc_rd : ∀ a, ocut (I.datum.adjoinWire W) c (V.reader a) = rcut (adjoinWire_laws I.laws hWl) c (V.reader a)
  Ch : Wh.LocalCharts (cutReaders (I.datum.adjoinWire W) c V.reader)
  hC : Ch.Laws
  hRd : Wh.ReaderLaws (cutReaders (I.datum.adjoinWire W) c V.reader)

/-- **The base data at an atom passing the embedded letters pass the readers** (`CapFrameBase.hc_rd`). -/
def CapFrameBase.toPass {I : OddRecordInputs D period} {W : I.datum.WireLetters} {hWl : W.Laws}
    (B : CapFrameBase I W hWl) : CapFrameBasePass I W hWl where
  Wh := B.Wh
  hW := B.hW
  hsplit := B.hsplit
  V := B.V
  ha := B.ha
  horth := B.horth
  hr := B.hr
  pieceAt := B.pieceAt
  hpb := B.hpb
  pa := B.pa
  hpa := B.hpa
  c := B.c
  hcC := B.hcC
  hcc := B.hcc
  hcs := B.hcs
  hcS := B.hcS
  hc_rd := B.hc_rd
  Ch := B.Ch
  hC := B.hC
  hRd := B.hRd

namespace CapFrameBasePass

variable {I : OddRecordInputs D period} {W : I.datum.WireLetters} {hWl : W.Laws} (B : CapFrameBasePass I W hWl)

/-- **The corner passes the readers cut by it.** -/
theorem hc_rc (a : Fin B.V.pieces) :
    ocut (I.datum.adjoinWire W) B.c (cutReaders (I.datum.adjoinWire W) B.c B.V.reader a) =
      rcut (adjoinWire_laws I.laws hWl) B.c (cutReaders (I.datum.adjoinWire W) B.c B.V.reader a) := by
  show ocut (I.datum.adjoinWire W) B.c (ocut (I.datum.adjoinWire W) B.c (B.V.reader a)) =
    rcut (adjoinWire_laws I.laws hWl) B.c (ocut (I.datum.adjoinWire W) B.c (B.V.reader a))
  rw [rcut_ocut (adjoinWire_laws I.laws hWl) B.hcC, ← B.hc_rd a, ocut_ocut (adjoinWire_laws I.laws hWl)]

/-- The readers cut by `c` are bimodule maps. -/
theorem hrb : ∀ a, (I.datum.adjoinWire W).OBimod (adjoinWire_laws I.laws hWl)
    (cutReaders (I.datum.adjoinWire W) B.c B.V.reader a) :=
  obimod_cutReaders B.hcC B.V.obimod_reader

/-- **The atoms below a scalar passing the cut readers are closed under their paths** (`trm_le_of_passes`). -/
theorem closed {h : I.datum.Reg → I.L.K}
    (hh : ∀ a, ocut (I.datum.adjoinWire W) h (cutReaders (I.datum.adjoinWire W) B.c B.V.reader a) =
      rcut (adjoinWire_laws I.laws hWl) h (cutReaders (I.datum.adjoinWire W) B.c B.V.reader a))
    (hhS : B.Wh.Scalar h) (hhs : (I.datum.adjoinWire W).star h = h) (hhh : (I.datum.adjoinWire W).prod h h = h) :
    ClosedBelow B.Wh (cutReaders (I.datum.adjoinWire W) B.c B.V.reader) h :=
  trm_le_of_passes hhS hhs hhh hh

/-- **The laws of the window at the atoms below a scalar passing the cut readers** (Section 15). -/
theorem windowLaws (hs : I.datum.Snake) (hb : I.datum.StandardBends) {h : I.datum.Reg → I.L.K}
    (hh : ∀ a, ocut (I.datum.adjoinWire W) h (cutReaders (I.datum.adjoinWire W) B.c B.V.reader a) =
      rcut (adjoinWire_laws I.laws hWl) h (cutReaders (I.datum.adjoinWire W) B.c B.V.reader a))
    (hhS : B.Wh.Scalar h) (hhs : (I.datum.adjoinWire W).star h = h) (hhh : (I.datum.adjoinWire W).prod h h = h) :
    WindowLawsFused B.Wh B.V B.Ch h where
  hW := B.hW
  hC := B.hC
  hR := B.hRd
  hrb := B.hrb
  hri := cutReaders_idem B.hcC B.hcc B.V.obimod_reader B.V.reader_idem
  hra := cutReaders_adj B.hcC B.V.obimod_reader B.hcs B.V.oadj_reader
  horth := cutReaders_orth B.hcC B.V.obimod_reader B.horth
  snake := adjoinWire_snake hs hWl
  hb := adjoinWire_standardBends hb hWl
  hsplit := B.hsplit
  hclose := B.closed hh hhS hhs hhh
  hT := atomTransport_of B.hW B.hC B.hRd B.hrb (cutReaders_idem B.hcC B.hcc B.V.obimod_reader B.V.reader_idem)
    (cutReaders_adj B.hcC B.V.obimod_reader B.hcs B.V.oadj_reader) (adjoinWire_snake hs hWl)

/-- **An atom reached through a piece lies under the left support of its chart.** -/
theorem hlsupp (hs : I.datum.Snake) :
    ∀ (a : Fin B.V.pieces) (e : B.Wh.Atom),
      B.Wh.reach (cutReaders (I.datum.adjoinWire W) B.c B.V.reader) a e ≠ none →
      (I.datum.adjoinWire W).prod e.1 (B.Ch.leftSupp a) = e.1 :=
  fun a e h => prod_leftSupp_of_reach_ne (V := B.V) B.hW B.hC (adjoinWire_snake hs hWl) B.hRd B.hrb a e h

/-- The window laws at the atoms below `c`. -/
abbrev hL (hs : I.datum.Snake) (hb : I.datum.StandardBends) : WindowLawsFused B.Wh B.V B.Ch B.c :=
  B.windowLaws hs hb B.hc_rc B.hcS B.hcs B.hcc

end CapFrameBasePass


/-- **The tests of the cap tests at `R⁺`** (Section 15): lawful readings at the atoms below `c`, the
data of the prefix tests at the atoms below `e = h c`, the window states at the atoms below `c` for the letter caps
of `R⁺` with the pairs `pairAt`, and the programs deciding the pairings of the window densities. -/
structure CapFrameTestsPass {I : OddRecordInputs D period} {W : I.datum.WireLetters} {hWl : W.Laws}
    (B : CapFrameBasePass I W hWl) (hs : I.datum.Snake) (hb : I.datum.StandardBends) : Type 1 where
  ρ : ∀ i : AtomsBelow B.Wh B.c, B.Wh.AtomReading B.Ch.ty B.V.spin B.V.parity i.1
  hρ : ∀ i, (ρ i).Laws
  data : ∀ i : AtomsBelow B.Wh (rootCut I B.c),
    WholeLifts.AtomPrefixData W I.laws hWl I.datum.IsLetterCap B.Ch I.code B.hr B.pa i.1 B.c
  pairAt : AtomsBelow B.Wh B.c → AtomsBelow B.Wh B.c → List (Fin B.V.pieces) →
    (e : Expr (I.datum.adjoinWire W).signature [] []) →
    Expr.Labels (I.datum.adjoinWire W).Perms (I.datum.adjoinWire W).readerCount e → ℕ →
    Overlap.RawProductPair B.V.pieceAlphabet B.V.blockCount
  hst : ∀ a, B.V.CapWindowStatesAt (windowReadingFused B.Wh B.V B.Ch B.c (B.hL hs hb) ρ hρ)
    (leftOfSel (wembSel W (I.datum.pieceOfTable B.pieceAt)))
    (wembSel W (I.datum.pieceOfTable B.pieceAt)) (WembDom W I.laws I.datum.IsLetterCap) pairAt
    (I.datum.adjoinWire W).IsLetterCap a
  qp : AtomsBelow B.Wh B.c → AtomsBelow B.Wh B.c → AtomsBelow B.Wh B.c →
    Program ((ℕ × (List ExprToken × List (Fin I.d))) × List (Fin I.d)) Bool
      (prodBitEncoding (prodBitEncoding NB (prodBitEncoding TKL (listBitEncoding (finBitEncoding I.d))))
        (listBitEncoding (finBitEncoding I.d))) BB
  hqp : ∀ {w : List (Fin (I.datum.letters + 2))} (t : Expr (I.datum.adjoinWire W).signature [] w)
    (c' : Expr (I.datum.adjoinWire W).signature w []), WembDom W I.laws I.datum.IsLetterCap t c' →
    ∀ (ℓ ℓ' : Expr.Labels (I.datum.adjoinWire W).Perms (I.datum.adjoinWire W).readerCount
      (Expr.comp (readAll t) c')) (j : ℕ), j < (I.datum.adjoinWire W).capCount c' →
      (I.datum.adjoinWire W).topLabel _ ℓ = 1 → (I.datum.adjoinWire W).topLabel _ ℓ' = 1 →
      (I.datum.adjoinWire W).lastLab (Expr.comp (readAll t) c') ℓ (j + 1) = 1 →
      (I.datum.adjoinWire W).lastLab (Expr.comp (readAll t) c') ℓ' (j + 1) = 1 → ∀ a a' k : AtomsBelow B.Wh B.c,
      (I.datum.adjoinWire W).prod a.1.1 (rootCut I B.c) = a.1.1 →
      (I.datum.adjoinWire W).prod a'.1.1 (rootCut I B.c) = a'.1.1 →
      (∃ s, (I.datum.adjoinWire W).spineNZ (adjoinWire_laws I.laws hWl) (Expr.comp (readAll t) c') ℓ
        ((I.datum.adjoinWire W).cutStart a.1.1 s) (j + 1)) →
      (∃ s, (I.datum.adjoinWire W).spineNZ (adjoinWire_laws I.laws hWl) (Expr.comp (readAll t) c') ℓ'
        ((I.datum.adjoinWire W).cutStart a'.1.1 s) (j + 1)) →
      trmBelow (B.hL hs hb).hclose a (leftOfSel (wembSel W (I.datum.pieceOfTable B.pieceAt))
        (Expr.comp (readAll t) c') ℓ j) = some k →
      trmBelow (B.hL hs hb).hclose a' (leftOfSel (wembSel W (I.datum.pieceOfTable B.pieceAt))
        (Expr.comp (readAll t) c') ℓ' j) = some k →
      B.V.capWindowPiecesOf (wembSel W (I.datum.pieceOfTable B.pieceAt) (readAll t) ℓ.2.1)
          (Expr.comp (readAll t) c') ℓ j =
        B.V.capWindowPiecesOf (wembSel W (I.datum.pieceOfTable B.pieceAt) (readAll t) ℓ'.2.1)
          (Expr.comp (readAll t) c') ℓ' j →
      (((qp a a' k).run ((j, ((Expr.comp (readAll t) c').tokens, Expr.encode I.code B.hr _ ℓ)),
          Expr.encode I.code B.hr _ ℓ') = true) ↔
        ∑ s, ∑ s', star (windowDensityC (S := B.V.pieceAlphabet) B.V.blockCoeff
            (pairAt a k (leftOfSel (wembSel W (I.datum.pieceOfTable B.pieceAt))
              (Expr.comp (readAll t) c') ℓ j) (Expr.comp (readAll t) c') ℓ j) (capWindowPos _ ℓ j)
            (B.V.capWindowPiecesOf (wembSel W (I.datum.pieceOfTable B.pieceAt) (readAll t) ℓ.2.1)
              (Expr.comp (readAll t) c') ℓ j) s s') *
          windowDensityC (S := B.V.pieceAlphabet) B.V.blockCoeff
            (pairAt a' k (leftOfSel (wembSel W (I.datum.pieceOfTable B.pieceAt))
              (Expr.comp (readAll t) c') ℓ' j) (Expr.comp (readAll t) c') ℓ' j) (capWindowPos _ ℓ' j)
            (B.V.capWindowPiecesOf (wembSel W (I.datum.pieceOfTable B.pieceAt) (readAll t) ℓ.2.1)
              (Expr.comp (readAll t) c') ℓ j) s s' ≠ 0)

/-- **The data of the cap tests at `R⁺` from the base data and the tests** (Lemma 15.23): the cut
`e = h c` read as `1`, the window comparison at `e`, the window laws at the atoms below `c`, the left supports at the
reached atoms, the readings below `c`, and the letter caps of `R⁺`. -/
def CapFrameTestsPass.toInputs {I : OddRecordInputs D period} {W : I.datum.WireLetters} {hWl : W.Laws}
    {B : CapFrameBasePass I W hWl} {hs : I.datum.Snake} {hb : I.datum.StandardBends}
    (heS : B.Wh.Scalar (I.datum.prod I.datum.root B.c)) (hζ : ∑ i, I.datum.reading i * rootCut I B.c i = 1)
    (hwin : ∀ {w : List (Fin (I.datum.letters + 2))} (t : Expr (I.datum.adjoinWire W).signature [] w)
      (c' : Expr (I.datum.adjoinWire W).signature w []), WembDom W I.laws I.datum.IsLetterCap t c' →
      ∀ (ℓ ℓ' : Expr.Labels (I.datum.adjoinWire W).Perms (I.datum.adjoinWire W).readerCount
        (Expr.comp (readAll t) c')) (n : ℕ),
        (I.datum.adjoinWire W).topLabel _ ℓ = 1 → (I.datum.adjoinWire W).topLabel _ ℓ' = 1 →
        (I.datum.adjoinWire W).rootMat.trace *
            Matrix.trace ((I.datum.adjoinWire W).spineWin (adjoinWire_laws I.laws hWl) (rootCut I B.c)
                (Expr.comp (readAll t) c') ℓ n *
              (I.datum.adjoinWire W).spineWin (adjoinWire_laws I.laws hWl) (rootCut I B.c)
                (Expr.comp (readAll t) c') ℓ' n) =
          ((I.datum.adjoinWire W).cutMat (rootCut I B.c)).trace *
            Matrix.trace ((I.datum.adjoinWire W).spineWin (adjoinWire_laws I.laws hWl) (I.datum.adjoinWire W).root
                (Expr.comp (readAll t) c') ℓ n *
              (I.datum.adjoinWire W).spineWin (adjoinWire_laws I.laws hWl) (I.datum.adjoinWire W).root
                (Expr.comp (readAll t) c') ℓ' n))
    (T : CapFrameTestsPass B hs hb) : RNatCapFrameInputs I W hWl where
  Wh := B.Wh
  hW := B.hW
  V := B.V
  ha := B.ha
  hr := B.hr
  pieceAt := B.pieceAt
  pa := B.pa
  hpa := B.hpa
  c := B.c
  hcS := B.hcS
  hcc := B.hcc
  heS := heS
  hζ := hζ
  hwin := hwin
  Ch := B.Ch
  hC := B.hC
  hRd := B.hRd
  hlsupp := B.hlsupp hs
  hread := fun e he => ⟨T.ρ ⟨e, he⟩, T.hρ ⟨e, he⟩⟩
  data := T.data
  hL := B.hL hs hb
  ρ := T.ρ
  hρ := T.hρ
  Q := (I.datum.adjoinWire W).IsLetterCap
  hPQ := fun _ hk => isLetterCap_wembCoupon W hk
  pairAt := T.pairAt
  hst := T.hst
  qp := T.qp
  hqp := T.hqp

/-- **The tests of the cap tests at the base data of an atom** (`CapFrameTestsPass` at `CapFrameBase.toPass`). -/
abbrev CapFrameTests {I : OddRecordInputs D period} {W : I.datum.WireLetters} {hWl : W.Laws}
    (B : CapFrameBase I W hWl) (hs : I.datum.Snake) (hb : I.datum.StandardBends) : Type 1 :=
  CapFrameTestsPass B.toPass hs hb

/-- **The data of the cap tests at `R⁺` from the base data of an atom and the tests.** -/
def CapFrameTests.toInputs {I : OddRecordInputs D period} {W : I.datum.WireLetters} {hWl : W.Laws}
    {B : CapFrameBase I W hWl} {hs : I.datum.Snake} {hb : I.datum.StandardBends} (hRS : I.datum.RootScalarAt I.laws)
    (T : CapFrameTests B hs hb) : RNatCapFrameInputs I W hWl :=
  CapFrameTestsPass.toInputs (B := B.toPass) B.heS B.hζ (B.hwin hs hb hRS) T

end Parts

end SymPlGH.Evaluation.Odd.Record
