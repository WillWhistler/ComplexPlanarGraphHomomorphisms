module

public import SymPlGH.Evaluation.Odd.Record.CompiledChoiceInputs
public import SymPlGH.Evaluation.Odd.Record.Cap.CapTestsAtoms
public import SymPlGH.Evaluation.Odd.Record.Cap.CapPrefixProgram
public import SymPlGH.Evaluation.Odd.Record.WembTestsDown

/-!
# The cap tests at every record frame of the codes of the verification component

See Section 15.

At the fused datum `R` of a record frame the two tests of the cap order are computed at `R⁺ = R.adjoinWire W` on the
images of the shaped inputs of `R`:

* the prefix test: the data of the prefix test at every atom of finitely many atoms of `R⁺` summing to a cut `e` of the
  root (`RootAtomPrefixInputs`) give a program testing the prefix at every atom (`exists_atomPrefixProgram`), carried
  down to `R` (`exists_prefixProgram_of_wemb`), and the test at the root by the disjunction over the atoms
  (`exists_rootPrefixProgram`);
* the kernel test: a program deciding the kernel at the root at `R⁺` on the images (`RootKernelWembInputs`), carried
  down to `R` (`exists_kernelProgram_of_wemb`).

With the natural letter caps of the compilation, the scalar at the root and the self-adjoint root, these are the
programs of the cap tests of the compilation (`capTestPhysPrograms_of`), at every record frame
(`rnatCapTests_of_inputs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Even.Record (pointReaders)
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum
open Bend (IsFlatTreeState readAll)

local notation "TKL" => listBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))
local notation "NB" => natBitEncoding
local notation "BB" => boolBitEncoding

/-! ## The inputs at `R⁺` at the fused datum -/

section Inputs

variable {p : ℕ} {P : Presentation p p} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}

/-- **The data of the prefix tests at the atoms below a cut of the root** of the fused datum, at
`R⁺` (Section 15): the wire letters, the whole lifts, the shared data of the verification, the readers of the
pieces and the charts at `R⁺` with their facts, a table of pieces at `R⁺` extending that of the letters of `R`,
a cut `e` of the root, finitely many atoms of `R⁺` summing to `e`, and the data of the prefix test at each atom. -/
structure RootAtomPrefixInputs (I : OddRecordInputs D period) : Type 1 where
  W : I.datum.WireLetters
  hWl : W.Laws
  Wh : (I.datum.adjoinWire W).WholeLifts (adjoinWire_laws I.laws hWl)
  V : VerShared (I.datum.adjoinWire W) (adjoinWire_laws I.laws hWl)
  rd : (I.datum.adjoinWire W).PieceReaders V.base
  Ch : Wh.LocalCharts rd
  hW : Wh.Laws
  hC : Ch.Laws
  hRd : Wh.ReaderLaws rd
  hrb : ∀ a, (I.datum.adjoinWire W).OBimod (adjoinWire_laws I.laws hWl) (rd a)
  hri : ∀ a, ocomp (adjoinWire_laws I.laws hWl) (rd a) (rd a) = rd a
  hra : ∀ a, oadj (adjoinWire_laws I.laws hWl) (rd a) = rd a
  snake : (I.datum.adjoinWire W).Snake
  hb : (I.datum.adjoinWire W).StandardBends
  hp : (I.datum.adjoinWire W).PivotalBends'
  hlsupp : ∀ (a : Fin V.pieces) (e : Wh.Atom), Wh.reach rd a e ≠ none →
    (I.datum.adjoinWire W).prod e.1 (Ch.leftSupp a) = e.1
  z : (I.datum.adjoinWire W).Reg → I.L.K
  hT : WholeLifts.TransportFacts Ch
  hw3 : WholeLifts.W3Facts Ch
  hrf : WholeLifts.ReadingFacts Ch z
  fin : Fintype Wh.Atom
  ha : V.BlockCoeffAlgebraic
  hr : ∀ a, (I.datum.adjoinWire W).readerCount a ≤ I.d
  pieceAt : (b : Fin I.datum.letters) → Option (Fin (I.datum.readerCount b)) → Fin V.pieces
  pa : (b : Fin (I.datum.letters + 2)) → Option (Fin ((I.datum.adjoinWire W).readerCount b)) → Fin V.pieces
  hpa : ∀ b o, pa (wemb b) o = pieceAt b o
  e : I.datum.Reg → I.L.K
  heC : I.datum.IsCentral e
  hee : I.datum.prod e e = e
  heh : I.datum.prod I.datum.root e = e
  he0 : e ≠ 0
  ι : Type
  finι : Fintype ι
  M : ℕ
  eι : ι ≃ Fin M
  atomOf : ι → Wh.Atom
  hsum : ∑ i, (atomOf i).1 = e
  hle : ∀ i, I.datum.prod e (atomOf i).1 = (atomOf i).1
  data : ∀ i, WholeLifts.AtomPrefixData W I.laws hWl I.datum.IsLetterCap Ch I.code hr pa (atomOf i) z

/-- **The kernel test at the root of the fused datum at `R⁺`** (for Lemma 15.23): a program deciding, on the images of
the shaped inputs with letter caps, whether the kernel of the two passed states before a cap at the root vanishes. -/
structure RootKernelWembInputs (I : OddRecordInputs D period) : Type where
  W : I.datum.WireLetters
  hWl : W.Laws
  hr : ∀ a, (I.datum.adjoinWire W).readerCount a ≤ I.d
  kp : Program ((ℕ × (List ExprToken × List (Fin I.d))) × List (Fin I.d)) Bool
      (prodBitEncoding (prodBitEncoding NB (prodBitEncoding TKL (listBitEncoding (finBitEncoding I.d))))
        (listBitEncoding (finBitEncoding I.d))) BB
  hkp : ∀ {w : List (Fin (I.datum.letters + 2))} (t : Expr (I.datum.adjoinWire W).signature [] w)
      (c : Expr (I.datum.adjoinWire W).signature w []), WembDom W I.laws I.datum.IsLetterCap t c →
      ∀ (ℓ ℓ' : Expr.Labels (I.datum.adjoinWire W).Perms (I.datum.adjoinWire W).readerCount
        (Expr.comp (readAll t) c)) (j : ℕ),
        j < (I.datum.adjoinWire W).capCount c → (I.datum.adjoinWire W).topLabel _ ℓ = 1 →
        (I.datum.adjoinWire W).topLabel _ ℓ' = 1 →
        (I.datum.adjoinWire W).lastLab (Expr.comp (readAll t) c) ℓ (j + 1) = 1 →
        (I.datum.adjoinWire W).lastLab (Expr.comp (readAll t) c) ℓ' (j + 1) = 1 →
        (∃ s, (I.datum.adjoinWire W).spineNZ (adjoinWire_laws I.laws hWl) (Expr.comp (readAll t) c) ℓ
          ((I.datum.adjoinWire W).rootStart s) (j + 1)) →
        (∃ s, (I.datum.adjoinWire W).spineNZ (adjoinWire_laws I.laws hWl) (Expr.comp (readAll t) c) ℓ'
          ((I.datum.adjoinWire W).rootStart s) (j + 1)) →
        (kp.run ((j, ((Expr.comp (readAll t) c).tokens, Expr.encode I.code hr _ ℓ)), Expr.encode I.code hr _ ℓ') =
            true ↔
          (∑ s, ∑ s', (I.datum.adjoinWire W).spineK0 (adjoinWire_laws I.laws hWl) (Expr.comp (readAll t) c) ℓ
            ((I.datum.adjoinWire W).rootStart s) ℓ' ((I.datum.adjoinWire W).rootStart s') (j + 1)) ≠ 0)

end Inputs

/-! ## The cap tests at every record frame -/

/-- **The inputs of the cap tests at every record frame of the codes of the verification component**
(Section 15): the data of the prefix tests and the kernel test at `R⁺` at the fused datum of every record frame
rooted below the cell's position. -/
structure RNatCapTestInputs : Prop where
  prefixTests : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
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
            Nonempty (RootAtomPrefixInputs (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws))
  kernelTests : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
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
            Nonempty (RootKernelWembInputs (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws))

/-- **The cap tests at every record frame from the inputs at `R⁺`** (Lemma 15.23). -/
theorem rnatCapTests_of_inputs (h : RNatCapTestInputs) : RNatCapTests := by
  intro q P Rp D s C hs finite roots pair _ _ S cell N Np hN Cd k' R' X E q' CL PF hF
  obtain ⟨A⟩ := h.prefixTests C hs finite roots pair S cell N Np hN R' X E CL PF hF
  obtain ⟨K⟩ := h.kernelTests C hs finite roots pair S cell N Np hN R' X E CL PF hF
  have hrs : (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum.RootScalarAt
      (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).laws := hF.rootScalar
  have hself := star_root_of_laws (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).laws
  have hcaps := X.rnatCompilation_naturalSys E.srt E.rs E.readerL E.readerLaws
  have hQ := X.rnatCompilation_letterCapsSys E.srt E.rs E.readerL E.readerLaws
  set I := X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws
  let _ : Fintype A.Wh.Atom := A.fin
  let _ : Fintype A.ι := A.finι
  obtain ⟨pt₀, hpt₀⟩ := WholeLifts.exists_atomPrefixProgram A.W I.laws A.hWl I.datum.IsLetterCap A.hW A.hC A.hRd
    A.hrb A.hri A.hra A.snake A.hb A.hp A.hlsupp A.hT A.hw3 A.hrf (fun _ hk => hk) A.ha I.code A.hr A.pieceAt A.pa A.hpa
    A.eι A.atomOf A.data
  obtain ⟨pt, hpt⟩ := exists_prefixProgram_of_wemb A.W I.laws A.hWl I.datum.IsLetterCap I.code A.hr A.eι
    (fun i => (A.atomOf i).1) pt₀ hpt₀
  obtain ⟨rp, hrp⟩ := exists_rootPrefixProgram I hrs hself A.heC A.hee A.heh A.he0 A.eι (fun i => (A.atomOf i).1)
    A.hsum A.hle pt hpt
  obtain ⟨kp, hkp⟩ := exists_kernelProgram_of_wemb K.W I.laws K.hWl I.datum.IsLetterCap I.code K.hr K.kp K.hkp
  exact capTestPhysPrograms_of I _ CL hcaps hQ hrs hself rp hrp kp hkp

end SymPlGH.Evaluation.Odd.Record
