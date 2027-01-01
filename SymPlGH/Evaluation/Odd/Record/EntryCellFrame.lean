module

public import SymPlGH.Evaluation.Odd.Record.EntryAtomCell
public import SymPlGH.Evaluation.Odd.Record.R.RNatEntryInputs
public import SymPlGH.Evaluation.Odd.Record.Wire.WireLetterDom

/-!
# The complete entries at the fused frames from cells of the datum with the wire adjoined

Section 15, Lemmas 15.16, 15.17 and 15.24, Theorem 15.20.

* `EntryCornerCell`: the inputs at an atom `e` of the whole lifts of a cell: shared data, a corner passing their
  readers above `e` (the sum of the atoms of the class of `e` under the transport along the readers, with the charts of
  the type of that class) with the atoms below it closed under the paths of the cut readers, a physical frame, a table
  of stored blocks over the charts with lawful readings and the block densities at the atoms below the corner.
* `EntryCellInputs I`: at record inputs `I`, wire letters, a lawful cell of the datum `R⁺` with the wire adjoined, a
  corner atom of the scalars of its whole lifts read as `1`, the inputs at every atom below the corner, and a letter
  atom of the datum read as `1` below the corner. With the standard bends of the datum they give the phase inputs of
  the complete entries (`EntryCellInputs.nonempty_entryAtomInputs`): the slot atom of each top label of the moves
  fixing the corner lies below it and carries the inputs of the label (`nonempty_labelInputs_of_cell`). Such inputs at
  every record frame of the codes of the verification component give `RNatEntry` (`rnatEntry_of_cellInputs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Even.Record (pointReaders)
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum RecordDatum.WholeLifts

section Inputs

variable {p : ℕ} {P : Presentation p p} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}

/-- **The inputs at an atom of the whole lifts of a cell** (Lemmas 15.16, 15.17 and 15.24,
Theorem 15.20): shared data, a
corner passing their readers above the atom with lawful charts of the cut readers and the
atoms below it closed under the paths of the cut readers, a physical frame of the datum with the wire adjoined with its
closure, top wiring and finitely many rays, leg generators physical at it with charts of a family of pieces over which
the whole lifts are actual, readings and a table of stored blocks over the charts, lawful below the corner, with block
coefficients among those of the shared data, algebraic, and the block densities at the atoms below the corner on the
images of the shaped inputs with natural letter caps. -/
structure EntryCornerCell (I : OddRecordInputs D period) (W : I.datum.WireLetters) (hW : W.Laws)
    (C : WireCell (adjoinWire_laws I.laws hW)) (hC : C.Laws)
    (hmin : ∀ a, (I.datum.adjoinWire W).IsAtomIdem a →
      (I.datum.adjoinWire W).MinimalCentral a ∧ (I.datum.adjoinWire W).star a = a)
    (e : (WireCell.lifts C).Atom) : Type 1 where
  S : VerShared (I.datum.adjoinWire W) (adjoinWire_laws I.laws hW)
  K : (WireCell.lifts C).PassingCorner S
  hK : (I.datum.adjoinWire W).prod e.1 K.c = e.1
  hclose : ClosedBelow (WireCell.lifts C) K.rd K.c
  q : ℕ
  CL : RecordCodeLegs (I.datum.adjoinWire W) (adjoinWire_laws I.laws hW) q
  X : LegGens (I.datum.adjoinWire W) q
  PF : PhysicalFrame (I.datum.adjoinWire W) q
  hcl : PhysicalClosure PF (adjoinWire_laws I.laws hW) CL
  top : TopWiring PF
  finite : ∀ (s t : Shape (I.datum.adjoinWire W).letters) (a : PF.Attach s) (b : PF.Attach t),
    (projectiveRay ℂ '' Set.range (PF.B.read' : Diagram PF.B.Gen (PF.physWord s a) (PF.physWord t b) → _)).Finite
  hX : PhysicalGens PF X
  pA : ℕ
  baseA : Fin pA → Fin (I.datum.adjoinWire W).letters
  rdA : (I.datum.adjoinWire W).PieceReaders baseA
  ChA : (WireCell.lifts C).LocalCharts rdA
  hA : (WireCell.lifts C).Actual CL X ChA
  ρT : ∀ e' : (WireCell.lifts C).Atom, (WireCell.lifts C).AtomReading K.Ch.ty S.spin S.parity e'
  bound : ℕ
  F : (WireCell.lifts C).Atom → Prop
  T : (WireCell.lifts C).StoredTable CL X K.Ch S.spin (fun _ => S.parity) ρT bound F
  hρT : ∀ e', F e' → (ρT e').Laws
  hFb : ∀ e' : (WireCell.lifts C).Atom, (I.datum.adjoinWire W).prod e'.1 K.c = e'.1 → F e'
  hTS : ∀ b, ∃ k, ∀ l, S.blockCoeff k l = T.coeff b l
  ha : S.BlockCoeffAlgebraic
  hden : ∀ (e' : (WireCell.lifts C).Atom) (he : (I.datum.adjoinWire W).prod e'.1 K.c = e'.1),
    AtomDensityData S K.Ch K.c (WireCell.lifts_laws hC)
      ((WireCell.lifts C).split (WireCell.lifts_laws hC) fun a h => (hmin a h).1) e' he (ρT e') (hρT e' (hFb e' he))
      (T.genDataAt e') (wembLetterDom W I.laws) (T.AtBlock e')

/-- **The inputs of the complete entries from a cell of the datum with the wire adjoined**
(Section 15, Lemmas 15.16, 15.17 and 15.24, Theorem 15.20): wire letters, a lawful cell of the datum with the wire
adjoined, the snake of the datum, the atoms of the datum with the wire adjoined minimal central and self-adjoint, a
corner atom `c₀` of the scalars of the whole lifts passing a set of letters, read as `1`, the inputs at every atom
below
`c₀`, and a letter atom `c₁ ≤ c₀` of the datum read as `1` whose fixing slot moves lie in the slot group. -/
structure EntryCellInputs (I : OddRecordInputs D period) : Type 1 where
  W : I.datum.WireLetters
  hW : W.Laws
  b₀ : Fin I.datum.letters
  C : WireCell (adjoinWire_laws I.laws hW)
  hC : C.Laws
  hs : I.datum.Snake
  hmin : ∀ a, (I.datum.adjoinWire W).IsAtomIdem a →
    (I.datum.adjoinWire W).MinimalCentral a ∧ (I.datum.adjoinWire W).star a = a
  lsW : Set (Fin (I.datum.adjoinWire W).letters)
  c₀ : (I.datum.adjoinWire W).Reg → I.L.K
  hc₀ : ((WireCell.lifts C).scalarLetterAlgebra (WireCell.lifts_laws hC) lsW).IsAtom c₀
  hζc₀ : ∑ i, (I.datum.adjoinWire W).reading i * c₀ i = 1
  corner : ∀ e : (WireCell.lifts C).Atom, (I.datum.adjoinWire W).prod e.1 c₀ = e.1 →
    EntryCornerCell I W hW C hC hmin e
  ls : Set (Fin I.datum.letters)
  c₁ : I.datum.Reg → I.L.K
  hc : I.datum.IsLetterAtomOn I.laws ls c₁
  hζ : ∑ i, I.datum.reading i * c₁ i = 1
  hw : ∀ x : ShapedInput I.datum, x.gate → x.IsRead → ∀ b ∈ x.word, b ∈ ls
  hc₁ : (I.datum.adjoinWire W).prod c₀ c₁ = c₁
  hc₁0 : c₁ ≠ 0
  hstab : ∀ g, (I.datum.adjoinWire W).slotAction g *ᵥ c₁ = c₁ → g ∈ (WireCell.lifts C).slotGroup

/-- **The phase inputs of the complete entries from the inputs at a cell and the standard bends of the datum**
(`nonempty_entryAtomInputs_of_corner`, with the inputs of the labels from `nonempty_labelInputs_of_cell`). -/
theorem EntryCellInputs.nonempty_entryAtomInputs {I : OddRecordInputs D period} (A : EntryCellInputs I)
    (hb : I.datum.StandardBends) : Nonempty (EntryAtomInputs I) := by
  have : Fintype (WireCell.lifts A.C).Atom := have := (WireCell.lifts A.C).finite_atom; Fintype.ofFinite _
  exact nonempty_entryAtomInputs_of_corner I A.W A.hW (adjoinWire_laws I.laws A.hW) A.b₀ (WireCell.lifts A.C)
    (WireCell.lifts_laws A.hC) ((WireCell.lifts A.C).split (WireCell.lifts_laws A.hC) fun a h => (A.hmin a h).1)
    A.lsW A.c₀ A.hc₀ A.hζc₀ (adjoinWire_snake A.hs A.hW) A.hc A.hζ A.hw A.hc₁ A.hc₁0 A.hstab
    fun e he g hread =>
      (nonempty_labelInputs_of_cell I A.W A.hW A.C A.hC A.hs hb A.hmin (A.corner e he).K (A.corner e he).hclose
        (A.corner e he).hcl (A.corner e he).top (A.corner e he).finite (A.corner e he).hX (A.corner e he).hA
        (A.corner e he).T (A.corner e he).hρT (A.corner e he).hFb (A.corner e he).hTS (A.corner e he).ha
        (A.corner e he).hden e (A.corner e he).hK g hread).some

end Inputs

/-- **The parts of the complete entries at every record frame of the codes of the verification component from the
inputs at cells there** (Section 15, Lemmas 15.16, 15.17 and 15.24, Theorem 15.20): inputs at a cell of the fused
inputs at
every record frame rooted below the cell's position give the parts of the complete entries there, the standard bends
being those of the frame. -/
theorem rnatEntry_of_cellInputs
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
              Nonempty (EntryCellInputs (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws))) :
    RNatEntry := by
  refine rnatEntry_of_atomInputs ?_
  intro q P Rp D s C hs finite roots pair _ _ S cell N Np hN Cd k' R' X E q' CL PF hF
  exact (h C hs finite roots pair S cell N Np hN R' X E CL PF hF).some.nonempty_entryAtomInputs hF.bends

end SymPlGH.Evaluation.Odd.Record
