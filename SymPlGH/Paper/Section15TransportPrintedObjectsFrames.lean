module

public import SymPlGH.Paper.Section15TransportPrintedObjects
public import SymPlGH.Paper.Section15EntryFormEveryCut

/-!
# The lifts and charts of Lemma 15.75 at every record frame

At every record frame of the codes of the verification component the fused record inputs have inputs of the route at
the class corners (Lemma 15.17 and Theorem 15.20), there is an atom of the scalars of the whole lifts passing the embedded
letters read as one, and every cut below its root cut lies below a class corner at whose cut readers the whole lifts
and charts of the route have all their laws. So Lemma 15.75 (T2a) and (T2e) at these objects
(`lemma_15_75_T2a_printed_cut`, `lemma_15_75_T2e_printed_cut`) are stated at objects that exist.

* `printedCorner_exists_atFrames`: the existence at every record frame.
* `printedRouteInputs_atFrames`: the inputs of the route with the uncut charts of the corners at every record frame.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum
  SymPlGH.Evaluation.Odd.Record.RecordDatum.WholeLifts
open SymPlGH.Even.Record (pointReaders)
open PlanarCounting.Statement (ExactFieldPresentation)

/-- **The lifts and charts of Lemma 15.75 exist at every record frame** (Lemmas 15.16 and 15.17 and Theorem 15.20): at every
record frame of the codes of the verification component, the fused record inputs `I` have inputs `A` of the route at
the class corners and an atom `c₀` of the scalars of the whole lifts passing the embedded letters, read as one; and for
every such atom, every atom `e` of the scalars below `h c₀` lies below a class corner `c` at whose cut readers there
are whole lifts and charts with the laws of the lifts, of the charts and the projection rule, the cups and caps of the
datum satisfying the snake identities. -/
theorem printedCorner_exists_atFrames {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P}
    {D : FramedProductData P Rp} {s : ℕ} (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s)
    (finite : C.HasFiniteRawType) (roots : D.ConjugationRoots)
    (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
    [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
    (N : FrobNewCodes S) (Np : N.Placement) (hN : RNatCodes cell Np)
    {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
    (X : ResolvedChargedData D (2 ^ s) R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
      (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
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
      ∀ (c₀ : (I.datum.adjoinWire A.W).Reg → I.L.K)
        (_ : ((WireCell.lifts A.C).scalarLetterAlgebra (WireCell.lifts_laws A.hC) (Set.range wemb)).IsAtom c₀)
        (_ : ∑ i, (I.datum.adjoinWire A.W).reading i * c₀ i = 1) (e : (WireCell.lifts A.C).Atom)
        (_ : (I.datum.adjoinWire A.W).prod e.1
          ((I.datum.adjoinWire A.W).prod (I.datum.adjoinWire A.W).root c₀) = e.1),
        ∃ c, A.cls c₀ c ∧ (I.datum.adjoinWire A.W).prod e.1 c = e.1 ∧
          ∃ (W : (I.datum.adjoinWire A.W).WholeLifts (adjoinWire_laws I.laws A.hW))
            (Ch : W.LocalCharts (wireCornerReaders I A.W A.hW c)),
            W.Laws ∧ Ch.Laws ∧ (I.datum.adjoinWire A.W).Snake ∧ W.ReaderLaws (wireCornerReaders I A.W A.hW c) := by
  intro I
  obtain ⟨-, -, ⟨A⟩⟩ :=
    EntryForm.nonempty_entryRouteClassInputs_atFrames C hs finite roots pair S cell N Np hN R' X E CL PF hF
  exact ⟨A, exists_scalarLetterAtom_reads (W := WireCell.lifts A.C) (WireCell.lifts_laws A.hC) (Set.range wemb),
    fun c₀ hc₀ hζ e he => printedCorner_exists_above A hc₀ hζ e he⟩

/-- **The inputs of the route with the uncut charts of the corners exist at every record frame** (Lemmas 15.16, 15.17
and 15.24): at every record frame of the codes of the verification component, the fused record inputs `I` have
inputs `A` of the route at the class corners together with, at every class corner, the uncut charts of the exterior
actions restricted to the slot pieces, with the whole types of the charts of the corner (those charts cut by the
corner), over which the whole lifts are actual with the leg generators of the corner; there is an atom `c₀` read as
one, and every atom `e` below `h c₀` lies below a class corner at whose cut readers the whole lifts and charts have
all their laws. -/
theorem printedRouteInputs_atFrames {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P}
    {D : FramedProductData P Rp} {s : ℕ} (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s)
    (finite : C.HasFiniteRawType) (roots : D.ConjugationRoots)
    (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
    [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
    (N : FrobNewCodes S) (Np : N.Placement) (hN : RNatCodes cell Np)
    {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
    (X : ResolvedChargedData D (2 ^ s) R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
      (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
    (E : X.ExtendedReaders) {q' : ℕ}
    (CL : RecordCodeLegs (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum
      (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).laws q')
    (PF : PhysicalFrame (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum q')
    (hF : RNatFrameFacts cell Np R' (cell.cellFrameSlot N Cd false cell.lastSlotL)
      (cell.cellFrameSlot N Cd true cell.lastSlotR) X E CL PF) :
    let I := X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws
    ∃ A : PrintedRouteInputs I hF.atoms,
      (∃ c₀ : (I.datum.adjoinWire A.W).Reg → I.L.K,
        ((WireCell.lifts A.C).scalarLetterAlgebra (WireCell.lifts_laws A.hC) (Set.range wemb)).IsAtom c₀ ∧
          ∑ i, (I.datum.adjoinWire A.W).reading i * c₀ i = 1) ∧
      ∀ (c₀ : (I.datum.adjoinWire A.W).Reg → I.L.K)
        (_ : ((WireCell.lifts A.C).scalarLetterAlgebra (WireCell.lifts_laws A.hC) (Set.range wemb)).IsAtom c₀)
        (_ : ∑ i, (I.datum.adjoinWire A.W).reading i * c₀ i = 1) (e : (WireCell.lifts A.C).Atom)
        (_ : (I.datum.adjoinWire A.W).prod e.1
          ((I.datum.adjoinWire A.W).prod (I.datum.adjoinWire A.W).root c₀) = e.1),
        ∃ c, A.cls c₀ c ∧ (I.datum.adjoinWire A.W).prod e.1 c = e.1 ∧
          ∃ (W : (I.datum.adjoinWire A.W).WholeLifts (adjoinWire_laws I.laws A.hW))
            (Ch : W.LocalCharts (wireCornerReaders I A.W A.hW c)),
            W.Laws ∧ Ch.Laws ∧ (I.datum.adjoinWire A.W).Snake ∧ W.ReaderLaws (wireCornerReaders I A.W A.hW c) := by
  intro I
  obtain ⟨rd, hδ⟩ := hF.readers
  obtain ⟨B, Mb, hMb, hV, hT, hcr, hcl, hcov, hcovr, hor, hS, hP, hw, -⟩ :=
    rnatBentCellsMem C hs finite roots pair S cell N Np hN R' X E rd hδ hF.ownReaders hF.ranked hF.chain_overL
      hF.opening hF.resolution hF.centre hF.available hF.support
  let Bp := B.bentPremisesMem rd hδ hF.available hF.support hMb hV hT hcr hcl hcov hcovr hor hS hP
    (B.cornerDensitiesMem_of rd hδ hF.available hF.support hF.atoms hMb hV hT hcr hcl hS hw)
  let A0 := (Bp.bentRouteInputsMem rd hδ hF.available hF.support).entryRouteClassInputs rd hδ hF.available
    hF.support
  let A : PrintedRouteInputs I hF.atoms := ⟨A0, fun c₀ hc₀ hζ c h =>
    let K := Bp.corner c₀ hc₀ hζ c h
    ⟨(K.E.toLocalActions.charts.restrict K.ι).congrBase K.hbase K.hrdι, fun a => by
        show (((K.E.cut c).charts.restrict K.ι).congrBase K.hbase (heq_cutReaders K.hbase K.hrdι c)).ty a =
          ((K.E.toLocalActions.charts.restrict K.ι).congrBase K.hbase K.hrdι).ty a
        rw [LocalCharts.congrBase_ty, LocalCharts.congrBase_ty]
        rfl,
      ((A0.corner c₀ hc₀ hζ c h).hA.restrict K.ι).congrBase K.hbase K.hrdι⟩⟩
  exact ⟨A, exists_scalarLetterAtom_reads (W := WireCell.lifts A.C) (WireCell.lifts_laws A.hC) (Set.range wemb),
    fun c₀ hc₀ hζ e he => printedCorner_exists_above A.toEntryRouteClassInputs hc₀ hζ e he⟩

end SymPlGH.Paper.Section15Steps
