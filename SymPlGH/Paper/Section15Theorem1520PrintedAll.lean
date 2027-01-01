module

public import SymPlGH.Paper.Section15Theorem1520TestsRoot
public import SymPlGH.Paper.Section15CutsTestCrossCompare
public import SymPlGH.Evaluation.Odd.Record.Cell.CellHostStrandGrade
public import SymPlGH.Evaluation.Odd.Record.Cell.CellHostStrandCentreHz

/-!
# Theorem 15.20 as printed, at the tests of the cuts of the cell

At the codes of the cell at the sorts with the comparison codes on the cut range, the comparison at independent
positions holds at the test of each side (`testCutStrand_strandCrossCompare`: from the host cables of the grade code and
of the code of the centre through the carried square of the probe, `testGrade_hostCableK`, `testCentre_hostCableK`, and
`testCutStrand_crossCompare`). So at every record frame of the codes of the verification component at the placement of
the cell, Theorem 15.20 holds at the tests of the cuts, with the root in their algebra `𝒞` (`theorem_15_20_flatTrees`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

/-- **The comparison at independent positions at the test of each side** (clause (T0) of Theorem 15.20; Lemmas 15.16
and 15.17), at the codes of the cell at the sorts with the comparison codes on the cut range: from the host cables of
the grade code and of the code of the centre through the carried square of the probe. -/
theorem testCutStrand_strandCrossCompare {Lc : RNatSort → LeftOpenedCode S} (L : CrossLaws (cellCodes Y Lc))
    (Hg : CellLetterData Y Y.gradeWordCode Y.gradeLetterPasses) (Hz : CentreLetterData Y)
    (comp : Fin 2 → CellSortCode Y) (hJ : Y.CutComp comp) (b : Bool) :
    StrandCrossCompare Y (openedNewCodes (cellCodes Y Lc) L) (fun t => (Y.cellSorts Hg Hz comp t).U)
      (Y.testCutStrand b).copyObj (Y.testCutStrand b).copyCoords (Y.testCutStrand b).copyPass (Y.copyTestCut b)
      (fun t d => strandSortsHostAt Y (Y.sortsHostA (Y.cellSorts Hg Hz comp) (Y.testCutStrand b).obj t) d)
      (fun t d => strandSortsCodeAt Y (Y.cellSorts Hg Hz comp) (A := (Y.testCutStrand b).obj) t d) := by
  obtain ⟨Dm, n, h, hs, hE, -, hJ'⟩ := hJ
  kernel_exact kapp% @StrandCrossCompare.intro q P R₀ D period inferInstance pair S C finite inferInstance inferInstance
    Y (openedNewCodes (cellCodes Y Lc) L) (fun t => (Y.cellSorts Hg Hz comp t).U) (Y.testCutStrand b).obj
    (Y.testCutStrand b).copyObj (Y.testCutStrand b).copyCoords (Y.testCutStrand b).copyPass (Y.copyTestCut b)
    (fun (t : RNatSort) (d : PositionPair S.outer Y.O) =>
      strandSortsHostAt Y (Y.sortsHostA (Y.cellSorts Hg Hz comp) (Y.testCutStrand b).obj t) d)
    (fun (t : RNatSort) (d : PositionPair S.outer Y.O) =>
      strandSortsCodeAt Y (Y.cellSorts Hg Hz comp) (A := (Y.testCutStrand b).obj) t d)
    (fun (t : RNatSort) (d : PositionPair S.outer Y.O) =>
      kapp% (Y.testCutStrand_crossCompare Hg Hz comp b Dm n h hs hE hJ') (Y.testGrade_hostCableK Hg b)
        (Y.testCentre_hostCableK Hz b) t d)

end RNatCell

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Paper.EntryForm

open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Even.Record (pointReaders)
open SymPlGH.Evaluation.Odd.Record
open RecordDatum RecordDatum.WholeLifts
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Paper.Section15Steps

set_option hygiene false in
local notation "NC" => openedNewCodes (cellCodes cell Lc) L

set_option hygiene false in
local notation "NpC" => cellPlacement cell (cellCodes cell Lc) L

set_option maxHeartbeats 3000000 in
/-- **Theorem 15.20 as printed at the tests of the cuts of the cell** (the form of one entry, step 15.p.9.cuts, clause
(CU), the step "the list is carried along a string"): at every record frame of the codes of the verification component
at the placement of the cell, the cell's own codes on the cut range (Lemma 15.17): the cell premises `B` with the member
laws, the wire cell of the form of the host of the cell and the inputs `A` of the route; an atom `c₀` of the scalars
passing the embedded letters read as one; the family `T` of the lifts of the two-letter parts at the positions of the
base orbit of the cell, permuted by the slot twists, with the root `h` in its algebra `𝒞`; and at every such atom
`c₀`, the form of one entry at every cut under `h` with one list and one program for all cuts
(`EntryRouteClassInputs.FormAtEveryPrintedCutOneProgram`), `c₀` in `𝒞`, and every cut of `𝒞` carried from a cut
under `h c₀`. -/
theorem theorem_15_20_flatTrees {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P}
    {D : FramedProductData P Rp} {s : ℕ} (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s)
    (finite : C.HasFiniteRawType) (roots : D.ConjugationRoots)
    (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
    [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
    (Lc : RNatSort → LeftOpenedCode S) (L : CrossLaws (cellCodes cell Lc)) (hLc : cell.OwnCodesJ Lc)
    (hN : RNatCodes cell (NpC))
    {Cd : (NC).family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
    (X : ResolvedChargedData D (2 ^ s) R'.toSlotFrame (R'.carrierLetters (NC).charged) (NC).letterSort
      (pointReaders R'.toSlotFrame ((NC).points R') ((NC).readers R')))
    (E : X.ExtendedReaders) {q' : ℕ}
    (CL : RecordCodeLegs (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum
      (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).laws q')
    (PF : PhysicalFrame (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum q')
    (hF : RNatFrameFacts cell (NpC) R' (cell.cellFrameSlot (NC) Cd false cell.lastSlotL)
      (cell.cellFrameSlot (NC) Cd true cell.lastSlotR) X E CL PF) :
    let I := X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws
    ∃ (rd : _) (hδ : _) (B : RNatCell.BentCellPremises cell (NpC) R' X E) (Mb : _) (hMb : _) (hV : _) (hT : _)
      (hcr : _) (hcl : _) (hcov : _) (hcovr : _) (hor : _) (hS : _) (hP : _) (hw : _),
      RNatCell.HostCellForm cell (NC) (NpC) R' X E (by kernel_exact B.Cw) ∧
    let A := frameClassInputs (Mb := Mb) rd hδ hF.available hF.support hF.atoms B hMb hV hT hcr hcl hcov hcovr hor hS
      hP hw
    (∃ c₀ : (I.datum.adjoinWire A.W).Reg → I.L.K,
        ((WireCell.lifts A.C).scalarLetterAlgebra (WireCell.lifts_laws A.hC) (Set.range wemb)).IsAtom c₀ ∧
          ∑ i, (I.datum.adjoinWire A.W).reading i * c₀ i = 1) ∧
    ∃ (hK : MatOverL X.L (FrameChain.frameChainOf S.outer (NC).G (NC).mixed Cd cell.O R').K)
      (hO : MatOverL X.L cell.O.res.ι) (T : LiftTests (I.datum.adjoinWire A.W) (adjoinWire_laws I.laws A.hW)),
      HEq T (cell.twoLetterTestsN (cellCodes cell Lc) L R' X E hK hO (cell.testNaturals_ownCodes hLc L R' X E)
        (RNatCell.bentCellOrbit cell (NC) R' X E)) ∧
      T.SlotStable ∧ TestScalar (WireCell.lifts A.C) T (I.datum.adjoinWire A.W).root ∧
      ∀ c₀ : (I.datum.adjoinWire A.W).Reg → I.L.K,
        ((WireCell.lifts A.C).scalarLetterAlgebra (WireCell.lifts_laws A.hC) (Set.range wemb)).IsAtom c₀ →
        ∑ i, (I.datum.adjoinWire A.W).reading i * c₀ i = 1 →
        EntryRouteClassInputs.FormAtEveryPrintedCutOneProgram A c₀ ∧ TestScalar (WireCell.lifts A.C) T c₀ ∧
          ∀ e : (I.datum.adjoinWire A.W).Reg → I.L.K, IsPrintedCut (WireCell.lifts A.C) T e →
            PulledBackUnder (W := WireCell.lifts A.C) T c₀ e := by
  kernel_exact kapp% (theorem_15_20_twoLetterTests_of_cross C hs finite roots pair S cell Lc L hLc hN R' X E CL PF hF)
    (fun (Hg : RNatCell.CellLetterData cell cell.gradeWordCode cell.gradeLetterPasses)
      (Hz : RNatCell.CentreLetterData cell) (comp : Fin 2 → RNatCell.CellSortCode cell) (hJ : cell.CutComp comp)
      (b : Bool) => cell.testCutStrand_strandCrossCompare L Hg Hz comp hJ b)

end SymPlGH.Paper.EntryForm
