module

public import SymPlGH.Paper.Section15CutsTestStrandWireN
public import SymPlGH.Paper.Section15CutsTwoLetterTestsFrame
public import SymPlGH.Paper.Section15CutsTestC2Rel
public import SymPlGH.Paper.Section15CutsTestStrandPinRule
public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2StrandListCutsTest
public import SymPlGH.Evaluation.Odd.Record.Bent.BentWireRootCut
public import SymPlGH.Evaluation.Odd.Record.VacuaCentralCut

/-!
# Theorem 15.20 at the tests of the cuts: the root lies in `𝒞`

At the codes of the cell with the comparison codes on their sub-codes, the strand of every test of the cuts at every
position through every word of the wire letters is natural for every map realized at the member frame placement of the
bend datum with an idempotent nonzero multiple (`testLettersN_cableNat_wire_sortsD`): (C2) at the single-strand cable of
the test of each side from the cut of the lists of codes (`testCutStrandC2SL_of_listCuts`,
`testCutStrand_listCuts_of_cross`) and the pin rule of the test (`testCutStrand_pinRule`). At every record frame of the
codes of the verification component at the placement of the cell, the root `h` is a central projection whose cut of the
empty word is realized at the bend frame (`bendWire_realized_ocutRoot`); so the vacua of the wire cell pass it (the
projection rule of the vacua, Lemma 15.72(iii)) and the strand of every test passes it: `h` lies in `𝒞` of the tests of
the cuts, and Theorem 15.20 holds at those tests with no further input (`theorem_15_20_twoLetterTests_root`).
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
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

/-! ### The carried map of the empty word -/

namespace RecordDatum.RecordVacua

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {Xv : RecordVacua laws}

/-- **A map of the empty word is its own carried map.** -/
theorem FusedLetters.flatConj_nil (F : Xv.FusedLetters) {J : R.OMap [] []} (hJ : R.LeftLinear J) :
    F.flatConj J = J := by
  rw [FusedLetters.flatConj_def]
  change ocomp laws (oid laws []) (ocomp laws J (oadj laws (oid laws []))) = J
  rw [oadj_oid, ocomp_oid_right, ocomp_oid_left laws _ hJ]

end RecordDatum.RecordVacua

namespace RNatCell

open SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (hper : 2 < period) (sc : RNatSort → CellSortCode Y) (kc : Fin 2 → ℕ)
  (Dd : ∀ j, CellDiagData Y (sc (.comp j)).K (sc (.comp j)).Pw (kc j))
  (L : CrossLaws (cellCodes Y (Y.sortsLeftD hper sc kc Dd)))
  {Cd : (openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L).family.Coords} {k' : ℕ}
  (R' : Cd.FrameResolution k')
  (X : ResolvedChargedData D period R'.toSlotFrame
    (R'.carrierLetters (openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L).charged)
    (openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L).letterSort
    (pointReaders R'.toSlotFrame ((openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L).points R')
      ((openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L).readers R')))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer (openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L).G
    (openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L).mixed Cd Y.O R').K)
  (hO : MatOverL X.L Y.O.res.ι)
  (UL : Matrix (Fin q) (Fin q) X.L.K) (hper₁ : 1 < period) {Uc : Matrix (Fin q) (Fin q) ℂ}
  (h₁ : FrobCodeFamily.Carrier.Hom ((openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L).V' 1)
    ((openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L).W' 1) Uc)
  (h₂ : FrobCodeFamily.Carrier.Hom ((openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L).V' (period - 1))
    ((openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L).W' (period - 1)) (Uc.map star))
  (hU : Ucᴴ * Uc = 1 ∧ Uc * Ucᴴ = 1) (hUL : ∀ i j, X.L.complexEmbedding (UL i j) = Uc i j)
  (hn : Y.TestNaturals (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L R' X E)

set_option hygiene false in
local notation "NSD" => openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L

set_option hygiene false in
local notation "Rb" => X.bendWireDatum E false

set_option hygiene false in
local notation "lawsb" => X.bendWireDatum_laws E false

set_option hygiene false in
local notation "WFPD" => (cellPlacement Y (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L).bendWireFramePlacement R'
  Y.xfer Y.roots C Y.conj Y.keep X E false

set_option maxHeartbeats 1600000 in
include hper₁ h₁ h₂ hU hUL in
/-- **The rule of the tests of the cuts on the words of wire letters at the codes of the cell** (clause (T0) of Theorem
15.20; Lemmas 15.16 and 15.17): at the codes with the comparison codes on their sub-codes, bridged, for coordinates
ranking the comparison codes positively and the comparison at independent positions at the test of each side, the strand
of every test at every position through every word of the wire letters is natural for every bimodule map realized at
the member frame placement of the bend datum of the placement of the cell, with an idempotent nonzero multiple: (C2) at
the single-strand cable of the test from the cut of the lists of codes, and the pin rule of the test. -/
theorem testLettersN_cableNat_wire_sortsD (hbr : ∀ t, RealizedBridge Y (Y.sortRealized (sc t) hper))
    (hrank : ∀ j, Cd.rank (Sum.inr (.comp j)) ≠ 0)
    (hX : ∀ b, StrandCrossCompare Y (NSD) (fun t => (sc t).U) (Y.testCutStrand b).copyObj
      (Y.testCutStrand b).copyCoords (Y.testCutStrand b).copyPass (Y.copyTestCut b)
      (fun t d => strandSortsHostAt Y (Y.sortsHostA sc (Y.testCutStrand b).obj t) d)
      (fun t d => strandSortsCodeAt Y sc (A := (Y.testCutStrand b).obj) t d))
    (O : RecordDatum.SlotOrbit (Rb))
    (i : (Y.twoLetterTestsN (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L R' X E hK hO hn O).ι)
    (u : List (Fin (Rb).letters)) (hu : ∀ c ∈ u, X.WireLetter R' E c) (J : (Rb).OMap u u)
    (hJ : (WFPD).ORealized R'.ι (lawsb) J) (hb : (Rb).OBimod (lawsb) J) (c : X.L.K) (hc : c ≠ 0)
    (idem : RecordDatum.ocomp (lawsb) (c⁻¹ • J) (c⁻¹ • J) = c⁻¹ • J) :
    RecordDatum.CableNat (lawsb)
      ((Y.testLettersN (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L R' X E hK hO UL hper₁ h₁ h₂ hU hUL hn O).strand.pass
        i u) J := by
  have HL := fun b => kapp% (Y.testCutStrand_listCuts_of_cross hper sc kc Dd L R' X E b) (hX b)
  have hC2 := fun b => kapp% (Y.testCutStrandC2SL_of_listCuts hper sc kc Dd L R' X E hbr hrank b) (HL b)
  have hrule := Y.testCutStrand_pinRule sc hper kc Dd L R' X E hrank
  have hm := Y.sortsLeftD_relMixOpened hper sc kc Dd L
  have hemb : ∀ t, ((cellCodes Y (Y.sortsLeftD hper sc kc Dd) t).emb)ᴴ * (cellCodes Y (Y.sortsLeftD hper sc kc Dd) t).emb
      = 1 := fun t => (cellCodes Y (Y.sortsLeftD hper sc kc Dd) t).embIso
  exact Y.testLettersN_cableNat_wire_realized (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L R'
    (cellPlacement Y (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L) Y.xfer Y.roots Y.conj Y.keep X E hK hO UL hper₁ h₁ h₂
    hU hUL hn (fun t => (sc t).U) (I := fun t => openedIdx S (cellCodes Y (Y.sortsLeftD hper sc kc Dd) t).word)
    (Y.sortsCoordsD hper sc kc Dd) (fun t => (cellCodes Y (Y.sortsLeftD hper sc kc Dd) t).emb) O (by kernel_exact hm)
    (by kernel_exact hemb) (by kernel_exact hC2) (by kernel_exact hrule) i u hu J (by kernel_exact hJ) hb c hc idem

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
/-- **Theorem 15.20 at the tests of the cuts of the cell, from the comparison at independent positions** (step
15.p.9.cuts, clause (CU), the step "the list is carried along a string"): at every record frame of the codes of the
verification component at the placement of the cell, the cell's own codes on the cut range (Lemma 15.17), when the
comparison at independent positions holds at the test of each side for the codes of the cell at the sorts: the cell
premises `B` with the member laws, the wire cell of the form of the host of the cell and the inputs `A` of the route;
the family `T` of the lifts of the two-letter parts at the positions of the base orbit of the cell, permuted by the
slot twists, with the root `h` in its algebra `𝒞` (the root is a central projection whose cut of the empty word is
realized at the bend frame, so the vacua and the strand of every test pass it); and at every atom `c₀` of the scalars
passing the embedded letters read as one, the form of one entry at every cut under `h` with one program for all cuts
(`EntryRouteClassInputs.FormAtEveryPrintedCutOneProgram`), `c₀` in `𝒞`, and every cut of `𝒞` carried from a cut under
`h c₀`. -/
theorem theorem_15_20_twoLetterTests_of_cross {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P}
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
      (cell.cellFrameSlot (NC) Cd true cell.lastSlotR) X E CL PF)
    (hX : ∀ (Hg : RNatCell.CellLetterData cell cell.gradeWordCode cell.gradeLetterPasses)
      (Hz : RNatCell.CentreLetterData cell) (comp : Fin 2 → RNatCell.CellSortCode cell), cell.CutComp comp →
      ∀ b, RNatCell.StrandCrossCompare cell (NC) (fun t => (cell.cellSorts Hg Hz comp t).U)
        (cell.testCutStrand b).copyObj (cell.testCutStrand b).copyCoords (cell.testCutStrand b).copyPass
        (cell.copyTestCut b)
        (fun t d => RNatCell.strandSortsHostAt cell (cell.sortsHostA (cell.cellSorts Hg Hz comp)
          (cell.testCutStrand b).obj t) d)
        (fun t d => RNatCell.strandSortsCodeAt cell (cell.cellSorts Hg Hz comp) (A := (cell.testCutStrand b).obj) t d)) :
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
  intro I
  obtain ⟨rd, hδ, B, Mb, hMb, hV, hT, hcr, hcl, hcov, hcovr, hor, hS, hP, hw, hform, hex, hall⟩ :=
    theorem_15_20 C hs finite roots pair S cell (NC) (NpC) hN R' X E CL PF hF
  refine ⟨rd, hδ, B, Mb, hMb, hV, hT, hcr, hcl, hcov, hcovr, hor, hS, hP, hw, hform, ?_⟩
  intro A
  obtain ⟨U, e, mu, u, K, Pi, Pp, UL, hK, hO, -, hper₁, h₁, h₂, hU, hUL, -⟩ := hform
  have hn := cell.testNaturals_ownCodes hLc L R' X E
  let T : LiftTests (I.datum.adjoinWire A.W) (adjoinWire_laws I.laws A.hW) := by
    kernel_exact cell.twoLetterTestsN (cellCodes cell Lc) L R' X E hK hO hn (RNatCell.bentCellOrbit cell (NC) R' X E)
  have hTs : T.SlotStable := by
    kernel_exact cell.twoLetterTests_stableN (cellCodes cell Lc) L R' X E hK hO hn
  have hTc : ∀ c₀ : (I.datum.adjoinWire A.W).Reg → I.L.K,
      ((WireCell.lifts A.C).scalarLetterAlgebra (WireCell.lifts_laws A.hC) (Set.range wemb)).IsAtom c₀ →
        TestScalar (WireCell.lifts A.C) T c₀ := by
    intro c₀ hc₀
    have hp : RecordDatum.ocut (I.datum.adjoinWire A.W) c₀
        (RecordDatum.oid (adjoinWire_laws I.laws A.hW) [RecordDatum.wireDual, RecordDatum.wire]) =
      RecordDatum.rcut (adjoinWire_laws I.laws A.hW) c₀
        (RecordDatum.oid (adjoinWire_laws I.laws A.hW) [RecordDatum.wireDual, RecordDatum.wire]) := by
      have hz : (X.bendWireDatum E false).LetterCentralOn (X.bendWireDatum_laws E false)
          (Set.range (RecordDatum.wemb (R := X.fusedSys E.srt E.rs E.readerL))) c₀ := by
        kernel_exact hc₀.1.1
      kernel_exact X.ocut_oid_wirePair_of_letterCentralOn E hz
    refine testScalar_of_word_pass hc₀.1.2 hp ?_
    kernel_exact cell.twoLetterTests_wordN (cellCodes cell Lc) L R' X E hK hO hn
      (RNatCell.bentCellOrbit cell (NC) R' X E)
  -- the root is a central projection whose cut of the empty word is realized at the bend frame
  have hz : (X.bendWireDatum E false).IsCentral (X.bendWireDatum E false).root :=
    (X.bendWireDatum_laws E false).root_central
  have hzz : (X.bendWireDatum E false).prod (X.bendWireDatum E false).root (X.bendWireDatum E false).root =
      (X.bendWireDatum E false).root := (X.bendWireDatum_laws E false).root_idem
  have hJb : (X.bendWireDatum E false).OBimod (X.bendWireDatum_laws E false)
      (ocut (X.bendWireDatum E false) (X.bendWireDatum E false).root (oid (X.bendWireDatum_laws E false) [])) :=
    obimod_ocut hz (obimod_oid _ [])
  have hJi : ocomp (X.bendWireDatum_laws E false)
      (ocut (X.bendWireDatum E false) (X.bendWireDatum E false).root (oid (X.bendWireDatum_laws E false) []))
      (ocut (X.bendWireDatum E false) (X.bendWireDatum E false).root (oid (X.bendWireDatum_laws E false) [])) =
      ocut (X.bendWireDatum E false) (X.bendWireDatum E false).root (oid (X.bendWireDatum_laws E false) []) := by
    rw [← ocut_ocomp, ocomp_oid_left (X.bendWireDatum_laws E false) _ hJb.1, ocut_ocut (X.bendWireDatum_laws E false), hzz]
  have hJr := (NpC).bendWire_realized_ocutRoot R' cell.xfer cell.roots C cell.conj cell.keep X E rd hF.available false
  -- the vacua pass the root: it is a scalar of the whole lifts
  have hav : B.Cw.vacua.AvailableCuts (· = (X.bendWireDatum E false).root) := by
    apply RecordDatum.RecordVacua.availableCuts_of_projRule B.Fl hw
    · kernel_exact hz
    · kernel_exact hzz
    · rw [RecordDatum.RecordVacua.FusedLetters.flatConj_nil]
      · kernel_exact hJr
      · kernel_exact hJb.1
  have hsc := WireCell.lifts_scalar_of_available B.hC hav rfl (by kernel_exact hz)
  -- the strand of every test passes the root
  have hnat : ∀ i, ocut (X.bendWireDatum E false) (X.bendWireDatum E false).root
      ((cell.twoLetterTestsN (cellCodes cell Lc) L R' X E hK hO hn (RNatCell.bentCellOrbit cell (NC) R' X E)).proj i) =
      rcut (X.bendWireDatum_laws E false) (X.bendWireDatum E false).root
      ((cell.twoLetterTestsN (cellCodes cell Lc) L R' X E hK hO hn (RNatCell.bentCellOrbit cell (NC) R' X E)).proj i) := by
    intro i
    obtain ⟨hper, Hg, Hz, comp, kc, Dd, hB, hJ, rfl⟩ := id hLc
    have hrank : ∀ j, Cd.rank (Sum.inr (.comp j)) ≠ 0 := fun j => hF.ranked (.comp j) j HEq.rfl
    have hc := cell.testLettersN_cableNat_wire_sortsD hper (cell.cellSorts Hg Hz comp) kc Dd L R' X E hK hO UL hper₁ h₁
      h₂ hU hUL hn (cell.cellSorts_realizedBridge_bridged hper Hg Hz comp hB) hrank (by kernel_exact hX Hg Hz comp hJ)
      (RNatCell.bentCellOrbit cell _ R' X E) i [] (fun _ h => absurd h List.not_mem_nil)
      (ocut (X.bendWireDatum E false) (X.bendWireDatum E false).root (oid (X.bendWireDatum_laws E false) []))
      (by kernel_exact hJr) (by kernel_exact hJb) 1 one_ne_zero (by rw [inv_one, one_smul, hJi])
    exact TestStrand.nat_closed i hz (TestStrand.nat_of_cableNat i hJb hc)
  have hroot : TestScalar (WireCell.lifts A.C) T (I.datum.adjoinWire A.W).root := by
    kernel_exact (⟨hsc, hnat⟩ : TestScalar (WireCell.lifts B.Cw)
      (cell.twoLetterTestsN (cellCodes cell Lc) L R' X E hK hO hn (RNatCell.bentCellOrbit cell (NC) R' X E))
      (X.bendWireDatum E false).root)
  exact ⟨hex, hK, hO, T, by kernel_heq_refl, hTs, hroot, fun c₀ hc₀ hζ =>
    ⟨(hall c₀ hc₀ hζ).1, hTc c₀ hc₀, fun e' he' => (hall c₀ hc₀ hζ).2 T hTs hroot (hTc c₀ hc₀) e' he'⟩⟩

end SymPlGH.Paper.EntryForm
