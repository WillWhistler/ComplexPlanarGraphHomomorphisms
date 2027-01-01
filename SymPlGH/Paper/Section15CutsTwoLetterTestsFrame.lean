module

public import SymPlGH.Paper.Section15Theorem1520Printed
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentNaturalDiag
public import SymPlGH.Evaluation.Odd.Record.Bent.BentFrameWiring
public import SymPlGH.Evaluation.Odd.Record.Cell.CellHostCellForm
public import SymPlGH.Util.KernelGoals

/-!
# Section 15.12, step 15.p.9.cuts at a record frame: the tests of the cuts at the actual codes of the cell

The tests of the cuts at the cell (`twoLetterTestsN`) need only their naturality for the passages of the extra words
(`TestNaturals`): at the total-zero pairs on the squares of the probes, and at every actual map with B2. At the codes of
the cell with the comparison codes on their sub-codes (Lemma 15.17) both come from the squares of the realizations of
the full codes with their bridges, restricted to the opened ranges of the sub-codes (Lemmas 15.16 and 15.17,
`cellNatural_diag_of_squares`, `cellNatural_diag_conjLift`).

* `cellNatural_diag_twoLetterPart`, `TestNaturals.ofDiag`: **the naturality of the tests at the codes of the cell with
  the comparison codes on their sub-codes**;
* `testNaturals_ownCodes`: the same at the codes of the cell on the cut range (`OwnCodesJ`);
* `twoLetterTests_otwistN`, `twoLetterTests_stableN`: the slot twists permute the tests;
* `twoLetterTests_wordN`, `testScalar_twoLetterTestsN`: a scalar passing the embedded letters lies in `𝒞`;
* `twoLetterTests_pulledBackN`: when the root lies in `𝒞`, every cut of `𝒞` is carried from a cut under `h c₀`;
* `EntryForm.theorem_15_20_twoLetterTests`: **the certification of Theorem 15.20 at the tests of the cuts of the
  cell**, at every record frame of the codes of the verification component.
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
open SymPlGH.Paper.Section15Steps
open scoped Kronecker

namespace RNatCell

open SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped _root_.SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.LObjY
  _root_.SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.AlphY
  _root_.SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.EActY

/-! ### The naturality of the tests at the codes of the cell with the comparison codes on their sub-codes -/

section Diag

variable (hper : 2 < period) (sc : RNatSort → CellSortCode Y) (kc : Fin 2 → ℕ)
  (Dd : ∀ j, CellDiagData Y (sc (.comp j)).K (sc (.comp j)).Pw (kc j))
  (L : CrossLaws (cellCodes Y (Y.sortsLeftD hper sc kc Dd)))
  {Cd : (openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L).family.Coords} {k' : ℕ}
  (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame ((openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L).letterSort c)}
  {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame
    (R'.carrierLetters (openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L).charged)
    (openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L).letterSort (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders) (hbr : ∀ t, RealizedBridge Y (Y.sortRealized (sc t) hper))

include hbr

/-- **The total-zero pairs on the squares of the probes are natural for the passages of the extra words** at the
codes of the cell with the comparison codes on their sub-codes (Lemmas 15.16 and 15.17): from the squares of the
realizations of the full codes with their bridges, by the projection rule. -/
theorem cellNatural_diag_twoLetterPart (b : Bool) :
    CellNatural Y (openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L) R' X E (Y.twoLetterPartHom b) :=
  Y.cellNatural_diag_of_squares hper sc kc Dd L R' X E (Y.twoLetterPartHom_actual b) fun t =>
    kPair_cutCab_square_idem Y (Y.sortRealized (sc t) hper) (listPassive S ((AlphY).rword (Y.twoLetterWord b)))
      (Y.realizeWire_act (Y.twoLetterPartHom_actual b)) (realizeWire_idem Y (Y.twoLetterPartHom_idem b))
      (realize_wholeBank_of_act Y (Y.realizeWire_act (Y.twoLetterPartHom_actual b))) _
      (listCable_hom_wire _ _) (treeCable_word _ _ (fun _ => rfl) _ rfl) (hbr t _ _)

/-- **The naturality of the tests at the codes of the cell with the comparison codes on their sub-codes** (Lemmas
15.16 and 15.17): the total-zero pairs by the projection rule, the actual maps with B2 by the checking rule, both from
the bridges of the full codes. -/
theorem TestNaturals.ofDiag :
    Y.TestNaturals (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L R' X E :=
  ⟨Y.cellNatural_diag_twoLetterPart hper sc kc Dd L R' X E hbr, fun hg hC =>
    Y.cellNatural_diag_conjLift hper sc kc Dd L R' X E hbr hg hC⟩

end Diag

/-- **The naturality of the tests at the codes of the cell on the cut range** (Lemma 15.17, `OwnCodesJ`): the grade
code and the code of the centre by their sort bridges, the comparison codes by their given bridges, on their
sub-codes. -/
theorem testNaturals_ownCodes {Lc : RNatSort → LeftOpenedCode S} (hLc : Y.OwnCodesJ Lc)
    (L : CrossLaws (cellCodes Y Lc)) {Cd : (openedNewCodes (cellCodes Y Lc) L).family.Coords} {k' : ℕ}
    (R' : Cd.FrameResolution k')
    {pts : ∀ c, SortPoints R'.toSlotFrame ((openedNewCodes (cellCodes Y Lc) L).letterSort c)}
    {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
    (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (openedNewCodes (cellCodes Y Lc) L).charged)
      (openedNewCodes (cellCodes Y Lc) L).letterSort (pointReaders R'.toSlotFrame pts rdr))
    (E : X.ExtendedReaders) : Y.TestNaturals (cellCodes Y Lc) L R' X E := by
  obtain ⟨hper, Hg, Hz, comp, kc, Dd, hB, -, rfl⟩ := hLc
  exact TestNaturals.ofDiag Y hper (Y.cellSorts Hg Hz comp) kc Dd L R' X E
    (Y.cellSorts_realizedBridge_bridged hper Hg Hz comp hB)

/-! ### The tests of the cuts at the cell: slot twists, `𝒞` and the pull-back of the cuts -/

section Tests

variable {τ : Type} [Fintype τ] [DecidableEq τ] (Dt : τ → OpenedCode S) (L : CrossLaws Dt)
  {Cd : (openedNewCodes Dt L).family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame ((openedNewCodes Dt L).letterSort c)}
  {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (openedNewCodes Dt L).charged)
    (openedNewCodes Dt L).letterSort (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer (openedNewCodes Dt L).G (openedNewCodes Dt L).mixed Cd Y.O R').K)
  (hO : MatOverL X.L Y.O.res.ι) (hn : Y.TestNaturals Dt L R' X E)

set_option hygiene false in
local notation "Rb" => X.bendWireDatum E false

set_option hygiene false in
local notation "lawsb" => X.bendWireDatum_laws E false

set_option hygiene false in
local notation "Ob" => bentCellOrbit Y (openedNewCodes Dt L) R' X E

set_option hygiene false in
local notation "pW" => ([RecordDatum.wireDual, RecordDatum.wire] : List (Fin (Rb).letters))

/-- **The slot twists move the tests of the cuts with their positions** at the base orbit of the cell: the twist by
`g` of the test at `(v, b)` is the test at `(g v, b)`. -/
theorem twoLetterTests_otwistN (g : (Rb).Perms) (i : (Y.twoLetterTestsN Dt L R' X E hK hO hn (Ob)).ι) :
    RecordDatum.otwist (lawsb) g ((Y.twoLetterTestsN Dt L R' X E hK hO hn (Ob)).proj i) =
      (Y.twoLetterTestsN Dt L R' X E hK hO hn (Ob)).proj ((Ob).act g i.1, i.2) := by
  show RecordDatum.otwist (lawsb) g (RecordDatum.SlotOrbit.mapAt (lawsb) (Ob)
      (Y.twoLetterPartReal (openedNewCodes Dt L) R' X E hK hO i.2) i.1) =
    RecordDatum.SlotOrbit.mapAt (lawsb) (Ob) (Y.twoLetterPartReal (openedNewCodes Dt L) R' X E hK hO i.2)
      ((Ob).act g i.1)
  refine RecordDatum.SlotOrbit.otwist_mapAt_stab (Ob) (fun k hk => ?_) g i.1
  obtain ⟨kl, kr⟩ := bentCellOrbit_fix Y (openedNewCodes Dt L) R' X E hk
  exact (X.bend_otwist E false k _).trans
    (otwist_realNat_stab Y (openedNewCodes Dt L) R' X E hK hO (Y.twoLetterPartHom i.2)
      (Y.twoLetterPartHom_actual i.2) k kl kr)

/-- **The slot twists permute the tests of the cuts at the cell** (`LiftTests.SlotStable`). -/
theorem twoLetterTests_stableN : (Y.twoLetterTestsN Dt L R' X E hK hO hn (Ob)).SlotStable := by
  intro g i
  refine ⟨((Ob).act g⁻¹ i.1, i.2), rfl, heq_of_eq ?_⟩
  have h := Y.twoLetterTests_otwistN Dt L R' X E hK hO hn g ((Ob).act g⁻¹ i.1, i.2)
  change _ = RecordDatum.SlotOrbit.mapAt (lawsb) (Ob)
      (Y.twoLetterPartReal (openedNewCodes Dt L) R' X E hK hO i.2) ((Ob).act g ((Ob).act g⁻¹ i.1)) at h
  rw [RecordDatum.SlotOrbit.act_act_inv] at h
  exact h

/-- **The word of every test of the cuts at the cell is four wire pairs.** -/
theorem twoLetterTests_wordN (O : RecordDatum.SlotOrbit (Rb)) (i : (Y.twoLetterTestsN Dt L R' X E hK hO hn O).ι) :
    (Y.twoLetterTestsN Dt L R' X E hK hO hn O).word i = (pW ++ pW) ++ (pW ++ pW) :=
  Y.cellWord_twoLetterWord Dt L R' X E i.2

/-- **A scalar of the whole lifts passing the embedded letters lies in `𝒞`** of the tests of the cuts at the cell
(step 15.p.9.cuts): its two actions agree on the four wire pairs of each test. -/
theorem testScalar_twoLetterTestsN (O : RecordDatum.SlotOrbit (Rb)) {W : (Rb).WholeLifts (lawsb)}
    {z : (Rb).Reg → X.L.K}
    (hz : (Rb).LetterCentralOn (lawsb) (Set.range (RecordDatum.wemb (R := X.fusedSys E.srt E.rs E.readerL))) z)
    (hs : W.Scalar z) : TestScalar W (Y.twoLetterTestsN Dt L R' X E hK hO hn O) z :=
  testScalar_of_word_pass hs (X.ocut_oid_wirePair_of_letterCentralOn E hz)
    (Y.twoLetterTests_wordN Dt L R' X E hK hO hn O)

/-- **Every cut of `𝒞` at the cell is carried from a cut under `h c₀`** (the step "the list is carried along a
string" and clause (CU)), for whole lifts with all slot permutations, an atom `c₀` of the scalars passing the embedded
letters read as one, and the root in `𝒞`. -/
theorem twoLetterTests_pulledBackN {W : (Rb).WholeLifts (lawsb)} (hW : W.Laws) (hall : ∀ g, g ∈ W.slotGroup)
    {c₀ : (Rb).Reg → X.L.K}
    (hc₀ : (W.scalarLetterAlgebra hW (Set.range (RecordDatum.wemb (R := X.fusedSys E.srt E.rs E.readerL)))).IsAtom c₀)
    (hζ : ∑ i, (Rb).reading i * c₀ i = 1)
    (hh : TestScalar W (Y.twoLetterTestsN Dt L R' X E hK hO hn (Ob)) (Rb).root)
    {e : (Rb).Reg → X.L.K} (he : IsPrintedCut W (Y.twoLetterTestsN Dt L R' X E hK hO hn (Ob)) e) :
    Paper.EntryForm.PulledBackUnder (W := W) (Y.twoLetterTestsN Dt L R' X E hK hO hn (Ob)) c₀ e :=
  Paper.EntryForm.printedCut_pulledBack hW hall hc₀ hζ (Y.twoLetterTests_stableN Dt L R' X E hK hO hn) hh
    (Y.testScalar_twoLetterTestsN Dt L R' X E hK hO hn (Ob) hc₀.1.1 hc₀.1.2) he

end Tests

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

set_option maxHeartbeats 3000000 in
/-- **The certification of Theorem 15.20 at the tests of the cuts of the cell** (step 15.p.9.cuts, the step "the list
is carried along a string" and clause (CU)), at every record frame of the codes of the verification component, the
cell's own codes on the cut range (Lemma 15.17): with the cell premises `B`, the wire cell of the form of the host of
the cell and the inputs `A` of the route of Theorem 15.20, the family `T` of the lifts of the two-letter parts at the
positions of the base orbit of the cell is permuted by the slot twists, every atom of the scalars passing the embedded
letters lies in its algebra `𝒞`, and when the root lies in `𝒞` every cut of `𝒞` is carried from a cut under `h c₀`
for every such atom `c₀` read as one. -/
theorem theorem_15_20_twoLetterTests {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P}
    {D : FramedProductData P Rp} {s : ℕ} (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s)
    (finite : C.HasFiniteRawType) (roots : D.ConjugationRoots)
    (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
    [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
    (Lc : RNatSort → LeftOpenedCode S) (L : CrossLaws (cellCodes cell Lc)) (hLc : cell.OwnCodesJ Lc)
    (Np : (NC).Placement) (hN : RNatCodes cell Np)
    {Cd : (NC).family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
    (X : ResolvedChargedData D (2 ^ s) R'.toSlotFrame (R'.carrierLetters (NC).charged) (NC).letterSort
      (pointReaders R'.toSlotFrame ((NC).points R') ((NC).readers R')))
    (E : X.ExtendedReaders) {q' : ℕ}
    (CL : RecordCodeLegs (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum
      (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).laws q')
    (PF : PhysicalFrame (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum q')
    (hF : RNatFrameFacts cell Np R' (cell.cellFrameSlot (NC) Cd false cell.lastSlotL)
      (cell.cellFrameSlot (NC) Cd true cell.lastSlotR) X E CL PF) :
    let I := X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws
    ∃ (rd : _) (hδ : _) (B : RNatCell.BentCellPremises cell Np R' X E) (Mb : _) (hMb : _) (hV : _) (hT : _) (hcr : _)
      (hcl : _) (hcov : _) (hcovr : _) (hor : _) (hS : _) (hP : _) (hw : _),
      RNatCell.HostCellForm cell (NC) Np R' X E (by kernel_exact B.Cw) ∧
    let A := frameClassInputs (Mb := Mb) rd hδ hF.available hF.support hF.atoms B hMb hV hT hcr hcl hcov hcovr hor hS
      hP hw
    ∃ (hK : MatOverL X.L (FrameChain.frameChainOf S.outer (NC).G (NC).mixed Cd cell.O R').K)
      (hO : MatOverL X.L cell.O.res.ι) (T : LiftTests (I.datum.adjoinWire A.W) (adjoinWire_laws I.laws A.hW)),
      HEq T (cell.twoLetterTestsN (cellCodes cell Lc) L R' X E hK hO (cell.testNaturals_ownCodes hLc L R' X E)
        (RNatCell.bentCellOrbit cell (NC) R' X E)) ∧
      T.SlotStable ∧
      (∀ c₀ : (I.datum.adjoinWire A.W).Reg → I.L.K,
        ((WireCell.lifts A.C).scalarLetterAlgebra (WireCell.lifts_laws A.hC) (Set.range wemb)).IsAtom c₀ →
          TestScalar (WireCell.lifts A.C) T c₀) ∧
      (TestScalar (WireCell.lifts A.C) T (I.datum.adjoinWire A.W).root →
        ∀ c₀ : (I.datum.adjoinWire A.W).Reg → I.L.K,
          ((WireCell.lifts A.C).scalarLetterAlgebra (WireCell.lifts_laws A.hC) (Set.range wemb)).IsAtom c₀ →
          ∑ i, (I.datum.adjoinWire A.W).reading i * c₀ i = 1 →
          ∀ e : (I.datum.adjoinWire A.W).Reg → I.L.K, IsPrintedCut (WireCell.lifts A.C) T e →
            PulledBackUnder (W := WireCell.lifts A.C) T c₀ e) := by
  intro I
  obtain ⟨rd, hδ, B, Mb, hMb, hV, hT, hcr, hcl, hcov, hcovr, hor, hS, hP, hw, hform, hrest⟩ :=
    theorem_15_20 C hs finite roots pair S cell (NC) Np hN R' X E CL PF hF
  refine ⟨rd, hδ, B, Mb, hMb, hV, hT, hcr, hcl, hcov, hcovr, hor, hS, hP, hw, hform, ?_⟩
  intro A
  obtain ⟨U, e, mu, u, K, Pi, Pp, UL, hK, hO, -⟩ := hform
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
  exact ⟨hK, hO, T, by kernel_heq_refl, hTs, hTc, fun hh c₀ hc₀ hζ e' he' =>
    (hrest.2 c₀ hc₀ hζ).2 T hTs hh (hTc c₀ hc₀) e' he'⟩

end SymPlGH.Paper.EntryForm
