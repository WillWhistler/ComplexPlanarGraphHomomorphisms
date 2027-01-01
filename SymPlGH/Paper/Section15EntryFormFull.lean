module

public import SymPlGH.Paper.Section15FamilyEntryEveryField
public import SymPlGH.Paper.Section15BundlesOneNumbering
public import SymPlGH.Evaluation.Odd.Record.Cell.CellFrameFactsRefined

/-!
# Theorem 15.20 at the cell, the codes and the record frame of the print

Theorem 15.20 (the form of one entry) at the objects of Section 15: every two-power cyclic presentation of entry period
`2^s`, `s ≥ 2`, of finite raw type is presented, with the same weighted matrix, over a field with a conjugation and the
square roots (`RootsPresentationOf`); at that presentation, at every support pair, every charged support datum and
every cell, there are the cell's own codes (Lemma 15.67) and the record frame rooted at a minimal available projection
below the place of the cell (Theorem 15.1), and at them Theorem 15.20 holds as in `theorem_15_20_printed_all`, with
the class corners `Mb` nonempty at every atom read as one (`theorem_15_20_everyField_full`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.EntryForm

open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Even.Record (pointReaders)
open SymPlGH.Evaluation.Odd.Record
open RecordDatum RecordDatum.WholeLifts
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Paper.Section15Steps SymPlGH.Paper.Section15

set_option hygiene false in
local notation "NC" => openedNewCodes (cellCodes cell Lc) L

set_option hygiene false in
local notation "NpC" => cellPlacement cell (cellCodes cell Lc) L

set_option maxHeartbeats 3000000 in
/-- **Theorem 15.20 at the record frame of a cell**, with the class corners nonempty: at a record frame of the cell's
own codes, the conclusion of `theorem_15_20_printed_all`, and at every atom `c₀` of the scalars of the whole lifts
passing the embedded letters read as one there is a class corner `e` of `c₀` (`Mb c₀ e`) above an atom read as one. -/
def EntryFormAtFrame {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P}
    {D : FramedProductData P Rp} {s : ℕ} {C : FramedCyclicPresentation D (2 ^ s)}
    {finite : C.HasFiniteRawType}
    {pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))} [Nonempty pair.rightSupport]
    [Nonempty pair.leftSupport] {S : ChargedSupportInputs D (2 ^ s) pair} (cell : RNatCell S C finite)
    (Lc : RNatSort → LeftOpenedCode S) (L : CrossLaws (cellCodes cell Lc)) (hLc : cell.OwnCodesJ Lc)
    {Cd : (NC).family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
    (X : ResolvedChargedData D (2 ^ s) R'.toSlotFrame (R'.carrierLetters (NC).charged) (NC).letterSort
      (pointReaders R'.toSlotFrame ((NC).points R') ((NC).readers R')))
    (E : X.ExtendedReaders) {q' : ℕ}
    (CL : RecordCodeLegs (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum
      (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).laws q')
    (PF : PhysicalFrame (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum q')
    (hF : RNatFrameFacts cell (NpC) R' (cell.cellFrameSlot (NC) Cd false cell.lastSlotL)
      (cell.cellFrameSlot (NC) Cd true cell.lastSlotR) X E CL PF) : Prop :=
    let I := X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws
    ∃ (rd : _) (hδ : _) (B : RNatCell.BentCellPremises cell (NpC) R' X E) (Mb : _) (hMb : _) (hV : _) (hT : _)
      (hcr : _) (hcl : _) (hcov : _) (hcovr : _) (hor : _) (hS : _) (hP : _) (hw : _),
      RNatCell.HostCellForm cell (NC) (NpC) R' X E (by kernel_exact B.Cw) ∧
    let A := frameClassInputs (Mb := Mb) rd hδ hF.available hF.support hF.atoms B hMb hV hT hcr hcl hcov hcovr hor hS
      hP hw
    (∃ c₀ : (I.datum.adjoinWire A.W).Reg → I.L.K,
        ((WireCell.lifts A.C).scalarLetterAlgebra (WireCell.lifts_laws A.hC) (Set.range wemb)).IsAtom c₀ ∧
          ∑ i, (I.datum.adjoinWire A.W).reading i * c₀ i = 1) ∧
    (∀ c₀ : (I.datum.adjoinWire A.W).Reg → I.L.K,
        ((WireCell.lifts A.C).scalarLetterAlgebra (WireCell.lifts_laws A.hC) (Set.range wemb)).IsAtom c₀ →
        ∑ i, (I.datum.adjoinWire A.W).reading i * c₀ i = 1 →
        ∃ (e : (I.datum.adjoinWire A.W).Reg → I.L.K) (k : (WireCell.lifts A.C).Atom), Mb c₀ e ∧
          (I.datum.adjoinWire A.W).prod k.1 e = k.1 ∧ (I.datum.adjoinWire A.W).prod k.1 c₀ = k.1 ∧
          ∑ i, (I.datum.adjoinWire A.W).reading i * k.1 i = 1) ∧
    ∃ (hK : MatOverL X.L (FrameChain.frameChainOf S.outer (NC).G (NC).mixed Cd cell.O R').K)
      (hO : MatOverL X.L cell.O.res.ι) (T : LiftTests (I.datum.adjoinWire A.W) (adjoinWire_laws I.laws A.hW)),
      HEq T (cell.twoLetterTestsN (cellCodes cell Lc) L R' X E hK hO (cell.testNaturals_ownCodes hLc L R' X E)
        (RNatCell.bentCellOrbit cell (NC) R' X E)) ∧
      T.SlotStable ∧ TestScalar (WireCell.lifts A.C) T (I.datum.adjoinWire A.W).root ∧
      ∀ c₀ : (I.datum.adjoinWire A.W).Reg → I.L.K,
        ((WireCell.lifts A.C).scalarLetterAlgebra (WireCell.lifts_laws A.hC) (Set.range wemb)).IsAtom c₀ →
        ∑ i, (I.datum.adjoinWire A.W).reading i * c₀ i = 1 →
        EntryRouteClassInputs.FormAtEveryPrintedCutOneProgram A c₀ ∧
          EntryRouteClassInputs.FormAtEveryPrintedTreeMapOneProgram A c₀
          (printInterface I.laws A.W A.hW · (fun w _ => rays_finite_termOf hF.closure hF.top hF.rays [] w)) ∧
          TestScalar (WireCell.lifts A.C) T c₀ ∧
          ∀ e : (I.datum.adjoinWire A.W).Reg → I.L.K, IsPrintedCut (WireCell.lifts A.C) T e →
            PulledBackUnder (W := WireCell.lifts A.C) T c₀ e

set_option maxHeartbeats 3000000 in
/-- **Theorem 15.20 at every record frame of the cell's own codes**, with the class corners nonempty: from
`theorem_15_20_printed_all`, the class corners at an atom `c₀` read as one being nonempty by the cover of the top
labels (`MemberCover`) at the atom of the whole lifts read as one below `c₀` (`exists_atom_reads_below`). -/
theorem entryFormAtFrame {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P}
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
    EntryFormAtFrame cell Lc L hLc R' X E CL PF hF := by
  obtain ⟨rd, hδ, B, Mb, hMb, hV, hT, hcr, hcl, hcov, hcovr, hor, hS, hP, hw, hcw, hex, hK, hO, T, hTe, hTs, hTS,
    hall⟩ := theorem_15_20_printed_all C hs finite roots pair S cell Lc L hLc hN R' X E CL PF hF
  refine ⟨rd, hδ, B, Mb, hMb, hV, hT, hcr, hcl, hcov, hcovr, hor, hS, hP, hw, hcw, hex, fun c₀ hc₀ hζ => ?_,
    hK, hO, T, hTe, hTs, hTS, hall⟩
  obtain ⟨k, hk, hkr⟩ := WholeLifts.exists_atom_reads_below _ hc₀ hζ
  obtain ⟨e, he, hke⟩ := hcov c₀ hc₀ hζ k hk 1 (by
    erw [inv_one, (adjoinWire_laws (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).laws
      (RecordDatum.WireLetters.Laws.toBend (X.fused_dual_dualSys E.srt E.rs E.readerL)
      (X.fusedWire_lawsSys E.srt E.rs E.readerL false))).slotAction_one, Matrix.one_mulVec]; exact hkr)
  exact ⟨e, k, he, hke, hk, hkr⟩

set_option maxHeartbeats 3000000 in
/-- **Theorem 15.20 (the form of one entry)** at the objects of the print: every two-power cyclic presentation of
entry period `2^s`, `s ≥ 2`, of finite raw type is presented, with the same weighted matrix, over a field with a
conjugation and the square roots, with finite raw type (`RootsPresentationOf`); at that presentation, at every support
pair, every charged support datum `S` and every cell, there are the cell's own codes `Lc` with their laws `L`, their
readers on the cut range (`OwnCodesJ`) and the codes of the verification component at their placement (`RNatCodes`,
Lemma 15.67), and a record frame `(Cd, R', X, E, CL, PF)` of these codes rooted below the place of the cell with its
facts (`RNatFrameFacts`, Theorem 15.1), and at them Theorem 15.20 holds (`EntryFormAtFrame`: the form of one entry at
every printed cut under `h`, for the tree maps of state coupons, the maps `c(z)` and every tree map of realisable nodes
of bounded size, with one list and one program, the class corners nonempty at every atom read as one). -/
theorem theorem_15_20_everyField_full {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P}
    {D : FramedProductData P Rp} {s : ℕ} (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s)
    (finite : C.HasFiniteRawType) :
    ∃ (P' : Presentation (q ^ 1) (q ^ 1)) (R' : ResiduePalette P') (D' : FramedProductData P' R')
      (C' : FramedCyclicPresentation D' (2 ^ s)) (finite' : C'.HasFiniteRawType) (_ : D'.ConjugationRoots),
      RootsPresentationOf D C D' C' ∧
      ∀ (pair : OddSupportPair (FramedCyclicPresentation.localPalette D' (2 ^ s))),
        haveI : Nonempty pair.rightSupport := pair.right.rightSupport_nonempty.to_subtype
        haveI : Nonempty pair.leftSupport := pair.left.swapShores.rightSupport_nonempty.to_subtype
        ∀ (S : ChargedSupportInputs D' (2 ^ s) pair) (cell : RNatCell S C' finite'),
        ∃ (Lc : RNatSort → LeftOpenedCode S) (L : CrossLaws (cellCodes cell Lc)) (hLc : cell.OwnCodesJ Lc)
          (_ : RNatCodes cell (NpC)) (Cd : (NC).family.Coords) (k' : ℕ) (R' : Cd.FrameResolution k')
          (X : ResolvedChargedData D' (2 ^ s) R'.toSlotFrame (R'.carrierLetters (NC).charged) (NC).letterSort
            (pointReaders R'.toSlotFrame ((NC).points R') ((NC).readers R')))
          (E : X.ExtendedReaders) (q' : ℕ)
          (CL : RecordCodeLegs (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum
            (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).laws q')
          (PF : PhysicalFrame (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum q')
          (hF : RNatFrameFacts cell (NpC) R' (cell.cellFrameSlot (NC) Cd false cell.lastSlotL)
            (cell.cellFrameSlot (NC) Cd true cell.lastSlotR) X E CL PF),
          EntryFormAtFrame cell Lc L hLc R' X E CL PF hF := by
  obtain ⟨P', R', D', C', roots', finite', rep⟩ := exists_rootsPresentation C finite
  refine ⟨P', R', D', C', finite', roots', rep, fun pair => ?_⟩
  have : Nonempty pair.rightSupport := pair.right.rightSupport_nonempty.to_subtype
  have : Nonempty pair.leftSupport := pair.left.swapShores.rightSupport_nonempty.to_subtype
  intro S cell
  obtain ⟨N, Np, hN⟩ := lemma_15_67 C' hs finite' roots' pair S cell
  obtain ⟨Lc, L, J, hNe, hLc, hNp⟩ := hN.own
  subst hNe
  obtain rfl := eq_of_heq hNp
  obtain ⟨Cd, k', R'', X, E, q', CL, PF, hF⟩ := cell.exists_rnatFrameFacts hN
  exact ⟨Lc, L, hLc, hN, Cd, k', R'', X, E, q', CL, PF, hF,
    entryFormAtFrame C' hs finite' roots' pair S cell Lc L hLc hN R'' X E CL PF hF⟩

/-- **Theorem 15.20 (the form of one entry).** The printed statement: `theorem_15_20_everyField_full`. -/
alias theorem_15_20_everyField := theorem_15_20_everyField_full

end SymPlGH.Paper.EntryForm
