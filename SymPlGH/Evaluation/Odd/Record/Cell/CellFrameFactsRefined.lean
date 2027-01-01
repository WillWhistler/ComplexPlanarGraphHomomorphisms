module

public import SymPlGH.Evaluation.Odd.Record.CompiledChoiceInputs
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentRefinedFacts
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedHeadCutsField

/-!
# The record frame of the cell at the refined readers of the comparison codes (Section 15)

Theorem 15.1 (the old cell `c₀ = (l₀, r₀)`, and `h` of least rank among the nonzero available projections below
`P_(c₀)`), Lemma 15.17, Section 13.

* `RNatCell.exists_rnatFrameFacts_extra`, `RNatCell.exists_rnatFrameFacts`: **the record frame exists at the cell's
  position**, with the readers of the fused letters the refined readers of the comparison codes: the fused record with
  the readers of `J` rooted at a minimal nonzero available projection below the copied-point pattern, its field
  containing the entries of the head cuts, the head cuts of `J` at the places of two old codes read on their legs with
  the counts of their pieces, and the frame parts and the scalar at the root at the refined readers;
* `atCompiledChoicePos_of`, `atCompiledChoicePos_of_openInputs`: one compilation with its support data at every support
  pair from the inputs of the odd record evaluation.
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

section Cell

variable {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

set_option maxHeartbeats 610000 in
/-- **The record frame exists at the cell's position for the codes of the verification component** (Theorem 15.1, with
`h` of least rank among the nonzero available projections below `P_(c₀)`; Lemma 15.17, Section 13): at coordinates of
the extended family and a resolution of its regular frame with algebraic coordinates, the copied-point pattern at the
places of `l₀`, `r₀` is a nonzero available projection with algebraic entries, so the fused record with the readers
of `J` exists rooted at a minimal nonzero available projection below it, its field containing the entries of the head
cuts, and at the refined readers of the head cuts of `J` (read on their legs, with the counts of their pieces) it has
the frame parts and the scalar at the root. -/
theorem RNatCell.exists_rnatFrameFacts_extra (cell : RNatCell S C finite) {N : FrobNewCodes S} {Np : N.Placement}
    (hN : RNatCodes cell Np) (Z : ∀ (Cd : N.family.Coords) {k' : ℕ}, Cd.FrameResolution k' → Finset ℂ)
    (hZ : ∀ (Cd : N.family.Coords) {k' : ℕ} (R' : Cd.FrameResolution k'), (∀ t i, IsAlgebraic ℚ (R'.ι t i)) →
      ∀ z ∈ Z Cd R', IsAlgebraic ℚ z) :
    ∃ (Cd : N.family.Coords) (k' : ℕ) (R' : Cd.FrameResolution k')
      (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
        (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
      (E : X.ExtendedReaders) (q' : ℕ)
      (CL : RecordCodeLegs (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum
        (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).laws q')
      (PF : PhysicalFrame (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum q'),
      RNatFrameFacts cell Np R' (cell.cellFrameSlot N Cd false cell.lastSlotL)
        (cell.cellFrameSlot N Cd true cell.lastSlotR) X E CL PF ∧ ∀ z ∈ Z Cd R', z ∈ X.L.complexEmbedding.range := by
  obtain ⟨Lc, L, J, hNe, hLc, hNp⟩ := hN.own
  subst hNe
  obtain ⟨Cd₀⟩ := (openedNewCodes (cellCodes cell Lc) L).family.nonempty_coords
  let Cd : (openedNewCodes (cellCodes cell Lc) L).family.Coords :=
    { Cd₀ with rank := fun s => match s with | .inr (.comp _) => 1 | _ => 0 }
  have hrank : ∀ (t : RNatSort) (j : Fin 2), HEq t (RNatSort.comp j) → Cd.rank (Sum.inr t) ≠ 0 := by
    intro t j ht
    obtain rfl := eq_of_heq ht
    exact Nat.one_ne_zero
  obtain ⟨k', R', hι⟩ := Cd.exists_frameResolution_algebraic (openedNewCodes (cellCodes cell Lc) L).family_algebraic
  have hEv := Np.copiedPointPattern_frameAvailable cell.xfer cell.roots C cell.conj cell.keep finite R'
    (cell.cellFrameSlot (openedNewCodes (cellCodes cell Lc) L) Cd false cell.lastSlotL)
      (cell.cellFrameSlot (openedNewCodes (cellCodes cell Lc) L) Cd true cell.lastSlotR) (hN.central Cd R' _ _)
  have hactAdj : Np.JActualAdj (J R').1.toOpenedCompReaders := by
    obtain rfl := eq_of_heq hNp
    exact RNatCell.cellPlacement_jActualAdj cell _ L _
  obtain ⟨Zc, hZc, hJc⟩ := (J R').2.2
  obtain ⟨hper', Hg, Hz', comp, kc, Dd, hbr, -, hLe⟩ := id hLc
  classical
  obtain ⟨X, E₀, hR', hO', hX, hroot1, -, -, -, -, hmin, hidems, hroots, hle, -, hZm₀, hav, hmem, hE₀⟩ :=
    Np.exists_fusedFrame_le_extra cell.xfer cell.roots C cell.conj cell.keep finite cell.O cell.algebraic Cd R'
      (J R').1.toOpenedCompReaders (J R').2.1 hactAdj hι hEv
      ((openedNewCodes (cellCodes cell Lc) L).copiedPointPattern_ne_zero R' _ _)
      ((openedNewCodes (cellCodes cell Lc) L).copiedPointPattern_algebraic R' _ _ hι)
      (((((openedNewCodes (cellCodes cell Lc) L).family.entries ∪ RNatCell.centreEntries cell Cd) ∪ Z Cd R') ∪
        ResolvedChargedData.headCutEntriesAt (Dt := cellCodes cell Lc) (L := L) R' (copiedPt S)) ∪ Zc Cd R' ∪
        RNatCell.diagEntries Cd (cell.cellSorts Hg Hz' comp) kc Dd)
      (fun z hz => (Finset.mem_union.mp hz).elim (fun hz => (Finset.mem_union.mp hz).elim
        (fun hz => (Finset.mem_union.mp hz).elim (fun hz => (Finset.mem_union.mp hz).elim
          (fun hz => (Finset.mem_union.mp hz).elim
            ((openedNewCodes (cellCodes cell Lc) L).family.entries_algebraic
              (openedNewCodes (cellCodes cell Lc) L).family_algebraic z)
            (RNatCell.centreEntries_algebraic cell (openedNewCodes (cellCodes cell Lc) L).family_algebraic Cd z))
          (hZ Cd R' hι z))
        (ResolvedChargedData.headCutEntriesAt_algebraic R' (copiedPt S) hι z)) (hZc Cd R' hι z))
        (RNatCell.diagEntries_algebraic Cd (cell.cellSorts Hg Hz' comp) kc Dd hper'
          (openedNewCodes (cellCodes cell Lc) L).family_algebraic z))
  have hZm : ∀ z ∈ ((((openedNewCodes (cellCodes cell Lc) L).family.entries ∪ RNatCell.centreEntries cell Cd) ∪
      Z Cd R') ∪ ResolvedChargedData.headCutEntriesAt (Dt := cellCodes cell Lc) (L := L) R' (copiedPt S)) ∪ Zc Cd R',
      z ∈ X.L.complexEmbedding.range := fun z hz => hZm₀ z (Finset.mem_union_left _ hz)
  have hDg : ∀ z ∈ RNatCell.diagEntries Cd (cell.cellSorts Hg Hz' comp) kc Dd, z ∈ X.L.complexEmbedding.range :=
    fun z hz => hZm₀ z (Finset.mem_union_right _ hz)
  subst hE₀
  have hfield : ∀ z ∈ ResolvedChargedData.headCutEntriesAt (Dt := cellCodes cell Lc) (L := L) R' (copiedPt S),
      z ∈ X.L.complexEmbedding.range := fun z hz => hZm z (Finset.mem_union_left _ (Finset.mem_union_right _ hz))
  obtain ⟨H, HL, LR, hcnt, hHA, hHZ, hHZc⟩ := hJc Cd R' X hmem ((J R').2.1 X) hfield
    (fun z hz => hZm z (Finset.mem_union_right _ hz)) hidems
  have hδ := Np.refinedReadersActual cell.xfer cell.roots C cell.conj cell.keep R' X (J R').1.toOpenedCompReaders hmem
    ((J R').2.1 X) hactAdj hHA (eq_of_heq hNp)
  have hcoup := X.couponsFlat_of_supportRecord (H.refinedExtended HL LR) hX C
  obtain ⟨q', CL, hq, PF, hcl, htop, hfin⟩ :=
    (Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).fused_frameParts
    (Np.familyRanges_full cell.xfer cell.roots C cell.conj cell.keep) (local_emptyWire cell.xfer S.charts cell.roots C
      cell.conj cell.keep) Cd R' X (H.refinedExtended HL LR) C cell.positive
    (ResolvedChargedData.refinedReadImg R' X LR (jReadImg R') hHA.readImg)
    (X.fusedInputsSys (H.refinedExtended HL LR).srt (H.refinedExtended HL LR).rs (H.refinedExtended HL LR).readerL
      (H.refinedExtended HL LR).readerLaws).laws
    (fun h => local_adjoint C cell.conj cell.keep h) finite hav hδ hcoup
  have hRS : (X.fusedInputsSys (H.refinedExtended HL LR).srt (H.refinedExtended HL LR).rs
      (H.refinedExtended HL LR).readerL (H.refinedExtended HL LR).readerLaws).datum.RootScalarAt
      (X.fusedInputsSys (H.refinedExtended HL LR).srt (H.refinedExtended HL LR).rs
        (H.refinedExtended HL LR).readerL (H.refinedExtended HL LR).readerLaws).laws :=
    (Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).fused_rootScalarAt
    (Np.familyRanges_full cell.xfer cell.roots C cell.conj cell.keep) (local_emptyWire cell.xfer S.charts cell.roots C
      cell.conj cell.keep) Cd R' X (H.refinedExtended HL LR) C cell.positive
    (ResolvedChargedData.refinedReadImg R' X LR (jReadImg R') hHA.readImg)
    (X.fusedInputsSys (H.refinedExtended HL LR).srt (H.refinedExtended HL LR).rs (H.refinedExtended HL LR).readerL
      (H.refinedExtended HL LR).readerLaws).laws
    (fun h => local_adjoint C cell.conj cell.keep h) finite hav hδ hcoup
  exact ⟨Cd, k', R', X, H.refinedExtended HL LR, q', CL, PF, ⟨hι, hR', hO',
    (openedNewCodes (cellCodes cell Lc) L).family.overL_of_entries fun z hz =>
      hZm z (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ hz)))), hX, hroot1,
    ⟨ResolvedChargedData.refinedReadImg R' X LR (jReadImg R') hHA.readImg, hδ⟩,
    ⟨Lc, L, J, rfl, hLc, hNp, (cell.readersAtOpened_rfl J R' X _).mpr ⟨hmem, H, HL, LR, hHA, hcnt, hHZ, hHZc, rfl⟩,
      hper', Hg, Hz', comp, kc, Dd, hbr, hLe, hDg⟩,
    hav, hle, hq, hcl, htop, hfin, hRS, X.fusedInputsSys_standardBends _ _ _ _, hmin, hidems, hroots,
    fun z hz => hZm z (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ hz)))), hrank⟩,
    fun z hz => hZm z (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hz)))⟩

/-- **The record frame exists at the cell's position for the codes of the verification component**
(`RNatCell.exists_rnatFrameFacts_extra` with no further entries). -/
theorem RNatCell.exists_rnatFrameFacts (cell : RNatCell S C finite) {N : FrobNewCodes S} {Np : N.Placement}
    (hN : RNatCodes cell Np) :
    ∃ (Cd : N.family.Coords) (k' : ℕ) (R' : Cd.FrameResolution k')
      (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
        (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
      (E : X.ExtendedReaders) (q' : ℕ)
      (CL : RecordCodeLegs (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum
        (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).laws q')
      (PF : PhysicalFrame (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum q'),
      RNatFrameFacts cell Np R' (cell.cellFrameSlot N Cd false cell.lastSlotL)
        (cell.cellFrameSlot N Cd true cell.lastSlotR) X E CL PF := by
  obtain ⟨Cd, k', R', X, E, q', CL, PF, h, -⟩ :=
    cell.exists_rnatFrameFacts_extra hN (fun _ _ _ => ∅) (fun _ _ _ _ _ h => absurd h (Finset.notMem_empty _))
  exact ⟨Cd, k', R', X, E, q', CL, PF, h⟩


end Cell

/-- **One compilation with its support data at every support pair from the three inputs** (Section 15): at a
support pair, the charged support data, a cell with codes of the verification component and the record frame rooted
below the cell's position (`RNatCell.exists_rnatFrameFacts`); the fused datum has the snake identities of its letters;
the parts of the complete entries at the frame for every top label, and the programs of the cap tests of the
compilation with the frame parts give its support data. -/
theorem atCompiledChoicePos_of (hplace : RNatPlacement) (hentry : RNatEntry) (htests : RNatCapTests) :
    AtCompiledChoicePos := by
  intro q P Rp D s C hs finite roots pair _ _
  have : Nonempty pair.rightSupport := pair.right.rightSupport_nonempty.to_subtype
  have : Nonempty pair.leftSupport := pair.left.swapShores.rightSupport_nonempty.to_subtype
  obtain ⟨S⟩ := nonempty_chargedSupportInputs D (2 ^ s) C finite roots pair
  obtain ⟨cell, N, Np, hN⟩ := hplace C hs finite roots pair S
  obtain ⟨Cd, k', R', X, E, q', CL, PF, hF⟩ := cell.exists_rnatFrameFacts hN
  exact ⟨X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws, X.fusedBend_snakeSys E.srt E.rs E.readerL,
    hentry C hs finite roots pair S cell N Np hN R' X E CL PF hF,
    X.compiledSupport_of_capTestPhysSys E.srt E.rs E.readerL E.readerLaws hF.pos CL PF hF.closure hF.top hF.rays
      hF.rootScalar (htests C hs finite roots pair S cell N Np hN R' X E CL PF hF)⟩

/-- **One compilation with its support data at every support pair from the inputs of the odd record evaluation**
(Section 15). -/
theorem atCompiledChoicePos_of_openInputs (h : CompiledChoiceOpenInputs) : AtCompiledChoicePos :=
  atCompiledChoicePos_of (rnatPlacement_of_codesAtCells h.codes) h.entry h.capTests

end SymPlGH.Evaluation.Odd.Record
