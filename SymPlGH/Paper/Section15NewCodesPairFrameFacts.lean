module

public import SymPlGH.Paper.Section15NewCodesPairReaders
public import SymPlGH.Evaluation.Odd.Record.CompiledChoiceInputs

/-!
# The record frame at a cell for any new codes with an action of two of their codes

Theorem 15.1 (the position chosen first), Lemmas 15.17, 15.19 and 15.23.

At a cell (its fine data: the opening, the bank, the code of the centre) and any new codes `N` of the verification
component with a placement and an action `J` of two of their codes on the pair words (`PairCompReaders`), right linear
at every resolution, and whose copied-point pattern is central at every resolution:

* `RNatCell.PairFrameFacts`: the facts of the record frame at the cell (as `RNatFrameFacts`), the readers of the fused
  letters being those of the action `J` (`ResolvedChargedData.extendedReadersOfPair`);
* `RNatCell.exists_pairFrameFacts`: such a record frame exists at the frame slots of the cell, its field containing a
  given finite set of algebraic numbers at the resolution.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record PhysicalFrame SymPlGH.TwoSorted.MarkedRectangularOperator
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Structure (leftMulM rightMulM)

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

/-- **The record frame at the cell for new codes with an action of two of their codes** (Theorem 15.1 with the
position chosen first, Lemmas 15.17, 15.19, 13.25, 13.27 and 17.24): as `RNatFrameFacts`, the readers of the fused
letters being those of the action `J` (`ResolvedChargedData.extendedReadersOfPair`) and actual. -/
structure RNatCell.PairFrameFacts (cell : RNatCell S C finite) {N : FrobNewCodes S} {Np : N.Placement}
    {srt : Fin 2 → N.τ} (J : PairCompReaders Np srt) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
    (hright : J.PairRight R')
    (l₀' : Fin (Fintype.card (Cd.X (Sum.inl false)))) (r₀' : Fin (Fintype.card (Cd.X (Sum.inl true))))
    (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
      (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
    (E : X.ExtendedReaders) {q' : ℕ}
    (CL : RecordCodeLegs (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum
      (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).laws q')
    (PF : PhysicalFrame (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum q') : Prop where
  coords : ∀ t i, IsAlgebraic ℚ (R'.ι t i)
  resolution : ∀ t i, R'.ι t i ∈ X.L.complexEmbedding.range
  opening : ∀ x i, cell.O.res.ι x i ∈ X.L.complexEmbedding.range
  family : N.family.OverL X.L
  support : X.SupportRecord pair
  root : X.L.complexEmbedding X.root = 1
  pairReaders : ∃ hmem : ∀ j (i : Fin (X.base.slots (ResolvedChargedData.pairSrt srt j))) p q,
      X.pairReader J j i p q ∈ X.L.complexEmbedding.range, E = X.extendedReadersOfPair J hmem (hright X)
  readers : ∃ rd : ∀ j t, R'.toMergedFrameFull.ReadImg ((E.rs j).w.get t) (E.img j t),
    (Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).FusedReadersActual Cd R' X E rd
  available : ComplexRecordData.MinimalAvailableProj (C := X.complexData)
    ((Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).rangeFrameAct Cd R') X.h
  position : X.complexData.prod X.h (N.copiedPointPattern R' l₀' r₀') = X.h
  pos : 0 < q'
  closure : PhysicalClosure PF (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).laws CL
  top : TopWiring PF
  rays : ∀ (s t : Shape (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum.letters) (a : PF.Attach s)
    (b : PF.Attach t),
    (projectiveRay ℂ '' Set.range (PF.B.read' : Diagram PF.B.Gen (PF.physWord s a) (PF.physWord t b) → _)).Finite
  rootScalar : (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum.RootScalarAt
    (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).laws
  bends : (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum.StandardBends
  atoms : ∀ a, (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum.IsAtomIdem a →
    (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum.MinimalCentral a
  centralIdems : (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum.CentralIdemsFromField
    (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).laws
  sqrts : ∀ n ≤ q, ∃ root : X.L.K, X.L.complexEmbedding root = balancedCopyScale n
  centre : ∀ z ∈ RNatCell.centreEntries cell Cd, z ∈ X.L.complexEmbedding.range

/-- **The column map of the chain of the old reference into the regular frame is over the record field** at every
such record frame (Lemma 15.23). -/
theorem RNatCell.PairFrameFacts.chain_overL {cell : RNatCell S C finite} {N : FrobNewCodes S} {Np : N.Placement}
    {srt : Fin 2 → N.τ} {J : PairCompReaders Np srt} {Cd : N.family.Coords} {k' : ℕ} {R' : Cd.FrameResolution k'}
    {hright : J.PairRight R'}
    {l₀' : Fin (Fintype.card (Cd.X (Sum.inl false)))} {r₀' : Fin (Fintype.card (Cd.X (Sum.inl true)))}
    {X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
      (pointReaders R'.toSlotFrame (N.points R') (N.readers R'))}
    {E : X.ExtendedReaders} {q' : ℕ}
    {CL : RecordCodeLegs (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum
      (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).laws q'}
    {PF : PhysicalFrame (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum q'}
    (hF : RNatCell.PairFrameFacts cell J R' hright l₀' r₀' X E CL PF) :
    MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd cell.O R').K :=
  FrameChain.frameChainOf_K_overL_of_family S.outer N.G N.mixed Cd cell.O X.conj X.hconj R' hF.family hF.resolution
    hF.opening

set_option maxHeartbeats 3200000 in
/-- **The record frame exists at the cell's position for new codes with an action of two of their codes** (Theorem
15.1 with `h` of least rank among the nonzero available projections below the copied-point pattern, Lemma 15.17): at
coordinates of the extended family and a resolution of its regular frame with algebraic coordinates, the copied-point
pattern at the frame slots of the cell is a nonzero available projection, so the fused record with the readers of the
action exists rooted at a minimal nonzero available projection below it, with the frame parts and the scalar at the
root, its field containing the entries of the code of the centre and a given finite set of algebraic numbers. -/
theorem RNatCell.exists_pairFrameFacts (cell : RNatCell S C finite) {N : FrobNewCodes S} {Np : N.Placement}
    {srt : Fin 2 → N.τ} (J : PairCompReaders Np srt)
    (hright : ∀ {Cd : N.family.Coords} {k : ℕ} (R : Cd.FrameResolution k), J.PairRight R)
    (central : ∀ (Cd : N.family.Coords) {k : ℕ} (R : Cd.FrameResolution k)
      (l : Fin (Fintype.card (Cd.X (Sum.inl false)))) (r : Fin (Fintype.card (Cd.X (Sum.inl true)))),
      leftMulM R.toSlotFrame.mul (N.copiedPointPattern R l r) = rightMulM R.toSlotFrame.mul (N.copiedPointPattern R l r))
    (Z : ∀ (Cd : N.family.Coords) {k' : ℕ}, Cd.FrameResolution k' → Finset ℂ)
    (hZ : ∀ (Cd : N.family.Coords) {k' : ℕ} (R' : Cd.FrameResolution k'), (∀ t i, IsAlgebraic ℚ (R'.ι t i)) →
      ∀ z ∈ Z Cd R', IsAlgebraic ℚ z) :
    ∃ (Cd : N.family.Coords) (k' : ℕ) (R' : Cd.FrameResolution k')
      (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
        (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
      (E : X.ExtendedReaders) (q' : ℕ)
      (CL : RecordCodeLegs (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum
        (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).laws q')
      (PF : PhysicalFrame (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum q'),
      RNatCell.PairFrameFacts cell J R' (hright R') (cell.cellFrameSlot N Cd false cell.lastSlotL)
        (cell.cellFrameSlot N Cd true cell.lastSlotR) X E CL PF ∧ ∀ z ∈ Z Cd R', z ∈ X.L.complexEmbedding.range := by
  obtain ⟨Cd⟩ := N.family.nonempty_coords
  obtain ⟨k', R', hι⟩ := Cd.exists_frameResolution_algebraic N.family_algebraic
  obtain ⟨X, hmem, hR', hO', hX, hroot1, hfam, ⟨q', CL, hq, PF, hcl, htop, hfin⟩, hRS, hSB, hmin, hidems, hroots,
      hle, hZm, hav, hδ⟩ :=
    Np.exists_fusedFrame_pair_at_pattern cell.xfer cell.roots C cell.conj cell.keep finite cell.O cell.algebraic Cd R'
      J (hright R') hι (cell.cellFrameSlot N Cd false cell.lastSlotL) (cell.cellFrameSlot N Cd true cell.lastSlotR)
      (central Cd R' _ _) (Z Cd R' ∪ RNatCell.centreEntries cell Cd)
      (fun z hz => (Finset.mem_union.mp hz).elim (hZ Cd R' hι z)
        (RNatCell.centreEntries_algebraic cell N.family_algebraic Cd z))
  exact ⟨Cd, k', R', X, X.extendedReadersOfPair J hmem (hright R' X), q', CL, PF,
    ⟨hι, hR', hO', hfam, hX, hroot1, ⟨hmem, rfl⟩, ⟨_, hδ⟩, hav, hle, hq, hcl, htop, hfin, hRS, hSB, hmin, hidems,
      hroots, fun z hz => hZm z (Finset.mem_union_right _ hz)⟩,
    fun z hz => hZm z (Finset.mem_union_left _ hz)⟩

end SymPlGH.Evaluation.Odd.Record
