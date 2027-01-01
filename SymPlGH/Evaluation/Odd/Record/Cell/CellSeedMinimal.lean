module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellMemberRoots
public import SymPlGH.Evaluation.Odd.Record.CopiedPointCentral
public import SymPlGH.Evaluation.Odd.Record.BendSlotActionAlpha
public import SymPlGH.Evaluation.Odd.Record.Bent.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The slot translates of the root are minimal available (Lemmas 13.27 and 15.17 and Theorem 15.1)

Lemma 15.17 (available projections), Theorem 15.1 (the root below the
position, and at the moved positions), Lemma 13.19 (slot products, units, adjoints and permutations on the
full frame are actual), Lemma 13.27.

Read in `ℂ`, the slot action of the bend datum is the slot twist of the frame (`bendWire_slotAction_map_eq_αB`), the
slot permutations preserve the actual elements of the frame (`CodeRanges.rangeFrameAct_slotAction`) and so carry
minimal nonzero available projections to minimal nonzero available projections (`minimalAvailableProj_slotAction`).
An element whose image is a minimal nonzero available projection is minimal available (`RNatCell.minimalAvail_of_emb`).
Hence every slot translate `α_g h` of the root is minimal available (`RNatCell.minimalAvail_slotAction_root`), the
seed of the member class of a top label.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes PhysicalFrame
open SymPlGH.Even.Record (pointReaders)
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum

section HostData

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

open scoped RNatCell.Notation.Eb RNatCell.Notation.Ib RNatCell.Notation.Wb RNatCell.Notation.hWb RNatCell.Notation.Rb
  RNatCell.Notation.lawsb_4 RNatCell.Notation.rdW RNatCell.Notation.AtI_2 RNatCell.Notation.WFPB_3 Notation.SAB

namespace RNatCell

variable (Y : RNatCell S C finite) {N : FrobNewCodes S} (Np : N.Placement) {Cd : N.family.Coords} {k' : ℕ}
  (R' : Cd.FrameResolution k')
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
  (E : X.ExtendedReaders)

variable {Y Np R' X E}

/-- **An element whose image is a minimal nonzero available projection is minimal available** (Section 15). -/
theorem minimalAvail_of_emb {z : (Rb).Reg → X.L.K}
    (hz : ComplexRecordData.MinimalAvailableProj (C := X.complexData)
      ((Np.familyRanges Y.xfer Y.roots C Y.conj Y.keep).rangeFrameAct Cd R') (fun a => X.L.complexEmbedding (z a))) :
    RecordDatum.MinimalAvail (Rb) (cellAvail Y Np R' X E) z := by
  refine ⟨hz.1, ?_, fun p hp hpz => ?_⟩
  · intro h0
    apply hz.2.1
    funext a
    show X.L.complexEmbedding (z a) = 0
    rw [h0]
    exact map_zero _
  · have he : X.complexData.prod (fun a => X.L.complexEmbedding (p a)) (fun a => X.L.complexEmbedding (z a)) =
        fun a => X.L.complexEmbedding (p a) :=
      funext fun i => (emb_bendAdjoin_prod R' X E p z i).symm.trans (congrArg X.L.complexEmbedding (congrFun hpz i))
    rcases hz.2.2 _ hp he with h0 | h1
    · left
      funext a
      exact X.L.complexEmbedding.injective ((congrFun h0 a).trans (map_zero _).symm)
    · right
      funext a
      exact X.L.complexEmbedding.injective (congrFun h1 a)

/-- **Every slot translate of the root is minimal available** (Theorem 15.1 at the moved position;
Lemmas 13.19 and 13.27): when the image of the root is a minimal nonzero available projection, so is the image of `α_g
h`, the slot twist of the frame applied to it. -/
theorem minimalAvail_slotAction_root
    (hav : ComplexRecordData.MinimalAvailableProj (C := X.complexData)
      ((Np.familyRanges Y.xfer Y.roots C Y.conj Y.keep).rangeFrameAct Cd R') X.h)
    (g : (Rb).Perms) :
    RecordDatum.MinimalAvail (Rb) (cellAvail Y Np R' X E) ((Rb).slotAction g *ᵥ (Rb).root) := by
  apply minimalAvail_of_emb
  have hm : ((Rb).slotAction g).map X.L.complexEmbedding = X.αB g := by
    kernel_exact X.bendWire_slotAction_map_eq_αB E g
  have hv : (fun a => X.L.complexEmbedding (((Rb).slotAction g *ᵥ (Rb).root) a)) = X.αB g *ᵥ X.h := by
    funext i
    rw [← hm, ← emb_bendAdjoin_root R' X E]
    exact RingHom.map_mulVec _ _ _ i
  have h2 := minimalAvailableProj_slotAction R'.toSlotFrame _ _
    (fun g' z hz => (Np.familyRanges Y.xfer Y.roots C Y.conj Y.keep).rangeFrameAct_slotAction
      (local_emptyWire Y.xfer S.charts Y.roots C Y.conj Y.keep) Cd R' g' z hz) g hav
  kernel_exact (congrArg (fun w => ComplexRecordData.MinimalAvailableProj (C := X.complexData)
    ((Np.familyRanges Y.xfer Y.roots C Y.conj Y.keep).rangeFrameAct Cd R') w) hv).mpr h2

end RNatCell

end HostData

end SymPlGH.Evaluation.Odd.Record
