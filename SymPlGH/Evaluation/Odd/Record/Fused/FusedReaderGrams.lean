module

public import SymPlGH.Evaluation.Odd.Record.FrobFusedRoot
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotMatePieces
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeLifts

/-!
# The bent Grams of the readers of the fused letters

Lemma 15.17 (the reader of a place of `J` is the projection of `Y_(ij)` onto
`S_i^v ⊗_(L_i) φ S_j`), Lemma 15.17 (the multiplicities of the selected pieces), Lemma 15.16 (the
left and right dimensions of a selected piece are `d_B`), Section 15 (the genuine dual pieces).

`FusedReaderGramsAt dB X E`: every slot piece and every genuine dual piece of the fused datum of the readers `E` has
bent Grams `d_B P`, `d_B Q` of its reader, with `P`, `Q` central idempotents: `N_Y d = d_B p d` and `N_Yᵗ d = d_B q d`.
`FusedReaderGrams dB J`: this holds at every frame resolution and resolved charged datum whose field holds the opened
readers of the action `J` of the comparison codes at the places of the frame, for the readers of `J`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
open SymPlGH.Even.Record (pointReaders)
open RecordDatum

variable {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

/-- **The bent Grams of the readers of the fused letters at a datum** (Section 15): each slot
piece and each genuine dual piece of the fused datum of the readers `E` has the bent Grams of its reader `d_B P` and
`d_B Q`, for central idempotents `P`, `Q`, with `d_B` the block dimension of the cell. -/
def FusedReaderGramsAt (dB : ℕ) {σ : Type} [Fintype σ] [DecidableEq σ] {slots : σ → ℕ} {k : ℕ}
    {Fr : ResolvedFrame (SlotPerm slots) k} {Lt : ResolvedLetters Fr (2 * period) (fun _ => q)}
    {letterSort : Fin (2 * period) → σ}
    {lrd : (a : Fin (2 * period)) → Fin (slots (letterSort a)) → Matrix (Fin k × Fin q) (Fin k × Fin q) ℂ}
    (X : ResolvedChargedData D period Fr Lt letterSort lrd) (E : X.ExtendedReaders) : Prop :=
  ∀ a : Fin (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum.slotMatePieces,
    let I := X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws
    ∃ Pa Qa : I.datum.Reg → X.L.K, I.datum.IsCentralIdem Pa ∧ I.datum.IsCentralIdem Qa ∧
      I.datum.gramValue (atUnit (I.datum.regAlgebra I.laws) (pieceCup I.laws (I.datum.smReader I.laws) a)) =
        (dB : X.L.K) • Pa ∧
      I.datum.gramValue (atUnit (I.datum.regAlgebra I.laws)
        (oadj I.laws (pieceCap I.laws (I.datum.smReader I.laws) a))) = (dB : X.L.K) • Qa

/-- **The bent Grams of the readers of the fused letters** (Section 15): at every frame
resolution and every resolved charged datum whose field holds the opened readers of the action `J` of the comparison
codes at the places of the frame, with their right linearity, the readers of the fused letters by `J` have the bent
Grams `d_B P`, `d_B Q` (`FusedReaderGramsAt`). -/
def FusedReaderGrams (dB : ℕ) {Dt : RNatSort → OpenedCode S} {L : CrossLaws Dt}
    {Cd₀ : (openedNewCodes Dt L).family.Coords} {k₀ : ℕ} {R₀ : Cd₀.FrameResolution k₀}
    (J : OpenedCompReaders Dt L R₀) : Prop :=
  ∀ (Cd : (openedNewCodes Dt L).family.Coords) {k' : ℕ} (R' : Cd.FrameResolution k')
    (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (openedNewCodes Dt L).charged)
      (openedNewCodes Dt L).letterSort
      (pointReaders R'.toSlotFrame ((openedNewCodes Dt L).points R') ((openedNewCodes Dt L).readers R')))
    (hmem : ∀ j (i : Fin (X.base.slots ((ResolvedChargedData.srtJ (L := L)) j))) p q,
      X.openedReaderJ (J.atFrame R') j i p q ∈ X.L.complexEmbedding.range)
    (hright : X.ActionReadersRight (ResolvedChargedData.srtJ (L := L)) (Λ := ResolvedChargedData.ΛJ (L := L)) X.imgJ
        (X.actJ (J.atFrame R'))),
    FusedReaderGramsAt dB X (X.extendedReadersOfOpened (J.atFrame R') hmem hright)

end SymPlGH.Evaluation.Odd.Record
