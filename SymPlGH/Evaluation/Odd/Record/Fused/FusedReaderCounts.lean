module

public import SymPlGH.Evaluation.Odd.Record.Fused.FusedReaderGrams
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotMateGrams

/-!
# The bent Grams of the readers of the fused letters from the dimension counts of the readers of the slots

See Section 15.

`FusedSlotCountsAt dB X E`: the reader of every slot of the fused datum of the readers `E` has left cut traces
`d_B tr (L_P L_z)` and right cut traces `d_B tr (L_Q L_z)` for central idempotents `P`, `Q` and every central `z` (the
dimension counts `N_Y d = d_B p d`, `N_Yᵗ d = d_B q d` read through the traces of the cuts). With the snake identities,
standard and pivotal bends and readers on every letter at the fused datum, they give `FusedReaderGramsAt dB X E`
(`fusedReaderGramsAt_of_counts`): the genuine dual pieces have the Grams of their slots interchanged. `FusedSlotCounts
dB J` and `fusedReaderGrams_of_counts` are the same at every fused datum of the action `J` of the comparison codes.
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
  {S : ChargedSupportInputs D period pair}

/-- **The dimension counts of the readers of the slots of the fused letters at a datum** (Lemma 15.17):
the reader of every slot of the fused datum of the readers `E` has left cut traces `d_B tr (L_P L_z)` and right cut
traces `d_B tr (L_Q L_z)`, for central idempotents `P`, `Q` and every central `z`. -/
def FusedSlotCountsAt (dB : ℕ) {σ : Type} [Fintype σ] [DecidableEq σ] {slots : σ → ℕ} {k : ℕ}
    {Fr : ResolvedFrame (SlotPerm slots) k} {Lt : ResolvedLetters Fr (2 * period) (fun _ => q)}
    {letterSort : Fin (2 * period) → σ}
    {lrd : (a : Fin (2 * period)) → Fin (slots (letterSort a)) → Matrix (Fin k × Fin q) (Fin k × Fin q) ℂ}
    (X : ResolvedChargedData D period Fr Lt letterSort lrd) (E : X.ExtendedReaders) : Prop :=
  ∀ (a : Fin (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum.letters)
    (i : Fin ((X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum.readerCount a)),
    let I := X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws
    (∃ Pa : I.datum.Reg → I.L.K, I.datum.IsCentralIdem Pa ∧ ∀ z, I.datum.IsCentral z →
      Matrix.trace (atUnit (I.datum.regAlgebra I.laws) (ocut I.datum z (oreader I.laws a i))) =
        (dB : I.L.K) * Matrix.trace (I.datum.leftMul Pa * I.datum.leftMul z)) ∧
    (∃ Qa : I.datum.Reg → I.L.K, I.datum.IsCentralIdem Qa ∧ ∀ z, I.datum.IsCentral z →
      Matrix.trace (atUnit (I.datum.regAlgebra I.laws) (rcut I.laws z (oreader I.laws a i))) =
        (dB : I.L.K) * Matrix.trace (I.datum.leftMul Qa * I.datum.leftMul z))

/-- **The dimension counts of the readers of the slots of the fused letters** (Lemma 15.17): at every
frame resolution and resolved charged datum whose field holds the opened readers of the action `J` of the comparison
codes at the places of the frame, with their right linearity, the readers of `J` have the dimension counts
(`FusedSlotCountsAt`). -/
def FusedSlotCounts (dB : ℕ) {Dt : RNatSort → OpenedCode S} {L : CrossLaws Dt}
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
    FusedSlotCountsAt dB X (X.extendedReadersOfOpened (J.atFrame R') hmem hright)

/-- **The bent Grams of the readers of the fused letters at a datum from the dimension counts**
(Section 15): with the snake identities, standard and pivotal bends and readers on every letter
at the fused datum, `FusedSlotCountsAt dB X E` gives `FusedReaderGramsAt dB X E`. -/
theorem fusedReaderGramsAt_of_counts {dB : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {slots : σ → ℕ} {k : ℕ}
    {Fr : ResolvedFrame (SlotPerm slots) k} {Lt : ResolvedLetters Fr (2 * period) (fun _ => q)}
    {letterSort : Fin (2 * period) → σ}
    {lrd : (a : Fin (2 * period)) → Fin (slots (letterSort a)) → Matrix (Fin k × Fin q) (Fin k × Fin q) ℂ}
    {X : ResolvedChargedData D period Fr Lt letterSort lrd} {E : X.ExtendedReaders}
    (hs : (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum.Snake)
    (hsb : (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum.StandardBends)
    (hp : (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum.PivotalBends')
    (hpos : ∀ a, 0 < (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum.readerCount a)
    (hc : FusedSlotCountsAt dB X E) : FusedReaderGramsAt dB X E := fun p =>
  smReaderGrams_of_counts _ hs hsb hp hpos (dB : X.L.K) (fun a i => (hc a i).1) (fun a i => (hc a i).2) p

end SymPlGH.Evaluation.Odd.Record
