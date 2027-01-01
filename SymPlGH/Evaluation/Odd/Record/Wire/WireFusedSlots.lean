module

public import SymPlGH.Evaluation.Odd.Record.Wire.WireFusedLetters
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotTwistCorners

/-!
# The readings of the letters of the wire datum are fixed by the slot twists (Lemmas 13.27 and 15.17)

Lemma 13.27 (the slot arrows `α_g` move the reader slots), Lemmas 13.27 and 15.17 (`α_g` is an algebra automorphism of
`R` passing the letters), Lemma 15.17 (the fused letters are identified with the wire words by matchings of
coordinates and by the source).

* `RecordVacua.FusedLetters.SlotFixed`: the readings of the letters on their words are fixed by every slot twist.
* `ResolvedChargedData.otwist_wireφ`: at the wire datum every reading is the identity of a wire letter or the
  completion of a plain matrix (the matching of coordinates, the source identification), so every slot twist fixes it;
  the letters of the wire datum read on words of wire letters are slot fixed (`wireFusedLetters_slotFixed`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
open SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {X : RecordVacua laws}

end RecordDatum

namespace ResolvedChargedData

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {Cd : F.Coords} {k : ℕ}
  (R : Cd.FrameResolution k) {V W : ℕ → F.Carrier (Fin qP)} {letterSort : Fin (2 * period) → σ}
  {pts : ∀ c, SortPoints R.toSlotFrame (letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin qP)}
  (X : ResolvedChargedData D period R.toSlotFrame (R.carrierLetters (frobChargedCarrier period V W)) letterSort
    (pointReaders R.toSlotFrame pts rdr))
  (E : X.ExtendedReaders) (laws : (X.adjoinWireDatum E false).Laws)

/-- **The slot twists fix the readings of the letters of the wire datum** (Lemma 13.27): the identities of
the wire letters, and the completions of the matching of coordinates and of the source identification, since `α_g`
passes every letter. -/
theorem otwist_wireφ (UL : Matrix (Fin qP) (Fin qP) X.L.K) (g : (X.adjoinWireDatum E false).Perms)
    (c : Fin (X.adjoinWireDatum E false).letters) :
    RecordDatum.otwist laws g (X.wireφ R E laws UL c) = X.wireφ R E laws UL c := by
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun b => Fin.cases ?_ (fun j => Fin.cases ?_ (fun l => l.elim0) j) b)
    i) c
  · exact RecordDatum.otwist_oid laws g _
  · exact RecordDatum.otwist_oid laws g _
  · exact RecordDatum.otwist_ocomplete laws g _
  · exact RecordDatum.otwist_ocomplete laws g _

end ResolvedChargedData

end SymPlGH.Evaluation.Odd.Record
