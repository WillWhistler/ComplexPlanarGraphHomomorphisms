module

public import SymPlGH.Evaluation.Odd.Record.BendWireFusedPairings
public import SymPlGH.Evaluation.Odd.Record.Cap.CapPrefixRecord
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The letter pairings of `W` and `Wᵛ` at the bent datum with the wire and their adjoints (Lemmas 15.16 and 15.23)

Lemma 15.16 (`cap_(b^v) = cup_b^*`), Lemma 15.23.

At the bent datum with the wire the cup and the cap of the wire letter `W` are an exact pairing of `[W]` with
`[Wᵛ]`, read as a pairing of `[(Wᵛ)ᵛ]` with `[Wᵛ]` (`bendWirePairW`), and those of `Wᵛ` a pairing of `[Wᵛ]` with
`[W]` (`bendWirePairD`). The evaluation of the first is the cap `capDual Wᵛ`, its coevaluation the cup of `W`, and by
the pivotal relation of the bends the cup and the cap of the second are the adjoints of the cap and of the cup of the
first (`bendWirePair_laws`). Their tensor product is the nested pairing of `[Wᵛ, W]`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
open SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record
open PlanarCounting.Statement (ExactFieldPresentation)

namespace ResolvedChargedData

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {Cd : F.Coords} {k : ℕ}
  (R : Cd.FrameResolution k) {V W : ℕ → F.Carrier (Fin qP)} {letterSort : Fin (2 * period) → σ}
  {pts : ∀ c, SortPoints R.toSlotFrame (letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin qP)}
  (X : ResolvedChargedData D period R.toSlotFrame (R.carrierLetters (frobChargedCarrier period V W)) letterSort
    (pointReaders R.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)

open scoped RNatCell.Notation.Rb_3 RNatCell.Notation.lawsb_3

set_option hygiene false in
local notation "wD" => (RecordDatum.wireDual : Fin (Rb).letters)

set_option hygiene false in
local notation "wW" => (RecordDatum.wire : Fin (Rb).letters)

/-- **The pairing of the wire letter at the bent datum**, read on `[(Wᵛ)ᵛ]` and `[Wᵛ]`. -/
abbrev bendWirePairW (snake : (Rb).Snake) :
    ExactPairing (⟨[(Rb).dual wD]⟩ : RecordDatum.WordCat (lawsb)) ⟨[wD]⟩ :=
  RecordDatum.letterSnakePairing (lawsb) snake wW

/-- **The pairing of the dual wire letter at the bent datum**, read on `[Wᵛ]` and `[(Wᵛ)ᵛ]`. -/
abbrev bendWirePairD (snake : (Rb).Snake) :
    ExactPairing (⟨[wD]⟩ : RecordDatum.WordCat (lawsb)) ⟨[(Rb).dual wD]⟩ :=
  RecordDatum.letterSnakePairing (lawsb) snake wD

/-- **The cups and caps of the two letter pairings of the wire** (Lemma 15.16): the evaluation of the pairing of `W` is
`capDual Wᵛ`, its coevaluation the cup of `W`; the coevaluation and the evaluation of the pairing of `Wᵛ` are the
adjoints of the evaluation and of the coevaluation of the pairing of `W`. -/
theorem bendWirePair_laws (snake : (Rb).Snake) (hp : (Rb).PivotalBends')
    (hdd : (Rb).dual ((Rb).dual wD) = wD) :
    (X.bendWirePairW R E snake).evaluation' = RecordDatum.wordRd (lawsb) (RecordDatum.capDual (lawsb) wD hdd) ∧
      (X.bendWirePairD R E snake).coevaluation' =
        (RecordDatum.wordDagger (lawsb)).adjoint (X.bendWirePairW R E snake).evaluation' ∧
      (X.bendWirePairD R E snake).evaluation' =
        (RecordDatum.wordDagger (lawsb)).adjoint (X.bendWirePairW R E snake).coevaluation' ∧
      (X.bendWirePairW R E snake).coevaluation' = RecordDatum.wordRd (lawsb) (RecordDatum.ocup (lawsb) wW) := by
  have hD : RecordDatum.oadj (lawsb) (RecordDatum.ocup (lawsb) wD) = RecordDatum.ocap (lawsb) wW :=
    eq_of_heq (RecordDatum.oadj_ocup_heq_ocap hp wD wW rfl)
  have hW : RecordDatum.oadj (lawsb) (RecordDatum.ocup (lawsb) wW) = RecordDatum.ocap (lawsb) wD :=
    eq_of_heq (RecordDatum.oadj_ocup_heq_ocap hp wW wD rfl)
  have aD := RecordDatum.wordRd_oadj (lawsb) (RecordDatum.obimod_ocup (lawsb) wD)
  have aW := RecordDatum.wordRd_oadj (lawsb) (RecordDatum.obimod_ocup (lawsb) wW)
  rw [hD] at aD
  rw [hW] at aW
  refine ⟨rfl, ?_, aW, rfl⟩
  exact ((congrArg (RecordDatum.wordDagger (lawsb)).adjoint aD).trans
    ((RecordDatum.wordDagger (lawsb)).adjoint_adjoint _)).symm

end ResolvedChargedData

end SymPlGH.Evaluation.Odd.Record
