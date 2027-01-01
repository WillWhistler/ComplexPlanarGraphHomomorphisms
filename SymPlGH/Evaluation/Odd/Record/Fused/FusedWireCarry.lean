module

public import SymPlGH.Evaluation.Odd.Record.Fused.FusedLetterPass
public import SymPlGH.Evaluation.Odd.Record.LegsX.FusedWireCoords
public import SymPlGH.Evaluation.Odd.Record.LegsX.FusedCoordsSys

/-!
# The fused letter of the left shore carries its cup to the nested cup of its wire word

Lemmas 13.25 and 15.17.

The nested cup of a two-letter word is the outer cup with the inner cup beside it (`RecordDatum.cupWord_pair_eq`).
At the datum with the wire, the identification of the fused letter of the left shore with `[V^v, V]` carries the cup
of the letter to the nested cup of the word (`ResolvedChargedData.fusedWireIso_carry`, from the fused coordinates at
the pair of the shore, `fusedCoordsAt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **The nested cup of a two-letter word**: the outer cup, the inner cup beside it. -/
theorem cupWord_pair_eq (x y : Fin R.letters) :
    cupWord laws [x, y] =
      ocomp laws (otensor laws (oid laws [x]) (otensor laws (ocup laws y) (oid laws [R.dual x]))) (ocup laws x) := by
  have h1 : cupWord laws [y] =
      ocomp laws (otensor laws (oid laws [y]) (otensor laws (oid laws []) (oid laws [R.dual y]))) (ocup laws y) := rfl
  have h2 : cupWord laws [x, y] =
      ocomp laws (otensor laws (oid laws [x]) (otensor laws (cupWord laws [y]) (oid laws [R.dual x]))) (ocup laws x) :=
    rfl
  have h3 : cupWord laws [y] = ocup laws y := by
    rw [h1, otensor_oid_oid, otensor_oid_oid]
    exact ocomp_oid_left laws _ (obimod_ocup laws y).1
  rw [h2]
  congr 3

end RecordDatum

namespace ResolvedChargedData

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {slots : σ → ℕ} {k : ℕ}
  {Fr : ResolvedFrame (SlotPerm slots) k} {Lt : ResolvedLetters Fr (2 * period) (fun _ => qP)}
  {letterSort : Fin (2 * period) → σ}
  {lrd : (a : Fin (2 * period)) → Fin (slots (letterSort a)) → Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  (X : ResolvedChargedData D period Fr Lt letterSort lrd) (E : X.ExtendedReaders)

open RecordDatum (ocomp otensor oid ocup oadj wire wireDual wemb)

/-- **The identification of the fused letter of the left shore carries its cup to the nested cup of its wire word**
(Lemmas 13.25 and 15.17): `(φ ⊗ φ) cup = cup_{V^v} ≫ V^v ◁ (cup_V ▷ V)`. -/
theorem fusedWireIso_carry :
    ocomp (X.adjoinWireDatum_laws E false) (otensor (X.adjoinWireDatum_laws E false)
        (X.fusedWireIso E (X.adjoinWireDatum_laws E false)) (X.fusedWireIso E (X.adjoinWireDatum_laws E false)))
      (ocup (X.adjoinWireDatum_laws E false) (wemb (R := X.fusedSys E.srt E.rs E.readerL) (0 : Fin 2))) =
    ocomp (X.adjoinWireDatum_laws E false)
      (otensor (X.adjoinWireDatum_laws E false) (oid (X.adjoinWireDatum_laws E false) [wireDual])
        (otensor (X.adjoinWireDatum_laws E false) (ocup (X.adjoinWireDatum_laws E false) wire)
          (oid (X.adjoinWireDatum_laws E false) [(X.adjoinWireDatum E false).dual wireDual])))
      (ocup (X.adjoinWireDatum_laws E false) wireDual) := by
  have h := (X.fusedCoordsAtSys E.srt E.rs E.readerL E.readerLaws false).cup_law
  rw [(X.fusedCoordsAtSys E.srt E.rs E.readerL E.readerLaws false).isoW_coisom, RecordDatum.otensor_oid_oid,
    RecordDatum.ocomp_oid_left _ _ (RecordDatum.obimod_cupWord _ _).1] at h
  exact h.trans (RecordDatum.cupWord_pair_eq (X.adjoinWireDatum_laws E false) wireDual wire)

end ResolvedChargedData

end SymPlGH.Evaluation.Odd.Record
