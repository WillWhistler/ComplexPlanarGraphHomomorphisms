module

public import SymPlGH.Evaluation.Odd.Record.Wire.WireSlotShared
public import SymPlGH.Evaluation.Odd.Record.BlockIndexRecipe
public import SymPlGH.Evaluation.Odd.Record.Wire.WireLabelParts
public import SymPlGH.Evaluation.Odd.Record.Atom.AtomTraceSelect
public import SymPlGH.Evaluation.Odd.Record.Tree.TreeSelectionOn

/-!
# The table of the slot pieces at the wire datum

Lemmas 15.17 and 15.24.

On an embedded letter the table of the slot pieces at the wire datum selects the slot piece of the letter of the
datum at the reader slot (`RecordDatum.wirePieceAt`); on the two wire letters it selects a fixed piece. Its pieces at a
slot of a letter of a piece sit at that slot (`RecordDatum.slotOf_wirePieceAt`). The word of pieces of the image of a
shaped input of the datum lies over its word (`RecordDatum.pieceWordAt_wirePieceAt_base`), and the readers of the
pieces selected by a read tree state fix the tree state (`VerShared.readerWord_termOf_readAll_on`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum Bend

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (S : VerShared R laws)

/-- **The readers of the pieces selected by a read tree state fix it** on a domain over whose words the selected
words lie (Lemma 15.17 and Theorem 15.20): `Θ_U u = u` for the tree state `u` of a gated input read at every position. -/
theorem readerWord_termOf_readAll_on (pa : (a : Fin R.letters) → Option (Fin (R.readerCount a)) → Fin S.pieces)
    (hpa : ∀ a ∈ Set.range S.base, ∀ i, (S.slotOf (pa a (some i)) : ℕ) = i.val) {dom : ShapedInput R → Prop}
    (hbase : ∀ x, dom x → (S.pieceWordAt pa x).map S.base = x.word) :
    ∀ x (hd : dom x), x.gate → x.IsRead →
      ocomp laws (readerWord laws S.reader (S.pieceWordAt pa x))
          (ocast R rfl (hbase x hd).symm (termOf R laws x.tree x.treeLabels)) =
        ocast R rfl (hbase x hd).symm (termOf R laws x.tree x.treeLabels) := by
  intro x hd _ hx
  obtain ⟨t₀, ht₀, he⟩ := hx
  exact S.readerWord_termOf_readAll pa hpa _ (hbase x hd) ht₀ x.tree he x.treeLabels rfl

end VerShared

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (W : R.WireLetters)

/-- **The table of the slot pieces at the wire datum** (Lemma 15.17): on an embedded letter the slot piece of the letter
at the reader slot, on the wire letters the piece `p₀`. -/
def wirePieceAt (p₀ : Fin R.slotPieces) :
    (a : Fin (R.adjoinWire W).letters) → Option (Fin ((R.adjoinWire W).readerCount a)) → Fin R.slotPieces :=
  fun a => Fin.cases (motive := fun a => Option (Fin ((R.adjoinWire W).readerCount a)) → Fin R.slotPieces)
    (fun _ => p₀)
    (fun a' => Fin.cases
      (motive := fun a' : Fin (R.letters + 1) => Option (Fin ((R.adjoinWire W).readerCount a'.succ)) →
        Fin R.slotPieces)
      (fun _ => p₀) (fun b o => R.slotPieceAt b o) a') a

variable (laws' : (R.adjoinWire W).Laws) (spin : Fin R.slotPieces → ℕ) (spin_pos : ∀ a, 0 < spin a)
  (parity : Fin R.slotPieces → ℕ → ZMod 2) (blockCount : ℕ) (blockSites : Fin blockCount → List (Fin R.slotPieces))
  (blockCoeff : Fin blockCount → List ℕ → ℂ)

set_option hygiene false in
local notation "SW" => wireSlotShared W laws' spin spin_pos parity blockCount blockSites blockCoeff

/-- **The pieces of the table at a slot of a letter of a piece sit at that slot** (Lemma 15.17). -/
theorem slotOf_wirePieceAt (p₀ : Fin R.slotPieces) :
    ∀ a ∈ Set.range (SW).base, ∀ i, ((SW).slotOf (wirePieceAt W p₀ a (some i)) : ℕ) = i.val := by
  rintro _ ⟨p, rfl⟩ i
  show ((R.slotPieceEquiv.symm (R.slotPieceAt (R.slotPieceBase p) (some i))).2 : ℕ) = i.val
  rw [show R.slotPieceAt (R.slotPieceBase p) (some i) =
    R.slotPieceEquiv ⟨R.slotPieceBase p, R.slotOfOption (R.slotPieceBase p) (some i)⟩ from rfl,
    Equiv.symm_apply_apply]
  rfl

/-- **The pieces of the table at an embedded letter lie over it.** -/
theorem base_wirePieceAt_wemb (p₀ : Fin R.slotPieces) (b : Fin R.letters)
    (o : Option (Fin ((R.adjoinWire W).readerCount (wemb b)))) : (SW).base (wirePieceAt W p₀ (wemb b) o) = wemb b :=
  congrArg wemb (R.slotPieceBase_pieceAt b o)

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
