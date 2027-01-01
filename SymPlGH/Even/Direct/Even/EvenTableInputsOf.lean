module

public import SymPlGH.Even.Direct.Even.EvenFieldDecoders

/-!
# The inputs of the replay table from the completed coupons, the decoder data and the transports

Theorem 14.1 (every coupon of the table fixed with the datum), Lemma 14.13
(Lemma 14.13: the field decoders of the vertex states), Section 14 (Section 14: the transports),
Lemma 14.20 (Section 14: the completed coupons and the decoders of the entrance).

The inputs of the coupon table of an even datum (`EvenTableInputs`) are the completed coupons of the catalogue, the
field word and field entry of every vertex state and the transport entry. When every vertex state carries the data of
a field decoder on the packet of its input word (`EvenTableLetters.FieldDecoderDatum`), its field word is the dual of
that input word and its field entry the entry of the decoder (`EvenTableInputs.ofData`). Then the three packet
identities of the decoders give the squares of the table, and the decoders placed on the ranges of their input words
are actual (`EvenTableInputs.ofData_decoders`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
  FieldReaderCycle
open scoped BigOperators
open Matrix

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}

namespace EvenTableInputs

variable (E : EvenTableLetters D DL DR C) {St : Bool → Type} {Cat : Type}

/-- **The inputs of the coupon table from the decoder data** (for Lemma 14.13): the completed
coupons, the field word of a vertex state the dual of the input word of its decoder and the field entry the entry of
the decoder, and the transport entry. -/
def ofData (Cpl : E.CompletedCoupons Cat) (dd : ∀ s, St s → E.FieldDecoderDatum)
    (trE : Word → Word → List ℕ → List ℕ → E.K.K) : EvenTableInputs E St Cat where
  Cpl := Cpl
  fieldWord s m := WordNode.dualWord (dd s m).word
  fieldEntry s m := (dd s m).entry
  transportEntry := trE

variable {E} (Cpl : E.CompletedCoupons Cat) (dd : ∀ s, St s → E.FieldDecoderDatum)
  (trE : Word → Word → List ℕ → List ℕ → E.K.K)

/-- The field word of the inputs from data is the dual of the decoder word. -/
theorem ofData_fieldWord (s : Bool) (m : St s) :
    (ofData E Cpl dd trE).fieldWord s m = WordNode.dualWord (dd s m).word := rfl

/-- The completed coupons of the inputs from data are the given ones. -/
theorem ofData_Cpl : (ofData E Cpl dd trE).Cpl = Cpl := rfl

variable [∀ s, Fintype (St s)] [Fintype Cat]

/-- **The field decoders of the table from their packet identities and their placements**
(Lemmas 14.7, 14.13 and 14.21): the own root square and the two opposite squares of every decoder on
the packet of its input word give the
squares of the table, and the decoders placed on the ranges of their input words are actual. -/
theorem ofData_decoders (typing : RouteTyping)
    (own : ∀ s m, ∀ j i : Fin q, (dd s m).decoder j ᵥ* passageBlock (packetPassage (dd s m).packet.packet s).operator j i =
      if i = j then (dd s m).decoder i else 0)
    (oppR : ∀ m : St true, ∀ x f c : Fin q, ∑ y : Fin q,
      E.K.complexEmbedding (star (crossingEntry E.H x.val y.val c.val f.val)) • (dd true m).decoder y =
      (dd true m).decoder c ᵥ* passageBlock (packetPassage (dd true m).packet.packet false).operator f x)
    (oppL : ∀ m : St false, ∀ y f c : Fin q, ∑ x : Fin q,
      E.K.complexEmbedding (crossingEntry E.H f.val c.val y.val x.val) • (dd false m).decoder x =
      (dd false m).decoder f ᵥ* passageBlock (packetPassage (dd false m).packet.packet true).operator c y)
    (placed : ∀ (FD : (ofData E Cpl dd trE).FieldDecoderSquares) s m,
      RangeMap D.residuePalette E.ι (tableRailFine ((ofData E Cpl dd trE).replayTable FD typing).L E.fine)
        (tableRailEmbed ((ofData E Cpl dd trE).replayTable FD typing).L E.embed)
        (tableRailCurrent D.residuePalette ((ofData E Cpl dd trE).replayTable FD typing).L E.current)
        ((ofData E Cpl dd trE).replayTable FD typing).alphabet.dim
        (dd s m).word [(((ofData E Cpl dd trE).replayTable FD typing).L.strand s, false)]
        (fun o i => (dd s m).entry (i.reverse ++ o))) :
    ∃ FD : (ofData E Cpl dd trE).FieldDecoderSquares, (ofData E Cpl dd trE).FieldDecodersActual FD typing := by
  have FD := (ofData E Cpl dd trE).fieldDecoderSquares_of_data dd (fun _ _ => rfl) (fun _ _ => rfl) own oppR oppL
  exact ⟨FD, (ofData E Cpl dd trE).fieldDecodersActual_of_data FD typing dd (fun _ _ => rfl) (fun _ _ => rfl)
    (placed FD)⟩

end EvenTableInputs

end SymPlGH.Record.Direct
