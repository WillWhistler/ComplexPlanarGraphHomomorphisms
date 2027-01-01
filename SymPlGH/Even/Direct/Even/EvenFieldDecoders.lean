module

public import SymPlGH.Even.Direct.FieldDecoderRange
public import SymPlGH.Even.Direct.Even.EvenIslandInputs
public import SymPlGH.Even.Direct.FieldDecoderTable

/-!
# The field decoders of the replay table are actual

See Section 14. A field decoder
`k' : Z_in → A_s` placed on the ranges of its input word, with the coordinate matrix of its table entry, bends to the
state of the table type `Z_in^v [A_s]`, which is actual (`fieldDecodersActual_of_data`): the even assembly supplies
the decoder data of the field decoders, the equations of `fieldWord` and `fieldEntry`, and the placed decoders.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
  FieldReaderCycle
open scoped BigOperators

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}

namespace EvenTableInputs

variable {E : EvenTableLetters D DL DR C} {St : Bool → Type} {Cat : Type} [∀ s, Fintype (St s)] [Fintype Cat]
  (I : EvenTableInputs E St Cat)

/-- **The field decoders of the replay table are actual** (for Lemma 14.13): when the field words
are the dual input words of decoder data, the field entries their entries, and each decoder is placed on the ranges of
its input word with the coordinate matrix `([x], z) ↦ entry (z^rev ++ [x])`. -/
theorem fieldDecodersActual_of_data (FD : I.FieldDecoderSquares) (typing : RouteTyping)
    (dd : ∀ s, St s → E.FieldDecoderDatum)
    (hword : ∀ s m, I.fieldWord s m = WordNode.dualWord (dd s m).word)
    (hentry : ∀ s m, I.fieldEntry s m = (dd s m).entry)
    (placed : ∀ s m, RangeMap D.residuePalette E.ι (tableRailFine (I.replayTable FD typing).L E.fine)
      (tableRailEmbed (I.replayTable FD typing).L E.embed)
      (tableRailCurrent D.residuePalette (I.replayTable FD typing).L E.current) (I.replayTable FD typing).alphabet.dim
      (dd s m).word [((I.replayTable FD typing).L.strand s, false)]
      (fun o i => (dd s m).entry (i.reverse ++ o))) :
    I.FieldDecodersActual FD typing := by
  intro s m
  have fit := I.replayTable_fit FD typing
  have hc := I.replayTable_railCoords FD typing
  have hst : (I.replayTable FD typing).L.strand s = E.strandLetter s := fit.strand s
  have hZ : ∀ a ∈ (dd s m).word, a.1 ∈ (I.replayTable FD typing).oldLetters ++
      [(I.replayTable FD typing).L.strandL, (I.replayTable FD typing).L.strandR] :=
    fun a ha => List.mem_append_left _ ((dd s m).old a ha)
  have hA : ∀ a ∈ [((I.replayTable FD typing).L.strand s, false)], a.1 ∈ (I.replayTable FD typing).oldLetters ++
      [(I.replayTable FD typing).L.strandL, (I.replayTable FD typing).L.strandR] := by
    simpa using hc.strand s
  have B := RangeMap.bendInputLeft hc.empty hc.currentLength hc.projection hc.iso hZ hA (placed s m)
  have hV : ∀ a ∈ WordNode.dualWord (dd s m).word ++ [((I.replayTable FD typing).L.strand s, false)],
      a.1 ∈ (I.replayTable FD typing).oldLetters ++
        [(I.replayTable FD typing).L.strandL, (I.replayTable FD typing).L.strandR] := by
    intro a ha
    rcases List.mem_append.mp ha with h | h
    · obtain ⟨b, hb, e⟩ := mem_dualWord_fst h
      exact e ▸ hZ b hb
    · exact hA a h
  have act := RangeMap.actualAt hc.iso (fun a ha => by simp at ha) hV B (l := labelNumber
    (.fieldDecoder s m : TableLabel (TableBank DL DR) St Cat)) (fun o i vo vi => by
      have hi : i = [] := by cases vi; rfl
      subst hi
      have hmem : labelNumber (.fieldDecoder s m : TableLabel (TableBank DL DR) St Cat) ∈
          (I.replayTable FD typing).decoders s :=
        (TableLabel.mem_numbersWhere _ _).mpr ⟨.fieldDecoder s m, by simp [TableLabel.IsDecoder], rfl⟩
      rw [I.alphabet_coupon_decoder _ fit s hmem]
      change I.tableCoupon _ [] _ o [] = _
      rw [labelNumber, I.tableCoupon_number, I.tableEntry_fieldDecoder]
      split_ifs with hV'
      · rw [hentry]
        simp only [List.reverse_reverse, List.take_append_drop]
      · exact absurd (by rw [hword, hst]) hV')
  rw [hword, ← hst]
  exact act

end EvenTableInputs

end SymPlGH.Record.Direct
