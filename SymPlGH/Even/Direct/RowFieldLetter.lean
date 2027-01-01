module

public import SymPlGH.Even.Direct.Table.TableSingleChain
public import SymPlGH.Even.Direct.FieldCurrentKeys

/-!
# The field current of a row vertex as a letter

See Lemmas 14.13 and 14.20.
At a row vertex the field carrier is replaced by its current, a current `y` of `Bank_R` on the path `u → 1`
(Lemma 14.13). Its letter carries, for the strand `A_L`, the restriction of the mixed cable of the
mirror crossings at `u`
and `1`, and for the strand `A_R` its own passage.

* `EvenTableLetters.RowFieldLetter`, `rowFieldLetter`, `rowFieldLetter_key`: the field current as the letter of its key.
* `EvenTableLetters.rowFieldChain`: its one-letter word packet.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.NativeOwner SymPlGH.TwoSorted SymPlGH.TwoSorted.FieldReaderCycle
  SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Envelope
open scoped BigOperators Matrix Kronecker

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}

namespace EvenTableLetters

variable (E : EvenTableLetters D DL DR C)

/-- **The field current of a row vertex as a letter** (Lemmas 14.13 and 14.20): a key whose packet is the current `y` of
`Bank_R` on the path `u → 1`, read as a one-letter word: the carried atom chart, the passage of `A_L` the restriction
of the mixed cable of the mirror crossings at `u` and at `1`, and for `A_R` the own passage of the current. -/
structure RowFieldLetter (y : DR.Label) (u : NativeSourceUnit period phasePeriod) where
  key : EntranceTableKey D period phasePeriod DL DR
  packet : NativeMarkedSourcePacket (C.source DL.control) u (nativeSourceOne C.large)
    (MarkedRectangularOperator.neutralChannelWord true) 0 (Fin T.split.blockCount)
  coord : Matrix (Fin (E.dim (tableLetterIndex D DL DR key))) (Fin T.split.blockCount) ℂ
  transport : ∀ s, IsBlockTransport (E.passMatrix s (tableLetterIndex D DL DR key, false))
    (packetPassage packet s).operator coord
  embedRead : ∀ (b : Fin (E.dim (tableLetterIndex D DL DR key))) (z : Fin 2 → Fin q ⊕ Fin q),
    E.K.complexEmbedding (orEmbed E.embed (tableLetterIndex D DL DR key, false) b.val (List.ofFn z)) =
      (packet.cut.chart * coordᴴ) z b
  fine : List.ofFn (MarkedRectangularOperator.neutralChannelWord true) =
    orFine E.fine (tableLetterIndex D DL DR key, false)
  current : List.ofFn (0 : Fin 2 → D.residuePalette.PortCurrent) =
    orCurrent D.residuePalette E.current (tableLetterIndex D DL DR key, false)
  chart : packet.cut.chart = T.physicalCarriedAtomChart y.selected.representative DR.root
  own : packet.right.operator = checkerboardCurrentOppositePassage (Real.sqrt (Fintype.card (Fin q) : ℝ) : ℂ)
    (T.carriedAtomProbeChart y.selected.representative DR.root)
  opposite : packet.left.operator = restrictProbePassage (T.carriedAtomProbeChart y.selected.representative DR.root)
    (mixedProbePassage (checkerboardSourceCrossing ((C.source DL.control u).mirrorSource DL.control).matrix)
      (checkerboardSourceCrossing ((C.source DL.control (nativeSourceOne C.large)).mirrorSource DL.control).matrix))

/-- The field current on a path `u → 1` with `u ≠ 1`: the field-current key of `Bank_R`. -/
def pathRowFieldLetter (y : DR.Label) (u : {u : NativeSourceUnit period phasePeriod // u.val.val ≠ 1}) :
    E.RowFieldLetter y u.val where
  key := .inr (.inr (.inr (y, u)))
  packet := (DR.selectedBankPathPacket DL.control y ((C.source DL.control u.val).mirrorSource DL.control)
    ((C.source DL.control (nativeSourceOne C.large)).mirrorSource DL.control)).onRight
  coord := E.orientedCoord (.inr (.inr (.inr (y, u)))) false
  transport := (E.orientedSegment_spec (.inr (.inr (.inr (y, u)))) false).1
  embedRead := (E.orientedSegment_spec (.inr (.inr (.inr (y, u)))) false).2.1
  fine := (E.orientedSegment_spec (.inr (.inr (.inr (y, u)))) false).2.2.1
  current := (E.orientedSegment_spec (.inr (.inr (.inr (y, u)))) false).2.2.2
  chart := (segment_fieldCurrentKey_right D DL DR C y u).1
  own := (DR.selectedBankPathPacket DL.control y ((C.source DL.control u.val).mirrorSource DL.control)
    ((C.source DL.control (nativeSourceOne C.large)).mirrorSource DL.control)).ownRead
  opposite := (segment_fieldCurrentKey_right D DL DR C y u).2

/-- The field current on the path `1 → 1`: the bank key of `Bank_R`. -/
def bankRowFieldLetter (y : DR.Label) : E.RowFieldLetter y (nativeSourceOne C.large) where
  key := .inl (.inr (.inr y))
  packet := (DR.selectedBankPacket DL.control y
    ((C.source DL.control (nativeSourceOne C.large)).mirrorSource DL.control)).onRight
  coord := E.orientedCoord (.inl (.inr (.inr y))) false
  transport := (E.orientedSegment_spec (.inl (.inr (.inr y))) false).1
  embedRead := (E.orientedSegment_spec (.inl (.inr (.inr y))) false).2.1
  fine := (E.orientedSegment_spec (.inl (.inr (.inr y))) false).2.2.1
  current := (E.orientedSegment_spec (.inl (.inr (.inr y))) false).2.2.2
  chart := (segment_bankKey_right D DL DR C y).1
  own := (DR.selectedBankPacket DL.control y
    ((C.source DL.control (nativeSourceOne C.large)).mirrorSource DL.control)).ownRead
  opposite := (segment_bankKey_right D DL DR C y).2

/-- **The field current of a row vertex** (Lemmas 14.13 and 14.20): the letter of `fieldCurrentKey true y u`. -/
def rowFieldLetter (y : DR.Label) (u : NativeSourceUnit period phasePeriod) : E.RowFieldLetter y u :=
  if hu : u.val.val = 1 then by
    have h := eq_nativeSourceOne_of_val D DR C u hu
    subst h
    exact E.bankRowFieldLetter y
  else E.pathRowFieldLetter y ⟨u, hu⟩

/-- The key of a row field letter is its field current key. -/
theorem rowFieldLetter_key (y : DR.Label) (u : NativeSourceUnit period phasePeriod) :
    (E.rowFieldLetter y u).key = fieldCurrentKey D DL DR true y u := by
  unfold rowFieldLetter
  split
  · rename_i hu
    have h := eq_nativeSourceOne_of_val D DR C u hu
    subst h
    simp [fieldCurrentKey, bankRowFieldLetter, hu]
  · rename_i hu
    simp [fieldCurrentKey, hu, pathRowFieldLetter]

/-- The letter of the field current of a row vertex at the source `u`. -/
abbrev rowFieldIndex (y : DR.Label) (u : NativeSourceUnit period phasePeriod) : Letter :=
  (tableLetterIndex D DL DR (E.rowFieldLetter y u).key, false)

/-- **The field current of a row vertex as one word packet** (Section 14). -/
def rowFieldChain (y : DR.Label) (u : NativeSourceUnit period phasePeriod) :
    E.WordChain [E.rowFieldIndex y u] u :=
  E.singleChain (E.rowFieldIndex y u) (E.rowFieldLetter y u).packet (E.rowFieldLetter y u).coord
    (E.rowFieldLetter y u).transport (E.rowFieldLetter y u).embedRead (E.rowFieldLetter y u).fine
    (E.rowFieldLetter y u).current

end EvenTableLetters

end SymPlGH.Record.Direct
