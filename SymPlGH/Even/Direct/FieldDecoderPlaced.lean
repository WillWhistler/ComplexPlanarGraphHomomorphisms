module

public import SymPlGH.Even.Direct.FieldDecoderTable

/-!
# A field decoder read from its placed matrix

Lemma 14.13 (Lemma 14.13), Lemma 14.21
(Section 14). A decoder `k' : Z_in → A_s` on the packet of its input word is read in the coordinates of the
table through its placed matrix `k' A^*` on the physical colourings of the word (`A` the chart of the packet): when
the placed matrix has its entries in the field of the datum, the table entry is the placed matrix contracted with the
coordinates of the word, an element of the field of the table.

* `EvenTableLetters.placedDecoderEntry`: the table entry of a placed decoder.
* `EvenTableLetters.FieldDecoderDatum.ofPlaced`: the decoder datum of a decoder with a placed matrix over the field of
  the datum.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.NativeOwner SymPlGH.TwoSorted SymPlGH.TwoSorted.FieldReaderCycle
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

/-- The placed matrix read at a colour given by its number (zero beyond the colours). -/
def placedAt {n : ℕ} (placed : Fin q → (Fin n → Fin q ⊕ Fin q) → D.presentation.field.K) (m : ℕ)
    (y : Fin n → Fin q ⊕ Fin q) : D.presentation.field.K :=
  if h : m < q then placed ⟨m, h⟩ y else 0

/-- **The table entry of a placed decoder** (Theorem 14.1): at `z ++ [x]`, the placed matrix at the colour `x`
contracted with the coordinates of the word at the reversed index list `z`. -/
def placedDecoderEntry (word : Word) (n : ℕ)
    (placed : Fin q → (Fin n → Fin q ⊕ Fin q) → D.presentation.field.K) (l : List ℕ) : E.K.K :=
  ∑ y : Fin n → Fin q ⊕ Fin q, E.ι (placedAt (D := D) placed (l.getLastD 0) y) *
    wordEmbed E.fine E.embed word l.dropLast.reverse (List.ofFn y)

/-- The placed decoder entry is the sum over the placed matrix of the word embedding. -/
theorem placedDecoderEntry_read (word : Word) (n : ℕ)
    (placed : Fin q → (Fin n → Fin q ⊕ Fin q) → D.presentation.field.K) (z : List ℕ) (x : Fin q) :
    E.placedDecoderEntry word n placed (z ++ [x.val]) =
      ∑ y : Fin n → Fin q ⊕ Fin q, E.ι (placed x y) * wordEmbed E.fine E.embed word z.reverse (List.ofFn y) := by
  have last : (z ++ [x.val]).getLastD 0 = x.val := by simp
  have drop : (z ++ [x.val]).dropLast = z := List.dropLast_concat
  have at_x : ∀ y, placedAt (D := D) placed x.val y = placed x y := by
    intro y
    simp [placedAt, x.isLt]
  unfold placedDecoderEntry
  simp only [last, drop, at_x]

/-- **A decoder with a placed matrix over the field of the datum** (Lemmas 14.13 and 14.21): if the placed matrix
`k' A^*` of a decoder on the packet of its input word has its entries in the field of the datum, the decoder is a
decoder datum of the table, with the table entry `placedDecoderEntry`. -/
def FieldDecoderDatum.ofPlaced (word : Word) (old : ∀ a ∈ word, a.1 ∈ E.oldLetters) (packet : E.WordPacket word)
    (decoder : Matrix (Fin q) packet.Index ℂ)
    (placed : Fin q → (Fin packet.arity → Fin q ⊕ Fin q) → D.presentation.field.K)
    (hplaced : ∀ x y, D.presentation.field.complexEmbedding (placed x y) =
      (decoder * packet.packet.cut.chartᴴ) x y) :
    E.FieldDecoderDatum where
  word := word
  old := old
  packet := packet
  decoder := decoder
  entry := E.placedDecoderEntry word packet.arity placed
  read t x := by
    rw [E.placedDecoderEntry_read, List.reverse_reverse, map_sum]
    have term : ∀ y : Fin packet.arity → Fin q ⊕ Fin q,
        E.K.complexEmbedding (E.ι (placed x y) * wordEmbed E.fine E.embed word (WordAssign.toList word t) (List.ofFn y)) =
          (decoder * packet.packet.cut.chartᴴ) x y * (packet.packet.cut.chart * packet.coordᴴ) y t := by
      intro y
      rw [map_mul, E.ι_emb, hplaced, packet.embedRead t y]
    rw [Finset.sum_congr rfl fun y _ => term y]
    have iso := packet.packet.cut.isometry
    change ∑ y, (decoder * packet.packet.cut.chartᴴ) x y * (packet.packet.cut.chart * packet.coordᴴ) y t =
      (decoder * packet.coordᴴ) x t
    rw [← Matrix.mul_apply, Matrix.mul_assoc, ← Matrix.mul_assoc packet.packet.cut.chartᴴ, iso, Matrix.one_mul]

end EvenTableLetters

end SymPlGH.Record.Direct
