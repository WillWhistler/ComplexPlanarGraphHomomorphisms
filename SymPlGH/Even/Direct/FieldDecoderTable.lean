module

public import SymPlGH.Even.Direct.CompletedCoupons
public import SymPlGH.Even.Direct.Even.EvenReplayDecoders
public import SymPlGH.Even.Direct.StringVectors
public import SymPlGH.Even.Direct.BentMaps

/-!
# The field decoders read from the packet of their input word

Lemmas 14.13 and 14.21 (Section 14), Lemma 14.7
(Section 14). The decoder `k' : Z_in → A_s` of a vertex state is a matrix on the occupied chart of the
packet of its input word `Z_in`. Its coupon in the table lives on `dualWord Z_in ++ [A_s]`, the decoder read at
the reversed index of the dual word. The three squares of the coupon in the state form are the packet identities
read through the change of coordinates of the word: the own root square `k' p^Z_(j i) = [i = j] k'` row by row
(`μ (k' ⊗ I) p_Z = μ (I ⊗ k')`), and the opposite squares `s_1 (I ⊗ k') = (k' ⊗ I) q_Z` and its mirror
(Lemma 14.13, transported by `S = I ⊗ J`, Lemma 14.21).

* `EvenTableLetters.FieldDecoderDatum`: the input word, its packet, the decoder matrix and its table entry.
* `FieldDecoderDatum.blockRead`: a block of the dual word contracted with the decoder entry, in coordinates.
* `FieldDecoderDatum.ownSquare`, `oppositeSquareL`, `oppositeSquareR`: the squares in the table.
* `EvenTableInputs.fieldDecoderSquares_of_data`: `FieldDecoderSquares` from the packet identities.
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

/-- The list form of a word assignment is a valid assignment. -/
theorem WordAssign.valid_toList {dim : ℕ → ℕ} : ∀ (W : Word) (t : WordAssign dim W),
    Valid dim W (WordAssign.toList W t)
  | [], _ => List.Forall₂.nil
  | _ :: W, t => List.Forall₂.cons t.1.isLt (WordAssign.valid_toList W t.2)

namespace EvenTableLetters

variable (E : EvenTableLetters D DL DR C)

/-- **A decoder on the packet of its input word** (Lemmas 14.13 and 14.21): the input word `Z_in` of old letters,
its packet read in the table, the decoder `k': Z_in → A_s` as a matrix on the occupied chart of the packet, and
the coupon entry on `dualWord Z_in ++ [A_s]`, whose value at the reversed index of an assignment `t` and the
colour `x` is the decoder read in the coordinates of the table. -/
structure FieldDecoderDatum where
  word : Word
  old : ∀ a ∈ word, a.1 ∈ E.oldLetters
  packet : E.WordPacket word
  decoder : Fin q → packet.Index → ℂ
  entry : List ℕ → E.K.K
  read : ∀ (t : WordAssign E.dim word) (x : Fin q),
    E.K.complexEmbedding (entry ((WordAssign.toList word t).reverse ++ [x.val])) =
      (decoder x ᵥ* packet.coordᴴ) t

variable {E}

/-- The blocks of an old word read in `ℂ` are the transported blocks of its packet. -/
theorem FieldDecoderDatum.wordBlock_read (dd : E.FieldDecoderDatum) (s : Bool) (j i : Fin q)
    (t' t : WordAssign E.dim dd.word) :
    E.K.complexEmbedding (wordBlock q (E.pass s) dd.word j.val i.val (WordAssign.toList dd.word t')
      (WordAssign.toList dd.word t)) =
      (dd.packet.coord * passageBlock (packetPassage dd.packet.packet s).operator j i * dd.packet.coordᴴ) t' t := by
  rw [← (dd.packet.transport s).block j i, passageBlock_letterWordPassage, map_wordBlock E.K.complexEmbedding]
  refine wordBlock_congr_blocks dd.word (fun x _ j' i' hj' hi' a b ha hb => ?_) j.val i.val i.isLt _ _
    (WordAssign.valid_toList dd.word t') (WordAssign.valid_toList dd.word t)
  exact (natBlock_passMatrix E s x j' i' a b hj' hi' ha hb).symm

/-- **A block of the dual word contracted with the decoder** (Section 14): through the mates of the
dual letters and the change of coordinates of the word, the row `row` of the decoder times the block of the packet
passage at the exchanged colours. -/
theorem FieldDecoderDatum.blockRead (dd : E.FieldDecoderDatum) (s : Bool) (row j i : Fin q) (t : WordAssign E.dim dd.word) :
    E.K.complexEmbedding (sumOver E.dim (WordNode.dualWord dd.word) (fun z' =>
        wordBlock q (E.pass s) (WordNode.dualWord dd.word) i.val j.val (WordAssign.toList dd.word t).reverse z' *
          dd.entry (z' ++ [row.val]))) =
      ((dd.decoder row ᵥ* passageBlock (packetPassage dd.packet.packet s).operator j i) ᵥ* dd.packet.coordᴴ) t := by
  rw [map_sumOver E.K.complexEmbedding, sumOver_dualWord, sumOver_eq_sum_wordAssign]
  have term : ∀ t' : WordAssign E.dim dd.word,
      E.K.complexEmbedding (wordBlock q (E.pass s) (WordNode.dualWord dd.word) i.val j.val
        (WordAssign.toList dd.word t).reverse (WordAssign.toList dd.word t').reverse *
          dd.entry ((WordAssign.toList dd.word t').reverse ++ [row.val])) =
        (dd.packet.coord * passageBlock (packetPassage dd.packet.packet s).operator j i * dd.packet.coordᴴ) t' t *
          (dd.decoder row ᵥ* dd.packet.coordᴴ) t' := by
    intro t'
    rw [map_mul, dd.read t' row, wordBlock_dualWord q (E.pass s) dd.word
      (fun x hx j' i' a b => E.mate s x (dd.old x hx) j' i' a b) i.val j.val _ _ i.isLt j.isLt
      (WordAssign.length_toList _ t) (WordAssign.length_toList _ t'), dd.wordBlock_read s j i t' t]
  rw [Finset.sum_congr rfl fun t' _ => term t']
  have iso := (dd.packet.transport s).iso
  set Cd := dd.packet.coord
  set B := passageBlock (packetPassage dd.packet.packet s).operator j i
  have : ∑ t', (Cd * B * Cdᴴ) t' t * (dd.decoder row ᵥ* Cdᴴ) t' = ((dd.decoder row ᵥ* Cdᴴ) ᵥ* (Cd * B * Cdᴴ)) t := by
    simp only [Matrix.vecMul, dotProduct]
    exact Finset.sum_congr rfl fun t' _ => mul_comm _ _
  rw [this, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc Cdᴴ,
    ← Matrix.mul_assoc Cdᴴ Cd, iso, Matrix.one_mul]

/-- Every index of a field decoder datum is a reversed list form of a word assignment. -/
theorem FieldDecoderDatum.toList_of_valid (dd : E.FieldDecoderDatum) {z : List ℕ}
    (vz : Valid E.dim (WordNode.dualWord dd.word) z) :
    ∃ t : WordAssign E.dim dd.word, z = (WordAssign.toList dd.word t).reverse := by
  obtain ⟨t, ht⟩ := exists_wordAssign_of_valid (valid_reverse_of_dualWord vz)
  exact ⟨t, by rw [ht, List.reverse_reverse]⟩

/-- **The own root square of the decoder in the table** (Section 14), in the state form on the dual of
the input word, from the packet identity `k' p^Z_(j i) = [i = j] k'` read row by row. -/
theorem FieldDecoderDatum.ownSquare (dd : E.FieldDecoderDatum) (s : Bool)
    (own : ∀ j i : Fin q, dd.decoder j ᵥ* passageBlock (packetPassage dd.packet.packet s).operator j i =
      if i = j then dd.decoder i else 0)
    (i j : ℕ) (hi : i < q) (hj : j < q) (z : List ℕ) (vz : Valid E.dim (WordNode.dualWord dd.word) z) :
    sumOver E.dim (WordNode.dualWord dd.word) (fun z' =>
        wordBlock q (E.pass s) (WordNode.dualWord dd.word) i j z z' * dd.entry (z' ++ [j])) =
      if i = j then dd.entry (z ++ [i]) else 0 := by
  obtain ⟨t, rfl⟩ := dd.toList_of_valid vz
  apply E.K.complexEmbedding_injective
  have e := dd.blockRead s ⟨j, hj⟩ ⟨j, hj⟩ ⟨i, hi⟩ t
  simp only at e
  rw [e, own ⟨j, hj⟩ ⟨i, hi⟩]
  by_cases h : i = j
  · subst h
    simp only [ite_true]
    exact (dd.read t ⟨i, hi⟩).symm
  · have h' : (⟨i, hi⟩ : Fin q) ≠ ⟨j, hj⟩ := fun e => h (congrArg Fin.val e)
    simp [h, h']

/-- **The opposite square of a decoder of `A_L` in the table** (Lemmas 14.7, 14.13 and 14.21), from the packet
identity `s_1 (I_R ⊗ k') = (k' ⊗ I_R) q_Z` read on the rows of the decoder. -/
theorem FieldDecoderDatum.oppositeSquareL (dd : E.FieldDecoderDatum)
    (opp : ∀ y f c : Fin q, ∑ x : Fin q, E.K.complexEmbedding (crossingEntry E.H f.val c.val y.val x.val) • dd.decoder x =
      dd.decoder f ᵥ* passageBlock (packetPassage dd.packet.packet true).operator c y)
    (y f c : ℕ) (hy : y < q) (hf : f < q) (hc : c < q) (z : List ℕ) (vz : Valid E.dim (WordNode.dualWord dd.word) z) :
    ∑ x : Fin q, crossingEntry E.H f c y x.val * dd.entry (z ++ [x.val]) =
      sumOver E.dim (WordNode.dualWord dd.word) (fun z' => dd.entry (z' ++ [f]) *
        wordBlock q (E.pass true) (WordNode.dualWord dd.word) y c z z') := by
  obtain ⟨t, rfl⟩ := dd.toList_of_valid vz
  apply E.K.complexEmbedding_injective
  rw [sumOver_congr E.dim _ fun z' _ => mul_comm _ _]
  have e := dd.blockRead true ⟨f, hf⟩ ⟨c, hc⟩ ⟨y, hy⟩ t
  simp only at e
  rw [e, ← opp ⟨y, hy⟩ ⟨f, hf⟩ ⟨c, hc⟩, map_sum, Matrix.sum_vecMul, Finset.sum_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_mul, dd.read t x, Matrix.smul_vecMul, Pi.smul_apply, smul_eq_mul]

/-- **The opposite square of a decoder of `A_R` in the table** (Lemmas 14.7, 14.13 and 14.21), from the packet
identity `s_1^* (I_L ⊗ k') = (k' ⊗ I_L) q_Z` read on the rows of the decoder. -/
theorem FieldDecoderDatum.oppositeSquareR (dd : E.FieldDecoderDatum)
    (opp : ∀ x f c : Fin q, ∑ y : Fin q,
      E.K.complexEmbedding (star (crossingEntry E.H x.val y.val c.val f.val)) • dd.decoder y =
      dd.decoder c ᵥ* passageBlock (packetPassage dd.packet.packet false).operator f x)
    (x f c : ℕ) (hx : x < q) (hf : f < q) (hc : c < q) (w : List ℕ) (vw : Valid E.dim (WordNode.dualWord dd.word) w) :
    ∑ y : Fin q, star (crossingEntry E.H x y.val c f) * dd.entry (w ++ [y.val]) =
      sumOver E.dim (WordNode.dualWord dd.word) (fun w' => dd.entry (w' ++ [c]) *
        wordBlock q (E.pass false) (WordNode.dualWord dd.word) x f w w') := by
  obtain ⟨t, rfl⟩ := dd.toList_of_valid vw
  apply E.K.complexEmbedding_injective
  rw [sumOver_congr E.dim _ fun z' _ => mul_comm _ _]
  have e := dd.blockRead false ⟨c, hc⟩ ⟨f, hf⟩ ⟨x, hx⟩ t
  simp only at e
  rw [e, ← opp ⟨x, hx⟩ ⟨f, hf⟩ ⟨c, hc⟩, map_sum, Matrix.sum_vecMul, Finset.sum_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [map_mul, dd.read t y, Matrix.smul_vecMul, Pi.smul_apply, smul_eq_mul]

end EvenTableLetters

namespace EvenTableInputs

variable {E : EvenTableLetters D DL DR C} {St : Bool → Type} {Cat : Type} (I : EvenTableInputs E St Cat)

/-- **The squares of the field decoders from the packets of their input words** (for Lemma 14.13):
if every field decoder is the coupon of a decoder on the packet of its input word, its word the dual
of that input word, the three packet identities give `FieldDecoderSquares`. -/
theorem fieldDecoderSquares_of_data (dd : ∀ s, St s → E.FieldDecoderDatum)
    (hword : ∀ s m, I.fieldWord s m = WordNode.dualWord (dd s m).word) (hentry : ∀ s m, I.fieldEntry s m = (dd s m).entry)
    (own : ∀ s m, ∀ j i : Fin q, (dd s m).decoder j ᵥ* passageBlock (packetPassage (dd s m).packet.packet s).operator j i =
      if i = j then (dd s m).decoder i else 0)
    (oppR : ∀ m : St true, ∀ x f c : Fin q, ∑ y : Fin q,
      E.K.complexEmbedding (star (crossingEntry E.H x.val y.val c.val f.val)) • (dd true m).decoder y =
      (dd true m).decoder c ᵥ* passageBlock (packetPassage (dd true m).packet.packet false).operator f x)
    (oppL : ∀ m : St false, ∀ y f c : Fin q, ∑ x : Fin q,
      E.K.complexEmbedding (crossingEntry E.H f.val c.val y.val x.val) • (dd false m).decoder x =
      (dd false m).decoder f ᵥ* passageBlock (packetPassage (dd false m).packet.packet true).operator c y) :
    I.FieldDecoderSquares where
  own s m i j hi hj z vz := by
    rw [hword, hentry] at *
    exact (dd s m).ownSquare s (own s m) i j hi hj z vz
  oppositeR m x f c hx hf hc w vw := by
    rw [hword, hentry] at *
    exact (dd true m).oppositeSquareR (oppR m) x f c hx hf hc w vw
  oppositeL m y f c hy hf hc z vz := by
    rw [hword, hentry] at *
    exact (dd false m).oppositeSquareL (oppL m) y f c hy hf hc z vz

end EvenTableInputs

end SymPlGH.Record.Direct
