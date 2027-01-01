module

public import SymPlGH.Decision.Even.Exist.SeedRowData
public import SymPlGH.Decision.Even.Exist.RowReadingInputs
public import SymPlGH.Even.Direct.Seed.SeedNormalStates
public import SymPlGH.Even.Direct.Table.TableLetterDims

@[expose] public section

attribute [local simp] Function.swap

/-!
# The row vertices of the seed in the table field

Section 14 (`β_v = (I ⊗ k_f)(coev ⊗ f)`), mirrored, and Lemma 14.20. A normalized state of the left
shore (a live left field of
grade `2g`) is read as a right field of the transposed datum at the units of the row decoder of grade `g`
(`exists_rowFieldReading`, with the inputs of `RowReadingInputs`). Its field current, reading and field state give the
row
decoder datum, with the own square of `A_L` and the opposite square of `A_R` (`rowDatum_own`, `rowDatum_oppositeL`), and
the row vertex state, whose identity in the table field holds with the field and the vector of the row string
(`rowVertex_decoderSum`, `rowStringVec_read`). The row decoder datum is placed on the ranges of its word and of `A_L` by
the native left reader gadget (`EvenTableLetters.rowDatum_placed`), at the charge of the row vertex.

* `rowDecoderWord_based`: the input words of the row decoders are based at the source one.
* `rowVertex_fieldLaw`: the identity of a row vertex in the table field.
* `exists_rowVertexData`: the row vertex of a normalized state.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.NativeOwner SymPlGH.Envelope
  SymPlGH.TwoSorted.FieldReaderCycle MarkedRectangularOperator
open scoped BigOperators Matrix

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}

variable (E : EvenTableLetters D DL DR C) (divides : phasePeriod ∣ period) (twoPower : ∃ a : ℕ, phasePeriod = 2 ^ a)

local notation "embed" => D.presentation.field.complexEmbedding
local notation "PT" => D.transpose.presentation
local notation "pinsR" => physicalChannelNumbering (FieldReaderCycle.rightCarryColour q q)

/-- **The input word of a row decoder is based at its first source** (Section 14): the letters `W` from the
source `s`, then the field current back to the source one. -/
theorem rowDecoderWord_based (y : DR.Label) : ∀ (g : ℕ) (s : NativeSourceUnit period phasePeriod),
    PathChain E.letterPath s.val.val (EvenTableLetters.rowDecoderWord D DL DR divides twoPower (E.rowFieldIndex y) g s)
  | 0, s => by
      change PathChain E.letterPath s.val.val [(tableLetterIndex D DL DR (E.rowFieldLetter y s).key, false)]
      rw [E.rowFieldLetter_key]
      by_cases hu : s.val.val = 1
      · have hk : fieldCurrentKey D DL DR true y s = .inl (.inr (.inr y)) := by simp [fieldCurrentKey, hu]
        rw [hk]
        simp only [PathChain, E.letterPath_index]
        exact ⟨hu.symm, rfl⟩
      · have hk : fieldCurrentKey D DL DR true y s = .inr (.inr (.inr (y, ⟨s, hu⟩))) := by
          simp [fieldCurrentKey, hu]
        rw [hk]
        simp only [PathChain, E.letterPath_index]
        exact ⟨rfl, rfl⟩
  | g + 1, s => by
      change PathChain E.letterPath s.val.val
        ((tableLetterIndex D DL DR (carryKey D DL DR (carryFrom divides twoPower s 1)), false) ::
          EvenTableLetters.rowDecoderWord D DL DR divides twoPower (E.rowFieldIndex y) g
            (carryFrom divides twoPower s 1).finish)
      simp only [PathChain, E.letterPath_index]
      exact ⟨rfl, rowDecoderWord_based y g _⟩

/-- **The identity of a row vertex** (Lemma 14.13 mirrored, Section 14 and Lemma 14.20), in the
table field: the compressed
row vertex state, contracted with the entry of the row decoder over the dual of its input word, is a nonzero constant
times the field at the colour and the vector of the row string. -/
theorem rowVertex_fieldLaw (y : DR.Label) (g : ℕ) (κ : Matrix (Fin q) (Fin T.split.blockCount) ℂ)
    (ρ : Fin q → (Fin 2 → Fin q ⊕ Fin q) → D.presentation.field.K)
    (hρ : ∀ u x z, embed (ρ x z) = (κ * (E.rowFieldLetter y u).packet.cut.chartᴴ) x z)
    {fv : Fin T.split.blockCount → ℂ}
    (field : (NativePacketCut.empty D.residuePalette embed).PaidMap
      (E.rowFieldLetter y (EvenTableLetters.rowFinalUnit divides twoPower g (nativeSourceOne C.large))).packet.cut
      (Matrix.of fun z (_ : Unit) => fv z))
    (c : ℂ) (hc : c ≠ 0) (f : Fin q → D.presentation.field.K) (hread : ∀ x, κ x ⬝ᵥ fv = c * embed (f x))
    (F : ℕ → D.presentation.field.K) (hF : ∀ a (ha : a < q), F a = f ⟨a, ha⟩) :
    ∃ κ' : E.K.K, κ' ≠ 0 ∧ ∀ a, a < q → ∀ t, Valid E.dim (rowStringWord D DL DR C divides twoPower g) t →
      sumOver E.dim (WordNode.dualWord (E.rowDatum divides twoPower y g κ ρ hρ).word) (fun z =>
        (E.rowVertexPacket divides twoPower y g).stateEntry (E.rowVertexState divides twoPower y g field)
            (t.reverse ++ z.reverse) *
          (E.rowDatum divides twoPower y g κ ρ hρ).entry (z ++ [a])) =
        κ' * (E.ι (F a) * E.rowStringVec divides twoPower g a t) := by
  set dd := E.rowDatum divides twoPower y g κ ρ hρ with hdd
  set mult := (NativePacketCut.empty D.residuePalette D.presentation.field.complexEmbedding).multiplier
    (E.rowVertexPacket divides twoPower y g).packet.cut (E.rowVertexState divides twoPower y g field).scale
    with hmult_def
  have hmult : mult ≠ 0 := by
    rw [hmult_def]
    unfold NativePacketCut.multiplier
    exact mul_ne_zero ((map_ne_zero _).mpr (Units.ne_zero _)) (Units.ne_zero _)
  set G : ℂ := ((DR.labelGauge⁻¹ : ℂˣ) : ℂ) with hG
  have hG0 : G ^ (g + 1) ≠ 0 := pow_ne_zero _ (Units.ne_zero _)
  let X := {p : ℕ × List ℕ // p.1 < q ∧ Valid E.dim (rowStringWord D DL DR C divides twoPower g) p.2}
  let fl : X → E.K.K := fun p => sumOver E.dim (WordNode.dualWord dd.word) (fun z =>
    (E.rowVertexPacket divides twoPower y g).stateEntry (E.rowVertexState divides twoPower y g field)
      (p.1.2.reverse ++ z.reverse) * dd.entry (z ++ [p.1.1]))
  let k : X → E.K.K := fun p => E.ι (F p.1.1) * E.rowStringVec divides twoPower g p.1.1 p.1.2
  suffices key : ∀ p : X, E.K.complexEmbedding (fl p) = mult * c * (G ^ (g + 1))⁻¹ * E.K.complexEmbedding (k p) by
    obtain ⟨κ', hκ', hfk⟩ := exists_fieldConstant E.K.complexEmbedding fl k (mult * c * (G ^ (g + 1))⁻¹)
      (mul_ne_zero (mul_ne_zero hmult hc) (inv_ne_zero hG0)) key
    exact ⟨κ', hκ', fun a ha t vt => hfk ⟨(a, t), ha, vt⟩⟩
  rintro ⟨⟨a, t⟩, ha, vt⟩
  obtain ⟨tt, rfl⟩ := exists_wordAssign_of_valid vt
  simp only [fl, k]
  have hlist : ∀ tZ : WordAssign E.dim dd.word,
      (WordAssign.toList _ tt).reverse ++ WordAssign.toList _ tZ =
        WordAssign.toList _ ((assignAppend (WordNode.dualWord (rowStringWord D DL DR C divides twoPower g))
          dd.word).symm ((WordAssign.dualEquiv _).symm tt, tZ)) := by
    intro tZ
    rw [toList_assignAppend_symm, WordAssign.toList_dualEquiv_symm]
  have vd : ∑ tZ : WordAssign E.dim dd.word,
      E.K.complexEmbedding ((E.rowVertexPacket divides twoPower y g).stateEntry
          (E.rowVertexState divides twoPower y g field)
          (WordAssign.toList _ ((assignAppend (WordNode.dualWord (rowStringWord D DL DR C divides twoPower g))
            dd.word).symm ((WordAssign.dualEquiv _).symm tt, tZ)))) *
        E.K.complexEmbedding (dd.entry ((WordAssign.toList _ tZ).reverse ++ [a])) =
      mult * (κ ⟨a, ha⟩ ⬝ᵥ fv) * ∑ a', star ((E.rowStringChain divides twoPower g).coord
        (WordAssign.dualEquiv _ ((WordAssign.dualEquiv _).symm tt)) a') *
          E.rowStringRead divides twoPower ⟨a, ha⟩ g a' :=
    E.rowVertex_decoderSum divides twoPower y g κ ρ hρ field ((WordAssign.dualEquiv _).symm tt) ⟨a, ha⟩
  have rv := E.rowStringVec_read divides twoPower g ⟨a, ha⟩ tt
  simp only at rv
  rw [map_sumOver, sumOver_dualWord, sumOver_eq_sum_wordAssign]
  simp only [List.reverse_reverse, map_mul, hlist]
  rw [vd, Equiv.apply_symm_apply, hread, rv, ← hG, E.ι_emb, hF a ha]
  have hcost : ∑ a', star ((E.rowStringChain divides twoPower g).coord tt a') *
      E.rowStringRead divides twoPower ⟨a, ha⟩ g a' = E.rowStringCostate divides twoPower ⟨a, ha⟩ g tt := rfl
  rw [hcost]
  field_simp

/-- **The row vertex of a normalized state** (Section 14, mirrored, and Lemma 14.20): for a normalized state of the left
shore
(a live left field of grade `2g`), the row decoder datum of the field reading at the units of the row decoder of grade
`g`, based at the source one, with the own square of `A_L`, the opposite square of `A_R` and its placement, and the row
vertex state on the word of the dual row string followed by the decoder word, whose identity holds with the field and
the
vector of the row string. -/
theorem exists_rowVertexData (m : NormalState D period false) :
    ∃ (dd : E.FieldDecoderDatum)
      (pk : E.WordPacket (WordNode.dualWord (rowStringWord D DL DR C divides twoPower (m.1.2.val + 1)) ++ dd.word))
      (v : pk.Index → ℂ) (st : (NativePacketCut.empty D.residuePalette D.presentation.field.complexEmbedding).PaidMap
        pk.packet.cut (Matrix.of fun x (_ : Unit) => v x)),
      dd.word.length = m.1.2.val + 2 ∧ PathChain E.letterPath 1 (WordNode.dualWord dd.word) ∧
      (∀ j i : Fin q, dd.decoder j ᵥ* passageBlock (packetPassage dd.packet.packet false).operator j i =
        if i = j then dd.decoder i else 0) ∧
      (∀ y f c : Fin q, ∑ x : Fin q, E.K.complexEmbedding (crossingEntry E.H f.val c.val y.val x.val) • dd.decoder x =
        dd.decoder f ᵥ* passageBlock (packetPassage dd.packet.packet true).operator c y) ∧
      (∀ {St : Bool → Type} {Cat : Type} [∀ s, Fintype (St s)] [Fintype Cat] (I : EvenTableInputs E St Cat)
        (FD : I.FieldDecoderSquares) (typing : RouteTyping),
        RangeMap D.residuePalette E.ι (tableRailFine (I.replayTable FD typing).L E.fine)
          (tableRailEmbed (I.replayTable FD typing).L E.embed)
          (tableRailCurrent D.residuePalette (I.replayTable FD typing).L E.current)
              (I.replayTable FD typing).alphabet.dim
          dd.word [((I.replayTable FD typing).L.strand false, false)] (fun o i => dd.entry (i.reverse ++ o))) ∧
      ∃ κ : E.K.K, κ ≠ 0 ∧ ∀ a, a < q → ∀ t, Valid E.dim (rowStringWord D DL DR C divides twoPower (m.1.2.val + 1)) t →
        sumOver E.dim (WordNode.dualWord dd.word) (fun z => pk.stateEntry st (t.reverse ++ z.reverse) *
          dd.entry (z ++ [a])) =
          κ * (E.ι (((framedFieldsOf D false).getD m.1.1.val fun _ => 0) a) *
            E.rowStringVec divides twoPower (m.1.2.val + 1) a t) := by
  classical
  set g := m.1.2.val + 1 with hg_def
  have hg1 : 1 ≤ g := Nat.succ_pos _
  have hgN : g ≤ period := m.1.2.isLt
  have hk : m.1.1.val < D.presentation.leftFields.length :=
    lt_of_lt_of_eq m.1.1.isLt (colourFields_length _)
  set mark : Fin D.presentation.leftFields.length := ⟨m.1.1.val, hk⟩ with hmark
  have hgrade : D.residuePalette.left_grade mark ≡ 2 * g [MOD D.residuePalette.leftOrder] := by
    have h := m.2.1
    change (if h : m.1.1.val < D.presentation.leftFields.length then D.residuePalette.left_grade ⟨m.1.1.val, h⟩
      else 0) ≡ 2 * (m.1.2.val + 1) [MOD D.residuePalette.leftOrder] at h
    rwa [dite_eq_left hk] at h
  have hF : ∀ a (ha : a < q), ((framedFieldsOf D false).getD m.1.1.val fun _ => 0) a =
      D.presentation.leftFields.get mark ⟨a, ha⟩ := fun a ha => colourFields_getD _ mark a ha
  have live : ∃ a, D.presentation.leftFields.get mark a ≠ 0 := by
    obtain ⟨a, ha, h⟩ := m.2.2
    exact ⟨⟨a, ha⟩, by rw [← hF a ha]; exact h⟩
  obtain ⟨y, κ, ρ, hρr, hρ, κOwn, κSlide, fv, field, c, hc, hread⟩ :=
    E.exists_rowFieldReading (EvenTableLetters.rowFinalUnit divides twoPower g (nativeSourceOne C.large))
      (entry := phasePeriod) divides C.torsion C.hadamard (transposedLeftControl DR C.positive C.hadamard)
      (transposedRightControl DR C.positive C.hadamard) (transposedSources C)
      ((EvenTableLetters.rowFinalUnit divides twoPower g (nativeSourceOne C.large)).negate divides)
      ((nativeSourceOne (phasePeriod := phasePeriod) C.large).negate divides) rfl rfl DR.control.conjugate
      (transposedMirror DR) mark C.positive C.phasePositive (Nat.zero_lt_of_lt C.large) divides C.rightDivides
      C.leftDivides DR.control.compatible (transposed_edge_field DR)
      (fun j x => (D.presentation.field.complexEmbedding).injective
        ((transposed_left DR j x).trans (DR.control.compatible _).symm))
      (fun j x => (D.presentation.field.complexEmbedding).injective
        ((transposed_right DR j x).trans (DR.control.compatible _).symm))
      (transposed_hadamard C.hadamard) (fun x z => by rw [D.transpose_block]; exact C.phaseTorsion z x)
      ((EvenTableLetters.rowFinalUnit divides twoPower g (nativeSourceOne C.large)).negate divides).property
      ((nativeSourceOne (phasePeriod := phasePeriod) C.large).negate divides).property (rowVertexCharge period g)
      (rowVertexCharge_mark C.large C.leftDivides g mark hgrade)
          (rowVertexCharge_difference divides twoPower C.large g) live
      (fun z hz => leftField_unit mark z hz) (transposed_finiteR C.finiteL) (transposed_finiteL C.finiteR)
      (Or.inl (transposed_finiteHost DR.finiteHost))
  obtain ⟨κv, hκv, law⟩ := rowVertex_fieldLaw E divides twoPower y g κ ρ hρr field c hc
    (D.transpose.presentation.rightFields.get mark) hread _ hF
  refine ⟨E.rowDatum divides twoPower y g κ ρ hρr, E.rowVertexPacket divides twoPower y g, _,
    E.rowVertexState divides twoPower y g field,
    (E.length_rowDatum_word divides twoPower y g κ ρ hρr).trans (by omega), ?_,
    E.rowDatum_own divides twoPower y g κ ρ hρr κOwn,
    E.rowDatum_oppositeL divides twoPower y g κ ρ hρr κSlide, ?_, κv, hκv, law⟩
  · exact pathChain_dualWord E.letterPath _ (rowDecoderWord_based E divides twoPower y g (nativeSourceOne C.large))
  · intro St Cat _ _ I FD typing
    exact E.rowDatum_placed divides twoPower g hg1 hgN mark (rowVertexCharge period g)
      (rowVertexCharge_mark C.large C.leftDivides g mark hgrade) (rowVertexCharge_difference divides twoPower C.large g)
      live (fun z hz => leftField_unit mark z hz) y κ ρ hρr hρ I FD typing

end SymPlGH.Decision.Even.Exist
