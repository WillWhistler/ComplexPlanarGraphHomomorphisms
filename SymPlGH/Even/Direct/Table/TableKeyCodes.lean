module

public import SymPlGH.Even.Direct.EntranceTableCodes
public import SymPlGH.Even.Direct.EntrancePadCodes

/-!
# The letters and codes of the replay table, the pads included

Lemmas 14.21 and 14.24.
The letters of the replay table are the carries, the bank currents and the pads `N_t[a → b]` of the encoding
(`EntranceTableKey`). Over an exact field `F₀` containing the field of the datum, the coordinates of the
three codes are adjoined first, then the letter coordinates of every key (`exists_entranceTableLetters`).
The result is one exact conjugation-closed field, an entrance letter for every key, the letter side and
the code side of the table (`KeyLetters`, `TableCodes`) and the passage of every code through every
letter (`exists_entranceTableCodeReads`), so that `magic_codeBlockOf` and `crossing_codeBlockOf` give the
code blocks of every letter of the table.

* `tableKeyLetters`, `tableKeyCodesSide`: the letter side and the code side built from the coordinates.
* `exists_tableKeyCodes`: the field, the letters with their coordinates, the code coordinates and the code
  reads.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Record.Direct

open SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
  FieldReaderCycle SymPlGH.Envelope
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Matrix

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  (D : FramedProductData P₀ R₀)
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData T)
  (C : D.RightEntranceCarriers DR.control period phasePeriod)

/-- The letter side of the table on the keys with the pads, from letters with coordinates. -/
def tableKeyLetters {K : ExactFieldPresentation} [StarRing K.K] {ι : D.presentation.field.K →+* K.K}
    (letter : EntranceTableKey D period phasePeriod DL DR → EntranceLetter D.residuePalette ι)
    (S : EntranceTableKey D period phasePeriod DL DR → Type) (fS : ∀ k, Fintype (S k)) (dS : ∀ k, DecidableEq (S k))
    (eX : ∀ k, S k ≃ Fin (letter k).dim)
    (J : ∀ k, Matrix (Fin (entranceTableSegment D DL DR C k).arity → Fin q ⊕ Fin q) (S k) ℂ)
    (iso : ∀ k, (J k)ᴴ * J k = 1)
    (range : ∀ k, J k * (J k)ᴴ = (entranceTableSegment D DL DR C k).packet.cut.chart *
      (entranceTableSegment D DL DR C k).packet.cut.chartᴴ)
    (read : ∀ k (a : Fin (letter k).dim) y, K.complexEmbedding ((letter k).embed a (List.ofFn y)) = J k y ((eX k).symm a)) :
    KeyLetters D.residuePalette K.K K.complexEmbedding (EntranceTableKey D period phasePeriod DL DR) where
  n k := (entranceTableSegment D DL DR C k).arity
  word k := (entranceTableSegment D DL DR C k).word
  currents k := (entranceTableSegment D DL DR C k).currents
  X k := (entranceTableSegment D DL DR C k).Index
  chart k := (entranceTableSegment D DL DR C k).packet.cut.chart
  chartIso k := (entranceTableSegment D DL DR C k).packet.cut.isometry
  dim k := (letter k).dim
  Y := S
  fintypeY := fS
  decY := dS
  eY := eX
  coordinates := J
  coordinatesIso := iso
  range := range
  E k a y := (letter k).embed (eX k a) (List.ofFn y)
  read k a y := by simpa using read k (eX k a) y

/-- The code side of the table: the three codes `Q_R`, `Q_L`, `D_R` on their charts, with coordinates `E`. -/
def tableKeyCodesSide {K : ExactFieldPresentation} [StarRing K.K]
    (E : ∀ c : EntranceCode, EntranceCodeType D (L := L) (T := T) DR c → (Fin (entranceCodeLength c) → Fin q ⊕ Fin q) → K.K)
    (read : ∀ c z y, K.complexEmbedding (E c z y) = entranceCodeChart D DL DR C c y z) :
    TableCodes D.residuePalette K.K K.complexEmbedding EntranceCode where
  b := entranceCodeLength
  word := entranceCodeWord
  currents := fun _ => 0
  Z := EntranceCodeType D (L := L) (T := T) DR
  size := fun c => Fintype.card (EntranceCodeType D (L := L) (T := T) DR c)
  eZ := fun _ => Fintype.equivFin _
  chart := entranceCodeChart D DL DR C
  chartIso := entranceCodeChart_isometry D DL DR C
  wordRev := entranceCodeWord_rev
  currentRev := fun _ => by funext i; simp
  selfDual := entranceCodeChart_selfDual D DL DR C
  E := E
  read := read

/-- **The letters and codes of the replay table over one exact overfield** (Lemmas 14.21 and 14.24): over `F₀`, an
exact conjugation-closed field `K`, an entrance letter over `K` for every
key (carries, bank currents, pads), the letter side and the code side of the table, and the passage of
every code through every letter, with the entrance letters read on the letter side and the blocks of
the strand passages read from the packets. -/
theorem exists_tableKeyCodes (F₀ : ExactFieldPresentation) (lift : D.presentation.field.K →ₐ[ℚ] F₀.K)
    (keep : ∀ z, F₀.complexEmbedding (lift z) = D.presentation.field.complexEmbedding z)
    (fixed : ∀ n ≤ q, ∃ root : D.presentation.field.K, D.presentation.field.complexEmbedding root = balancedCopyScale n)
    (carriers : CarrierMaximalCodeReads D DL DR C) :
    ∃ (K : ExactFieldPresentation) (old : F₀.K →ₐ[ℚ] K.K) (_ : StarRing K.K),
      (∀ z, K.complexEmbedding (old z) = F₀.complexEmbedding z) ∧
      (∀ z, K.complexEmbedding (star z) = star (K.complexEmbedding z)) ∧
      ∃ (letter : EntranceTableKey D period phasePeriod DL DR →
          EntranceLetter D.residuePalette (old.toRingHom.comp lift.toRingHom))
        (S : EntranceTableKey D period phasePeriod DL DR → Type) (_ : ∀ k, Fintype (S k))
        (_ : ∀ k, DecidableEq (S k)) (eX : ∀ k, S k ≃ Fin (letter k).dim)
        (J : ∀ k, Matrix (Fin (entranceTableSegment D DL DR C k).arity → Fin q ⊕ Fin q) (S k) ℂ)
        (_ : ∀ k, (J k)ᴴ * J k = 1)
        (_ : ∀ k, J k * (J k)ᴴ = (entranceTableSegment D DL DR C k).packet.cut.chart *
          (entranceTableSegment D DL DR C k).packet.cut.chartᴴ)
        (_ : ∀ k (a : Fin (letter k).dim) y,
          K.complexEmbedding ((letter k).embed a (List.ofFn y)) = J k y ((eX k).symm a))
        (E : ∀ c : EntranceCode, EntranceCodeType D (L := L) (T := T) DR c →
          (Fin (entranceCodeLength c) → Fin q ⊕ Fin q) → K.K)
        (_ : ∀ c z y, K.complexEmbedding (E c z y) = entranceCodeChart D DL DR C c y z),
        (∀ k c, Nonempty (CodeLetterRead D.residuePalette D.presentation.field.complexEmbedding
          (entranceTableSegment D DL DR C k).word (entranceTableSegment D DL DR C k).currents
          (entranceTableSegment D DL DR C k).packet.cut.chart (entranceCodeWord c) 0 (entranceCodeChart D DL DR C c))) ∧
        (∀ k, (letter k).fine = List.ofFn (entranceTableSegment D DL DR C k).word ∧
          (letter k).current = List.ofFn (entranceTableSegment D DL DR C k).currents) ∧
        ∀ k s j i a b, K.complexEmbedding ((letter k).pass s j i a b) =
          natBlock (reindexPassage (eX k) (Equiv.refl (Fin q))
            (transportCodePassage ((J k)ᴴ * (entranceTableSegment D DL DR C k).packet.cut.chart)
              (packetPassage (entranceTableSegment D DL DR C k).packet s).operator)) j i a b := by
  let values : (Σ c : EntranceCode, (Fin (entranceCodeLength c) → Fin q ⊕ Fin q) ×
      EntranceCodeType D (L := L) (T := T) DR c) → ℂ := fun e => entranceCodeChart D DL DR C e.1 e.2.1 e.2.2
  obtain ⟨F₁, old₁, w, old_read, wRead⟩ := exists_overfieldValues F₀ values
    (fun e => entranceCodeChart_algebraic D DL DR C e.1 e.2.1 e.2.2)
  have keep₁ : ∀ z, F₁.complexEmbedding ((old₁.comp lift) z) = D.presentation.field.complexEmbedding z := by
    intro z
    change F₁.complexEmbedding (old₁ (lift z)) = _
    rw [old_read, keep]
  obtain ⟨K, old₂, st, keepK, starK, letter, props⟩ :=
    exists_entranceTableLetters D DL DR C (period := period) (phasePeriod := phasePeriod) F₁ (old₁.comp lift) keep₁
  have ex := fun k => (props k).2.2
  choose S fS dS eX J iso range read passRead using ex
  refine ⟨K, old₂.comp old₁, st, fun z => ?_, starK, letter, S, fS, dS, eX, J, iso, range, read,
    fun c z y => old₂ (w ⟨c, (y, z)⟩), fun c z y => by rw [keepK, wRead],
    fun k c => exists_entranceTableCodeReads D DL DR C fixed carriers k c,
    fun k => ⟨(props k).1, (props k).2.1⟩, passRead⟩
  change K.complexEmbedding (old₂ (old₁ z)) = _
  rw [keepK, old_read]

end SymPlGH.Record.Direct
