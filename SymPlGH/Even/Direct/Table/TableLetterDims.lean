module

public import SymPlGH.Even.Direct.RowDatum
public import SymPlGH.Even.Direct.FieldDecoderColumn
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The dimensions of the letters of the replay table and of the entrance words

Section 42 (the finite algorithm and its cost), Section 14 and Lemma 14.21. Every key
of the replay table of an even datum reads one or two physical ports (a carry one, a pad, a bank current or a field current
two: `arity_le_two`), and the coordinates of its letter are an isometry into the colourings of its ports. So every letter
has dimension at most `(2q)^2` (`EvenTableLetters.dim_le`), and a word of `n` letters at most `((2q)^2)^n`
(`EvenTableLetters.prod_dim_le`). The words of the entrance at the period have bounded lengths: a padded carry three
letters, the row string of degree `j` has `2j + 1`, the input word of a column decoder two and that of a row decoder of
grade `g` has `g + 1` (`length_paddedWord`, `length_rowStringWord`, `length_columnDatum_word`, `length_rowDatum_word`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.NativeOwner SymPlGH.TwoSorted SymPlGH.TwoSorted.FieldReaderCycle
  SymPlGH.Envelope
open scoped BigOperators Matrix

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}

variable (D DL DR C) in
/-- **Every key of the replay table reads at most two ports**: a carry one, a pad, a bank current and a field current
two. -/
theorem arity_le_two : ∀ k : EntranceTableKey D period phasePeriod DL DR,
    (entranceTableSegment D DL DR C k).arity ≤ 2
  | .inl (.inl _) => by
      simp [entranceTableSegment, entranceSegment, FramedProductData.RightEntranceCarriers.original]
  | .inl (.inr (.inl _)) => le_rfl
  | .inl (.inr (.inr _)) => le_rfl
  | .inr (.inl (false, _, _)) => le_rfl
  | .inr (.inl (true, _, _)) => le_rfl
  | .inr (.inr (.inl _)) => le_rfl
  | .inr (.inr (.inr _)) => le_rfl

namespace EvenTableLetters

variable (E : EvenTableLetters D DL DR C)

/-- **The coordinates of a key are at most the colourings of its ports**: they are an isometry into them. -/
theorem card_S_le (k : EntranceTableKey D period phasePeriod DL DR) :
    Fintype.card (E.S k) ≤ (2 * q) ^ (entranceTableSegment D DL DR C k).arity := by
  classical
  have h1 : ((E.J k)ᴴ * E.J k).rank = Fintype.card (E.S k) := by rw [E.iso k, Matrix.rank_one]
  have h2 : ((E.J k)ᴴ * E.J k).rank ≤ (E.J k).rank := Matrix.rank_mul_le_right _ _
  have h3 : (E.J k).rank ≤ Fintype.card (Fin (entranceTableSegment D DL DR C k).arity → Fin q ⊕ Fin q) :=
    Matrix.rank_le_card_height _
  rw [Fintype.card_fun, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at h3
  rw [two_mul]
  omega

/-- **Every letter of the replay table has dimension at most `(2q)^2`** (Section 42). -/
theorem dim_le (x : ℕ) : E.dim x ≤ (2 * q) ^ 2 := by
  have hq : 0 < q := Fin.pos_iff_nonempty.mpr inferInstance
  set k := keyAt (tableLetterIndex D DL DR) (defaultKey D DL DR C) x
  have hdim : E.dim x = Fintype.card (E.S k) := by
    rw [Fintype.card_congr (E.eX k), Fintype.card_fin]
    rfl
  rw [hdim]
  exact (E.card_S_le k).trans (Nat.pow_le_pow_right (by omega) (arity_le_two D DL DR C k))

/-- **A word of `n` letters has dimension at most `((2q)^2)^n`.** -/
theorem prod_dim_le : ∀ W : Word, (W.map fun a => E.dim a.1).prod ≤ ((2 * q) ^ 2) ^ W.length
  | [] => le_rfl
  | a :: W => by
      rw [List.map_cons, List.prod_cons, List.length_cons, pow_succ, Nat.mul_comm (((2 * q) ^ 2) ^ W.length)]
      exact Nat.mul_le_mul (E.dim_le a.1) (prod_dim_le W)

end EvenTableLetters

variable (D DL DR C) (divides : phasePeriod ∣ period) (twoPower : ∃ a : ℕ, phasePeriod = 2 ^ a)

omit [Nonempty (Fin q)] in
/-- A padded carry has three letters. -/
theorem length_paddedWord (tag : RightCarryLabel period phasePeriod) : (paddedWord D DL DR C tag).length = 3 := rfl

omit [Nonempty (Fin q)] in
/-- **The row string of degree `j` has `2j + 1` letters.** -/
theorem length_rowStringWord : ∀ j : ℕ, (rowStringWord D DL DR C divides twoPower j).length = 2 * j + 1
  | 0 => rfl
  | j + 1 => by
      simp only [rowStringWord, List.length_cons, length_rowStringWord j]
      ring

omit [Nonempty (Fin q)] in
/-- **The input word of a row decoder of grade `g` has `g + 1` letters.** -/
theorem length_rowDecoderWord (x : NativeSourceUnit period phasePeriod → Letter) :
    ∀ (g : ℕ) (s : NativeSourceUnit period phasePeriod),
      (EvenTableLetters.rowDecoderWord D DL DR divides twoPower x g s).length = g + 1
  | 0, _ => rfl
  | g + 1, s => by
      simp only [EvenTableLetters.rowDecoderWord, List.length_cons, length_rowDecoderWord x g]

namespace EvenTableLetters

variable {D DL DR C} (E : EvenTableLetters D DL DR C)

/-- **The input word of the decoder datum of a row vertex of grade `g` has `g + 1` letters.** -/
theorem length_rowDatum_word (y : DR.Label) (g : ℕ) (κ : Matrix (Fin q) (Fin T.split.blockCount) ℂ)
    (ρ : Fin q → (Fin 2 → Fin q ⊕ Fin q) → D.presentation.field.K)
    (hρ : ∀ u x z, D.presentation.field.complexEmbedding (ρ x z) =
      (κ * (E.rowFieldLetter y u).packet.cut.chartᴴ) x z) :
    (E.rowDatum divides twoPower y g κ ρ hρ).word.length = g + 1 :=
  length_rowDecoderWord D DL DR divides twoPower _ g _

end EvenTableLetters

end SymPlGH.Record.Direct
