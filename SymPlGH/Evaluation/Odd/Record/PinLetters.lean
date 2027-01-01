module

public import SymPlGH.Evaluation.Odd.Record.LegsX.PairWire
public import SymPlGH.Decision.Compile.Flat

/-!
# The typed letters placed on their pin charts

Theorem 15.22; Section 44 (the tested pair `V_{L,0} V_{L,0}`).

The typed alphabet of a palette is placed on the palette itself, each typed letter on its own pin chart
(`pinLetters`):

* `pinLetters_realize`, `pinLetters_tupleChart`: the realized word of a word of typed letters is the word, and its
  chart is the pin chart of the word;
* `pinLetters_chart_pair_mul`: the chart of the realization at a pair of letters is the identity;
* `pinLetters_mem`: every marked operator is a bank member at the charts of its two words.

A framed product datum on `q₁` colours is read on `q₂ = q₁` colours (`FramedAt.cast`), with the letters, theta data
and mirrors of a palette equal to the palette of the datum (`castLetter`, `castTheta`, `castMirror`). If every vector of
a family reads as a typed state on a pair of letters, it reads at the pin placement of the moved datum as the chart of
a generated state of the realized pair (`chart_cast`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Typed

open Matrix SymPlGH.TwoSorted SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Odd SymPlGH.Decision.Compile
open SymPlGH.TwoSorted.MarkedRectangularOperator (orderedProductChart)
open scoped Kronecker

section Pins

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}

/-- **The typed letters placed on their pin charts**: each letter of the typed alphabet on itself. -/
def pinLetters (T : ThetaData R P.field.complexEmbedding) :
    BankLetters (typedAlphabet R P.field.complexEmbedding) R where
  word a := .letter a
  chart a := wordPinChart (.letter a)
  typed a := wordPinChart_typed (.letter a)
  iso a := by
    have h := typedChart_gram (wordPinChart (.letter a)) (wordPinChart_typed (.letter a))
    rw [typedChart_wordPinChart, conjTranspose_one, Matrix.one_mul] at h
    exact h.symm
  wire a := one_mem_bank_pinChart T (.letter a) (Equiv.refl _)

variable (T : ThetaData R P.field.complexEmbedding)

/-- The realized word of a word of typed letters is the word. -/
theorem pinLetters_realize : ∀ W : Word (Letter R), (pinLetters T).realization.realize W = W
  | .empty => rfl
  | .letter _ => rfl
  | .tensor X Y => by
    change Word.tensor _ _ = Word.tensor _ _
    rw [pinLetters_realize X, pinLetters_realize Y]

/-- The chart of a word of typed letters is its pin chart. -/
theorem pinLetters_tupleChart : ∀ W : Word (Letter R), HEq ((pinLetters T).tupleChart W) (wordPinChart W)
  | .empty => HEq.rfl
  | .letter _ => HEq.rfl
  | .tensor X Y => SymPlGH.Evaluation.Odd.Record.orderedProductChart_heq
      (congrArg len (pinLetters_realize T X)) (congrArg len (pinLetters_realize T Y))
      (pinLetters_tupleChart X) (pinLetters_tupleChart Y)

/-- **The chart of the realization at a pair of typed letters is the identity.** -/
theorem pinLetters_chart_pair_mul (a b : Letter R) {Z : Word (Letter R)}
    (M : Word.Mat (typedAlphabet R P.field.complexEmbedding).dim Z (.tensor (.letter a) (.letter b))) :
    (pinLetters T).realization.chart (.tensor (.letter a) (.letter b)) * M = M := by
  change (typedChart (.letter a) (wordPinChart (.letter a)) ⊗ₖ typedChart (.letter b) (wordPinChart (.letter b))) *
    M = M
  rw [typedChart_wordPinChart, typedChart_wordPinChart, Matrix.one_kronecker_one]
  exact Matrix.one_mul M

/-- The flat matrix of the chart of a realized pair times a generated state is the flat matrix of the state. -/
theorem pinLetters_matFM_chart (a b : Letter R)
    (φ : Word.Mat (typedAlphabet R P.field.complexEmbedding).dim .empty (.tensor (.letter a) (.letter b))) :
    matFM (dim := fun _ => q) (X := .empty) (Y := (pinLetters T).realization.realize (.tensor (.letter a) (.letter b)))
      ((pinLetters T).realization.chart (.tensor (.letter a) (.letter b)) * φ) = matFM φ := by
  rw [pinLetters_chart_pair_mul]
  rfl

/-- **Every marked operator is a bank member at the charts of its two words** (the bank memberships of the
specified maps of the placed alphabet). -/
theorem pinLetters_mem {X Y : Word (Letter R)} (g : (typedAlphabet R P.field.complexEmbedding).Gen X Y) :
    (typedAlphabet R P.field.complexEmbedding).read g ∈ R.currentCodeMapBank
      (shores ((pinLetters T).realization.realize X)) (shores ((pinLetters T).realization.realize Y))
      (currents ((pinLetters T).realization.realize X)) (currents ((pinLetters T).realization.realize Y))
      ((pinLetters T).tupleChart X) ((pinLetters T).tupleChart Y) :=
  SymPlGH.Evaluation.Odd.Record.bank_congr_words (pinLetters_realize T X).symm (pinLetters_realize T Y).symm
    (pinLetters_tupleChart T X).symm (pinLetters_tupleChart T Y).symm
    (mem_bank_of_readTable g (typedChart_wordPinChart X) (typedChart_wordPinChart Y) (wordPinChart_typed X)
      (wordPinChart_typed Y) rfl)

end Pins

/-! ### A framed product datum read on an equal number of colours -/

section Cast

/-- **A framed product datum on `q` colours**, with its presentation and palette. -/
structure FramedAt (q : ℕ) where
  {P : Presentation q q}
  {R : ResiduePalette P}
  D : FramedProductData P R

/-- A framed product datum on `q₁` colours, read on `q₂ = q₁` colours. -/
def FramedAt.cast {q₁ q₂ : ℕ} (h : q₁ = q₂) (X : FramedAt q₁) : FramedAt q₂ := h ▸ X

variable {q₁ q₂ : ℕ} (h : q₁ = q₂) (X : FramedAt q₁) {Rl : ResiduePalette X.D.presentation}
  (hRl : Rl = X.D.residuePalette)

/-- A letter of a palette equal to that of the datum, read at the datum on `q₂` colours. -/
def castLetter (ℓ : Letter Rl) : Letter (X.cast h).D.residuePalette := by
  subst hRl
  subst h
  exact ℓ

/-- Casting a letter keeps its first component. -/
theorem castLetter_fst (ℓ : Letter Rl) : (castLetter h X hRl ℓ).1 = ℓ.1 := by
  subst hRl
  subst h
  rfl

/-- Theta data of a palette equal to that of the datum, read at the datum on `q₂` colours. -/
def castTheta (T : ThetaData Rl X.D.presentation.field.complexEmbedding) :
    ThetaData (X.cast h).D.residuePalette (X.cast h).D.presentation.field.complexEmbedding := by
  subst hRl
  subst h
  exact T

/-- The placed mirror of a palette equal to that of the datum, read at the datum on `q₂` colours. -/
def castMirror (Mi : ComplexMirror Rl X.D.presentation.field.complexEmbedding) :
    ComplexMirror (X.cast h).D.residuePalette (X.cast h).D.presentation.field.complexEmbedding := by
  subst hRl
  subst h
  exact Mi

/-- **The chart of a tested pair at the pin placement of the moved datum** (Section 44): if every vector of a family
reads, at `q₁` colours, as a generated state of a pair of letters of a palette equal to that of the datum, then it
reads, at `q₂ = q₁` colours, as the chart of the realized pair at the pin placement times a generated state. -/
theorem chart_cast (T : ThetaData Rl X.D.presentation.field.complexEmbedding) (ℓ : Letter Rl) {ι : Type}
    (S : Set (ι → ℂ)) (Lf : ℕ → (ι → ℂ) → FM)
    (hS : ∀ v ∈ S, ∃ φ ∈ (typedAlphabet Rl X.D.presentation.field.complexEmbedding).homSpan .empty
      (.tensor (.letter ℓ) (.letter ℓ)), Lf q₁ v = matFM φ) :
    ∀ v ∈ S, ∃ φ ∈ (typedAlphabet (X.cast h).D.residuePalette (X.cast h).D.presentation.field.complexEmbedding).homSpan
        .empty (.tensor (.letter (castLetter h X hRl ℓ)) (.letter (castLetter h X hRl ℓ))),
      Lf q₂ v = matFM (dim := fun _ => q₂) (X := .empty)
        (Y := (pinLetters (castTheta h X hRl T)).realization.realize
          (.tensor (.letter (castLetter h X hRl ℓ)) (.letter (castLetter h X hRl ℓ))))
        ((pinLetters (castTheta h X hRl T)).realization.chart
          (.tensor (.letter (castLetter h X hRl ℓ)) (.letter (castLetter h X hRl ℓ))) * φ) := by
  subst hRl
  subst h
  intro v hv
  obtain ⟨φ, hφ, e⟩ := hS v hv
  exact ⟨φ, hφ, e.trans (pinLetters_matFM_chart _ _ _ φ).symm⟩

end Cast

end SymPlGH.Evaluation.Odd.Typed
