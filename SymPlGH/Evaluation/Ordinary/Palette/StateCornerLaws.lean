module

public import SymPlGH.Evaluation.Ordinary.Palette.StateCentreTags

/-!
# The corner laws of the product of the strand

A balanced product vanishes on mismatched middle indices by the two middle diagonal units; moving $E_{j1}$ across a
matched middle index reduces its coefficient to the coefficient at middle index $1$; the outside actions then force
ordinary matrix multiplication times the map on multiplicities, the slots `Z.r` and `X.r`, `X.c` and `Y.r`, `Y.c`
and `Z.c` being paired as in matrix multiplication (Lemma 17.27).

In every reading of the palette the multiplications by states of the strand move through its product as the outside
actions and the balance of the text: a left multiplication on the first factor is a left multiplication of the product
(`mulReadA_lmulA_left`), a right multiplication on the second factor a right multiplication of the product
(`mulReadA_rmulA_right`), and a right multiplication on the first factor equals a left multiplication on the second
(`mulReadA_rmulA_lmulA`). The adjoints give the same laws for the adjoint of the product, the copy of the strand
(`comulA_lmulA`, `comulA_rmulA`, `comulA_middle`). On the two families of centre projections these laws route the row
and the column of a corner and balance its middle index.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Symmetric
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter L.period))

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading d (statePalette P words))

/-! ## The product -/

/-- **A left multiplication on the first factor is a left multiplication of the product.** -/
theorem mulReadA_lmulA_left (z : 𝟙_ Q ⟶ R.w αA) :
    (lmulA P words R z ▷ R.w αA) ≫ mulReadA P words R = mulReadA P words R ≫ lmulA P words R z := by
  unfold lmulA
  simp only [comp_whiskerRight, Category.assoc]
  rw [mulReadA_assoc]
  conv_rhs => rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc]
  monoidal

/-- **A right multiplication on the second factor is a right multiplication of the product.** -/
theorem mulReadA_rmulA_right (z : 𝟙_ Q ⟶ R.w αA) :
    (R.w αA ◁ rmulA P words R z) ≫ mulReadA P words R = mulReadA P words R ≫ rmulA P words R z := by
  unfold rmulA
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [mulReadA_assoc']
  conv_rhs => rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc]
  monoidal

/-- **The balance of the product**: a right multiplication on the first factor equals a left multiplication on the
second. -/
theorem mulReadA_rmulA_lmulA (z : 𝟙_ Q ⟶ R.w αA) :
    (rmulA P words R z ▷ R.w αA) ≫ mulReadA P words R = (R.w αA ◁ lmulA P words R z) ≫ mulReadA P words R := by
  unfold lmulA rmulA
  simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [mulReadA_assoc]
  monoidal

/-! ## The copy -/

/-- **The adjoint of a left multiplication moves through the copy onto the first factor.** -/
theorem comulA_lmulA (z : 𝟙_ Q ⟶ R.w αA) :
    d.adjoint (lmulA P words R z) ≫ d.adjoint (mulReadA P words R) =
      d.adjoint (mulReadA P words R) ≫ (d.adjoint (lmulA P words R z) ▷ R.w αA) := by
  have h := congrArg d.adjoint (mulReadA_lmulA_left P words R z)
  rw [d.adjoint_comp, d.adjoint_comp, d.adjoint_whiskerRight] at h
  exact h.symm

/-- **The adjoint of a right multiplication moves through the copy onto the second factor.** -/
theorem comulA_rmulA (z : 𝟙_ Q ⟶ R.w αA) :
    d.adjoint (rmulA P words R z) ≫ d.adjoint (mulReadA P words R) =
      d.adjoint (mulReadA P words R) ≫ (R.w αA ◁ d.adjoint (rmulA P words R z)) := by
  have h := congrArg d.adjoint (mulReadA_rmulA_right P words R z)
  rw [d.adjoint_comp, d.adjoint_comp, d.adjoint_whiskerLeft] at h
  exact h.symm

/-- **The balance of the copy**: the adjoint of a right multiplication on the first factor equals the adjoint of a left
multiplication on the second. -/
theorem comulA_middle (z : 𝟙_ Q ⟶ R.w αA) :
    d.adjoint (mulReadA P words R) ≫ (d.adjoint (rmulA P words R z) ▷ R.w αA) =
      d.adjoint (mulReadA P words R) ≫ (R.w αA ◁ d.adjoint (lmulA P words R z)) := by
  have h := congrArg d.adjoint (mulReadA_rmulA_lmulA P words R z)
  rw [d.adjoint_comp, d.adjoint_comp, d.adjoint_whiskerRight, d.adjoint_whiskerLeft] at h
  exact h

end SymPlGH.Evaluation.Ordinary.Palette
