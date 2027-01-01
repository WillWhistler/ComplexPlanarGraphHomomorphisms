module

public import SymPlGH.Evaluation.Ordinary.Palette.StateLineCups
public import SymPlGH.Evaluation.Ordinary.Palette.StateCodePassage
public import SymPlGH.Evaluation.Symmetric.OpenedPointsCentral
/-!
# The plain palette of a regular fibre of the palette with opened code points

Lemma 17.16 (the fibre without a fermion: `J_0 := J` and `F' := F`), Lemmas 17.6, 17.8 and 17.19 and
Theorem 17.23. For a reading of the palette with every field line on the range of its state in a pointed dagger
category, the data of the labelled fibre without a fermion (`Ordinary.PlainPalette`) on its regular
fibre are:

* the field lines are the line letters (`IsFieldLine`); each has one left label over every right label
  (`stateLineDim`, from the unitary line cups);
* the neutral letter is the code letter `κ` (`StateNeutral`) and the even sort is `A` (`StateEven`); the
  left action of `κ` on `A` is the adjoint of the grade reader, the right action passes the code first,
  the product is the code product (`stateLeftAct`, `stateRightAct`, `stateNeutralMul`);
* the passage of `κ` past a word is the braiding of the code range past its realized word
  (`stateCodePassage`), natural for every map of the palette when the code passes the extras of the palette
  (`LineCodePasses`, Lemmas 17.6 and 17.8); past `κ` itself it is the passage of the generator of the palette;
* the code object carries complete orthonormal opened points Theorem 13.16, so the fibre of `κ`
  vanishes between distinct labels; a passage of the code past a word that the opened points pass literally
  (`PassLiteral`) reads as the half-braiding of the sum of units of the opened points (`statePassage_central`);
  if each opened point passes the reading of the passage of the code past the code literally (`hKK`), that
  passage is the flip of the fibre Lemma 17.16;
* the grade readers of Lemma 17.19 are pinned at opened points of codes, which are maps of the
  opened category and not of the palette, so the reader set of the palette is empty (`stateReaders`),
  and the grade and centre facts of the record are carried by the label support of the pinned readers.

`statePlainPalette` assembles these data.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Symmetric
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)
open scoped Matrix Kronecker

universe u v

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

/-- **The neutral letter of the palette**: the code letter. -/
def StateNeutral (a : PLetter L.period) : Prop := a = none

/-- **The even sort of the palette**: the strand `A`. -/
def StateEven (a : PLetter L.period) : Prop := a = some .even

/-- **The reader set of the palette**: empty, the grade and centre readers being pinned at opened points
of codes. -/
def stateReaders : ∀ X : Word (PLetter L.period), Set (Mat (statePalette P words).dim X X) := fun _ => ∅

section Literal

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading d (statePalette P words)) {D : ℕ} (O : OpenedPoints d (R.w (.letter none)) D)

/-- **The opened points pass a passage of the code literally**: for a passage `g` of the code letter past a
word `Y`, `(p_i ▷ Y) ≫ g = λ ≫ ρ⁻¹ ≫ (Y ◁ p_i)` at every opened point `p_i`. -/
def PassLiteral (Y : Word (PLetter L.period))
    (g : (statePalette P words).homSpan (.tensor (.letter none) Y) (.tensor Y (.letter none))) : Prop :=
  ∀ i, (O.pt i ▷ R.w Y) ≫ (R.e (.letter none) Y).inv ≫ R.G g ≫ (R.e Y (.letter none)).hom =
    (λ_ _).hom ≫ (ρ_ _).inv ≫ (R.w Y ◁ O.pt i)

/-- **A passage of the code reads as the half-braiding of the sum of units** of the opened points, when they pass it
literally: for every word `Y` and every passage `g` of the code past `Y`. -/
theorem statePassage_central {Y : Word (PLetter L.period)}
    {g : (statePalette P words).homSpan (.tensor (.letter none) Y) (.tensor Y (.letter none))}
    (h : PassLiteral P words R O Y g) :
    R.G g = (R.e (.letter none) Y).hom ≫ (O.sumCentral.half (R.w Y)).hom ≫ (R.e Y (.letter none)).inv := by
  rw [OpenedPoints.sumCentral_half, ← O.eq_sumHalf _ h]
  simp

end Literal

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)]
  {d : MonoidalDagger Q} {Lab : Type} [Fintype Lab] [DecidableEq Lab] (Pl : PointedLabels d Lab)
  (R : GeneratedReading d (statePalette P words)) {D : ℕ} (O : OpenedPoints d (R.w (.letter none)) D)

/-- **The opened points pass the passage of the code past the code literally.** -/
def CodePassLiteral : Prop :=
  ∀ i, (O.pt i ▷ R.w (.letter none)) ≫ (R.e (.letter none) (.letter none)).inv ≫
      R.G (statePassage P words (.letter none)) ≫ (R.e (.letter none) (.letter none)).hom =
    (λ_ _).hom ≫ (ρ_ _).inv ≫ (R.w (.letter none) ◁ O.pt i)

variable [NeZero L.period]

end SymPlGH.Evaluation.Ordinary.Palette
