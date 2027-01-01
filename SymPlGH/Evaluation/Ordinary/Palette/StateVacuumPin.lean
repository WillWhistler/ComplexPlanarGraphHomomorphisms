module

public import SymPlGH.Evaluation.Ordinary.Palette.StateVacPin
public import SymPlGH.Evaluation.Ordinary.Palette.StateXSource

/-!
# The vacuum projection of the strand reads as the trivial-grade pin

Theorem 17.23 (the vacuum pin in the grade reader is `P_0/√d`), Lemma 17.27 (the unit is in the unit grade),
Lemma 17.19.

A map of the palette with field lines on states on the strand is determined by its host matrix
(`stateExp_injective`). So a map `Q₀` with the host matrix of the vacuum atom is the vacuum pin
(`eq_stateVacPin_of_host`), and at a reading whose read vacuum is an opened point it reads as `√d` times the pin of
the grade reader at that point (`read_eq_pin_of_host`): the vacuum range is the range of the trivial-grade pin.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Frames
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter CompiledRole LineLetter)

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter L.period))

universe u v

/-- **A map of the strand with the host matrix of the vacuum atom is the vacuum pin.** -/
theorem eq_stateVacPin_of_host (Q₀ : (statePalette P words).homSpan αA αA)
    (hQ : hostA P words Q₀ = P.atoms.P P.atoms.vac) : Q₀ = stateVacPin P words :=
  Subtype.ext (stateExp_injective P words (hQ.trans (stateVacPin_host P words).symm))

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading d (statePalette P words))

/-- **The vacuum projection reads as the trivial-grade pin** (Lemmas 17.27 and 17.19): a map of the strand with the
host matrix of the vacuum atom reads as `√d` times the pin of the grade reader at the read vacuum. -/
theorem read_eq_pin_of_host (Q₀ : (statePalette P words).homSpan αA αA)
    (hQ : hostA P words Q₀ = P.atoms.P P.atoms.vac) {D : ℕ}
    (O : OpenedPoints d (R.w (Word.letter (none : PLetter L.period))) D) {t₀ : Fin D}
    (hvac : R.e₀.inv ≫ R.G (stateCodeVacuum P words) = O.pt t₀) :
    R.G Q₀ = ((Real.sqrt P.atoms.d : ℝ) : ℂ) • statePinA P words R O t₀ := by
  rw [eq_stateVacPin_of_host P words Q₀ hQ]
  exact stateVacPin_read P words R O hvac

end SymPlGH.Evaluation.Ordinary.Palette
