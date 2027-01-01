module

public import SymPlGH.Evaluation.Ordinary.Palette.StateSuperVacPinScale

/-!
# The vacuum pin of super points resolving a projection equal to the read vacuum pin

See Section 17. For super points of the read strand resolving a projection
`Pr` equal to the read vacuum pin, the vacuum pin reads as `(√d)⁻¹` times the projection onto the super points
(`SuperPoints.vacPinDiag_eq_of_range`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Symmetric SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Evaluation.Structural
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)
open SymPlGH.Algebra.SuperStar FinSuperStarAlgebra SymPlGH.CopyPartition
open scoped Matrix Kronecker

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M₀ : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M₀ x y)} {P : PaletteData L}
  {W : Type} {words : W → List (LineLetter L.period)}
  {Q : Type*} {instC : Category Q} {instP : Preadditive Q} {instL : Linear ℂ Q}
  {instM : MonoidalCategory Q} [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading d (statePalette P words)) {f : Q} {m m' : ℕ}
  {U : Fin m → (𝟙_ Q ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)))}
  {Wo : Fin m' → (f ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)))}
  {ε : f ⊗ f ≅ 𝟙_ Q} {M : Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → ℂ} {e : Fin m ⊕ Fin m' → ℂ}

/-- **The vacuum pin of super points resolving the read vacuum pin** (Section 17): for super points
resolving a projection `Pr` equal to the read vacuum pin, the vacuum pin reads as `(√d)⁻¹` times the projection onto the
super points. -/
theorem SuperPoints.vacPinDiag_eq_of_range
    {Pr : R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ⟶
      R.w (Word.letter (some CompiledLetter.even : PLetter L.period))}
    (h : Pr = R.G (stateVacPin P words))
    {μ : R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ⊗
      R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ⟶
        R.w (Word.letter (some CompiledLetter.even : PLetter L.period))}
    {η : 𝟙_ Q ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period))}
    (hP : SuperPoints d ε Pr U Wo μ η M e) :
    R.diag (recordGenMapX P words 0) vacPinDiag = (((Real.sqrt P.atoms.d : ℝ) : ℂ))⁻¹ • superProj d U Wo := by
  subst h
  exact SuperPoints.vacPinDiag_eq R hP

end SymPlGH.Evaluation.Ordinary.Palette
