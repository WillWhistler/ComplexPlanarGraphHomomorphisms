module

public import SymPlGH.Paper.Section17GradingCut
public import SymPlGH.Evaluation.Symmetric.OrbitPointedLabels

/-!
# Lemma 17.15(a) at the pointed cut category of a selected orbit, as a statement on its projection completion

`KarCo`: the scaled grade pins at opened points of a reading over the projection completion of a monoidal dagger
category are a scaled coisometry for the product of the strand (the relation of Lemma 17.15(a), `CoisometryFamily`).
`co_toKar`: at the pointed cut category of a selected orbit (`orbitCutDagger`, the projection completion of the
quotient of the orbit), the coisometry of the pins is this statement for the monoidal dagger of the quotient.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section17

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Symmetric
open SymPlGH.CompactOpening SymPlGH.ComplexDagger
open SymPlGH.Evaluation.Ordinary.Palette
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

/-- **The scaled grade pins of a reading over a projection completion are a scaled coisometry for its product**
(Lemma 17.15(a)). -/
def KarCo {Q : Type} [Category.{0} Q] [Preadditive Q] [Linear ℂ Q]
    [MonoidalCategory Q] [MonoidalPreadditive Q] [MonoidalLinear ℂ Q]
    {d : MonoidalDagger Q}
    (R : GeneratedReading (DaggerKaroubi.monoidalDagger d) (statePalette P words))
    {n : ℕ} (O : OpenedPoints (DaggerKaroubi.monoidalDagger d) (R.w (.letter none)) n)
    (cg k : ℂ) (idx : Fin n → Fin n → Fin n) : Prop :=
  CoisometryFamily P words R (fun t => cg • statePinA P words R O t) k idx

section Orbit

variable {C : Type} [Category.{0} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : ComplexDagger C} (N : CStarNorm d) [T : N.TensorContractive]

/-- The monoidal structure on `N.Completed`. -/
local instance coKarCompletedMonoidal : MonoidalCategory N.Completed :=
  N.monoidalCompleted T
/-- The tensor product on `N.Completed` is additive in each variable. -/
local instance coKarCompletedPreadditive : MonoidalPreadditive N.Completed :=
  N.monoidal_completed_preadditive
/-- The tensor product on `N.Completed` is `ℂ`-linear in each variable. -/
local instance coKarCompletedLinear : MonoidalLinear ℂ N.Completed := N.monoidal_completed_linear

variable (D : MonoidalDagger N.Completed) (dagger : D.toComplexDagger = N.dagger)
  {A : Type} [Group A] (Lb : A → N.Completed) (labelInverse : ∀ a, TensorInverse (Lb a))
  (unitIso : Lb 1 ≅ 𝟙_ N.Completed) (tensorIso : ∀ a b, Lb a ⊗ Lb b ≅ Lb (a * b))
  (y : completedUnitSpectrum N) [resolve : HasFiniteLabelResolutions N Lb]

/-- **Lemma 17.15(a) at the pointed cut category of a selected orbit, on its projection completion**: the
coisometry of the scaled pins of a reading over `orbitCutDagger` is `KarCo` for the monoidal dagger of the quotient of
the orbit. -/
theorem co_toKar
    (R : GeneratedReading (orbitCutDagger N D dagger Lb labelInverse unitIso tensorIso y) (statePalette P words))
    {n : ℕ} (O : OpenedPoints (orbitCutDagger N D dagger Lb labelInverse unitIso tensorIso y) (R.w (.letter none)) n)
    (cg k : ℂ) (idx : Fin n → Fin n → Fin n)
    (h : CoisometryFamily P words R (fun t => cg • statePinA P words R O t) k idx) :
    KarCo P words (d := completedOrbitMonoidalDagger N D dagger Lb labelInverse unitIso tensorIso y) R O cg k idx := by
  exact h

end Orbit

end SymPlGH.Paper.Section17
