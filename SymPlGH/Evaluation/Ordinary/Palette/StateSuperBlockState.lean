module

public import SymPlGH.Evaluation.Ordinary.Palette.StateSuperCornerSpans
public import SymPlGH.Evaluation.Ordinary.Palette.Notation

/-!
# The block states of the strand at super points

Theorem 17.23,
Lemma 17.19.

The point of a coordinate vector is the combination of the even points by its even coordinates times `s`
(`superEvenPt_eq_coordPt`), and the points of the diagonal units of a block sum to the point of the block unit
(`sum_superEvenPt_units`): the field `hblk` of the corner rank at super points, with the block state
`superEvenPt U eqv s (Z.z l)`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Symmetric
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)
open SymPlGH.Algebra.SuperStar

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M₀ : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M₀ x y)} {P : PaletteData L}
  {W : Type} {words : W → List (LineLetter L.period)}

open scoped Notation.αA

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  {R : GeneratedReading d (statePalette P words)} {m m' : ℕ} (U : Fin m → (𝟙_ Q ⟶ R.w αA))
  {A : FinSuperStarAlgebra} (eqv : Fin m ⊕ Fin m' ≃ Fin A.N) (s : ℂ)

/-- **The point of a coordinate vector is a combination of the even points.** -/
theorem superEvenPt_eq_coordPt (x : Fin A.N → ℂ) :
    superEvenPt U eqv s x = coordPt U (fun i => s * x (eqv (.inl i))) := by
  rw [coordPt_apply]
  unfold superEvenPt
  rw [Finset.smul_sum]
  simp only [smul_smul]

end SymPlGH.Evaluation.Ordinary.Palette
