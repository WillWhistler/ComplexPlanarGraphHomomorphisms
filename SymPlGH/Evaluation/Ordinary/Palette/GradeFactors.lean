module

public import SymPlGH.Evaluation.Ordinary.Palette.StateTags

/-!
# Grade factors of the strand without label supports

See Lemmas 17.27 and 17.16. The grade factors of `A`
(`GradeFactorsA`) are a complete family of orthogonal self-adjoint idempotents on the reading of `A`. Grade factors
with the label support of their tags (`GradeTagsA`) are grade factors (`GradeTagsA.factors`). Over the labels of the
pairs of a fermion a grade factor steps a label to both labels of a pair, so it has no single-label support there; the
facts about tags, centre points and controlled projectors that use only the four laws are stated for grade factors.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Symmetric
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading d (statePalette P words)) {D : ℕ}

local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter L.period))

/-- **The grade factors of `A`**: endomorphisms of the reading of `A`, a complete family of orthogonal self-adjoint
idempotents. -/
structure GradeFactorsA (gr : Fin D → (R.w αA ⟶ R.w αA)) : Prop where
  idem : ∀ t, gr t ≫ gr t = gr t
  orth : ∀ t s, t ≠ s → gr t ≫ gr s = 0
  adj : ∀ t, d.adjoint (gr t) = gr t
  total : ∑ t, gr t = 𝟙 _

variable {P words R}

/-- **Grade factors with label supports are grade factors.** -/
theorem GradeTagsA.factors [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)] {Lab : Type} [Fintype Lab] [DecidableEq Lab]
    {Pl : PointedLabels d Lab} {gr : Fin D → (R.w αA ⟶ R.w αA)} {shift : Fin D → Lab → Lab}
    (HG : GradeTagsA P words R Pl gr shift) : GradeFactorsA P words R gr :=
  ⟨HG.idem, HG.orth, HG.adj, HG.total⟩

end SymPlGH.Evaluation.Ordinary.Palette
