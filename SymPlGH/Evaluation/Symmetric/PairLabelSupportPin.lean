module

public import SymPlGH.Evaluation.Symmetric.PairLabelSupport

/-!
# The pair supports of the pinned readers from the pair supports of the grade factors

See Lemmas 17.16 and 17.27. When the pinned readers
of the strand are multiples of the grade factors (`hpin`) and the grade factors have the pair supports of their grades
(`PairGradeSupport`), every pinned reader has the pair support of its grade (`pairLabelSupport_of_pin`): the hypothesis
`hA` of the pair supports of the components of the odd letters at the cut.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q]

namespace PointedLabels

variable {d : MonoidalDagger Q} {J₀ : Type} {P : PointedLabels d (J₀ × Bool)}

/-- **The pinned readers have the pair supports of their grades** when they are multiples of grade factors with
these pair supports. -/
theorem pairLabelSupport_of_pin {W : Q} {D : ℕ} {G : Type} [Group G] [MulAction G J₀] {gr : Fin D → (W ⟶ W)}
    {gtr : Fin D → G} (hG : P.PairGradeSupport gr gtr) {pinned : Fin D → (W ⟶ W)} {a : ℂ}
    (hpin : ∀ g, pinned g = a • gr g) (t : Fin D) : P.PairLabelSupport (pinned t) fun x => gtr t • x := by
  rw [hpin t]
  exact PairLabelSupport.smul ((pairGradeSupport_iff gr gtr).mp hG t) a

end PointedLabels

end SymPlGH.Evaluation.Symmetric
