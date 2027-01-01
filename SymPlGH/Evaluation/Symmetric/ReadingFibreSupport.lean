module

public import SymPlGH.Evaluation.Symmetric.ReadingFibreMor
public import SymPlGH.Evaluation.Symmetric.LabelSupportSplit

/-!
# The fibre of a morphism vanishes off its label support

See Lemmas 17.27 and 17.16. In the regular fibre of a reading in a
pointed category, the fibre of an endomorphism with label support `σ` vanishes between the labels `a, c` with
`c ≠ σ a` (`fibreMor_eq_zero_of_support`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces
open scoped Matrix InnerProductSpace

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)]

namespace GeneratedReading

variable {d : MonoidalDagger Q} {Lab : Type} (P : PointedLabels d Lab)
  {L : Type} {F : Alphabet L} (R : GeneratedReading d F) [Fintype Lab] [DecidableEq Lab]

omit [Fintype Lab] in
/-- **The fibre of an endomorphism vanishes off its label support.** -/
theorem fibreMor_eq_zero_of_support {W : Word L} {f : R.w W ⟶ R.w W} {σ : Lab → Lab} (hf : P.LabelSupport f σ)
    {a c : Lab} (hc : c ≠ σ a) : R.fibreMor P f a c = 0 := by
  funext i j
  change inner ℂ (R.basis P W a c i) ((P.rowState a).right (f ▷ P.obj c) (R.basis P W a c j)) = 0
  obtain ⟨u, hu⟩ := ((P.rowState a).vector _).surjective (R.basis P W a c j)
  rw [← hu, ComplexDagger.RowState.right_vector, hf a c u hc, map_zero, inner_zero_right]

end GeneratedReading

end SymPlGH.Evaluation.Symmetric
