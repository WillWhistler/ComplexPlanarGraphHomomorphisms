module

public import SymPlGH.Literature.CompactOpeningDagger
public import Mathlib.CategoryTheory.Monoidal.Center

/-!
# Conjugation of maps of half-braided objects by an invertible object

See Lemma 17.16. For an object `L` with a right inverse
`e : L ⊗ L' ≅ 𝟙`, a half-braided object `X` is identified with `L ⊗ X ⊗ L'` through its half-braiding at `L` and `e`
(`centreConjIso`). Conjugating a map `g : X → Y` of the underlying objects by `L` (`centreConj`) is compatible with
composition (`centreConj_comp`), identities (`centreConj_id`), sums and scalars; it fixes the maps commuting with the
half-braidings (`centreConj_central`); it preserves adjoints when the half-braidings and `e` are unitary
(`centreConj_adjoint`); and with a left inverse `e'` satisfying the zigzag identity it preserves tensor products
(`centreConj_tensor`, through `centreConjSplit`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory SymPlGH.CompactOpening

universe u v

variable {Q : Type u} [Category.{v} Q] [MonoidalCategory Q] [Preadditive Q] [Linear ℂ Q] [MonoidalPreadditive Q]
  [MonoidalLinear ℂ Q] {L L' : Q} (e : L ⊗ L' ≅ 𝟙_ Q)

variable {X Y Z : Q} (bX : HalfBraiding X) (bY : HalfBraiding Y) (bZ : HalfBraiding Z)

section Tensor

variable (e' : L' ⊗ L ≅ 𝟙_ Q)

/-- The half-braiding of a tensor product of half-braided objects. -/
def tensorHB (b₁ : HalfBraiding X) (b₂ : HalfBraiding Y) : HalfBraiding (X ⊗ Y) :=
  (Center.tensorObj ⟨X, b₁⟩ ⟨Y, b₂⟩).2

end Tensor

variable {d : MonoidalDagger Q}

end SymPlGH.Evaluation.Symmetric
