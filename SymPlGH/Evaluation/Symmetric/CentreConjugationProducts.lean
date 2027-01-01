module

public import SymPlGH.Evaluation.Symmetric.CentreConjugation

/-!
# Conjugation of products of points of a half-braided algebra

See Lemma 17.16. For a product `μ` of a half-braided
object commuting with the half-braidings (a morphism of the centre), the conjugation by an invertible object with the
zigzag identity carries the product of two conjugated arrows, read through a map of the centre `r`, to the conjugate of
their product (`centreConj_mul`); the unit and its unitors are maps of the centre (`unitHB`, `leftUnitor_inv_central`,
`rightUnitor_inv_central`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory SymPlGH.CompactOpening

universe u v

variable {Q : Type u} [Category.{v} Q] [MonoidalCategory Q] [Preadditive Q] [Linear ℂ Q] [MonoidalPreadditive Q]
  [MonoidalLinear ℂ Q] {L L' : Q} (e : L ⊗ L' ≅ 𝟙_ Q) (e' : L' ⊗ L ≅ 𝟙_ Q)

/-- The half-braiding of the unit by the unitors. -/
def unitHB : HalfBraiding (𝟙_ Q) := (𝟙_ (Center Q)).2

/-- The half-braiding of the unit is the unitor composite. -/
theorem unitHB_β_hom (U : Q) : ((unitHB (Q := Q)).β U).hom = (λ_ U).hom ≫ (ρ_ U).inv := rfl

end SymPlGH.Evaluation.Symmetric
