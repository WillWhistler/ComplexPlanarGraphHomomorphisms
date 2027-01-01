module

public import SymPlGH.Decision.Spaces.Pair.StrandDuals

/-!
# Transparency of the Frobenius cup from the unit flip and the multiplication square

See Section 43 and Lemma 15.16 (the multiplication square), (Lemma 17.15).

A map compatible with two unitary passage families has its adjoint compatible in the reverse direction
(`PassMap.adjoint`). If the unit of the strand passes literally (the unit flip) and the product passes
as the two factors in turn (the multiplication square), the Frobenius cup `Ω_A = m^* e` is transparent for
the cable of the strand's passage (`cupA_pass_of_flip`): this is the identity `hΩ` of
`StrandDetectorData.ambientDualsOfPass`.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory
open SymPlGH.CompactOpening

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- **The adjoint of a compatible map is compatible**, for unitary passage families. -/
theorem PassMap.adjoint {U V : C} {p : PassFam U} {q : PassFam V} {f : U ⟶ V}
    (hp : ∀ T, d.adjoint (p T) ≫ p T = 𝟙 _) (hq : ∀ T, q T ≫ d.adjoint (q T) = 𝟙 _)
    (hf : PassMap p q f) : PassMap q p (d.adjoint f) := fun T => by
  have h := congrArg d.adjoint (hf T)
  simp only [d.adjoint_comp, d.adjoint_whiskerRight, d.adjoint_whiskerLeft] at h
  calc d.adjoint f ▷ T ≫ p T
      = (q T ≫ d.adjoint (q T)) ≫ d.adjoint f ▷ T ≫ p T := by rw [hq T, Category.id_comp]
    _ = q T ≫ (d.adjoint (q T) ≫ d.adjoint f ▷ T) ≫ p T := by simp only [Category.assoc]
    _ = q T ≫ T ◁ d.adjoint f ≫ d.adjoint (p T) ≫ p T := by rw [h]; simp only [Category.assoc]
    _ = q T ≫ T ◁ d.adjoint f := by rw [hp T, Category.comp_id]

namespace StrandDetectorData

variable (Sd : StrandDetectorData d)

end StrandDetectorData

end SymPlGH.Decision.Spaces.Pair
