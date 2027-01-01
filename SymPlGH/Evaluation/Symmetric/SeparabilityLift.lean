module

public import SymPlGH.Evaluation.Symmetric.SeparabilityCarriage

/-!
# The separability equation carried by a lift (Section 15)

See Lemma 15.16: every structural map at the matching cut lifts to the transported objects, and an equation between
such lifted maps holds when it holds at the matching cut, since both sides intertwine the passage through `eW` and
tensoring with `eW` is faithful.

A lifted map `fh : Xh ⟶ Xh` intertwines a map `f : X ⟶ X` through a passage `r : Xh ⊗ W ⟶ W ⊗ X` with a
left inverse when `(fh ▷ W) ≫ r = r ≫ (W ◁ f)` (`Intertwines`). If tensoring with `W` is faithful on
the endomorphisms of `Xh`, two lifted maps intertwining equal maps are equal (`eq_of_intertwines`). So
the separability equation of the lifted structure maps (`sepMorW` with the lifted product, unit and
crossing) holds when it holds before the lift, provided the lifted separability morphism and the lifted
`η^† ≫ η` intertwine their counterparts (`sepEq_of_intertwines`). These two intertwinings are
statements about finitely many composites of the lifted structure maps; they follow from the
intertwining of the product, the unit, the crossing and the adjoint of the unit, composed and whiskered.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory SymPlGH.CompactOpening

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- `fh` intertwines `f` through the passage `r`. -/
def Intertwines {Xh X W : C} (r : Xh ⊗ W ⟶ W ⊗ X) (fh : Xh ⟶ Xh) (f : X ⟶ X) : Prop :=
  (fh ▷ W) ≫ r = r ≫ (W ◁ f)

end SymPlGH.Evaluation.Symmetric
