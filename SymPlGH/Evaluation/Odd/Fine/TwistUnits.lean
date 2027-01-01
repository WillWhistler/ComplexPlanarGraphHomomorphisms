module

public import SymPlGH.Evaluation.Odd.Fine.HostFrobenius

/-!
# The twist carries the twisted units to the units of the two squares (Lemma 15.17)

Lemma 15.17 (the unit `ι ⊗ ι` of `J′` on the two host letters), Lemma 15.16.

For a twist passage `τ : L ⊗ R ⟶ R ⊗ L` of two Frobenius algebras, `τ` carries the unit state `η_L ⊗ η_R` to
`η_R ⊗ η_L` (`TwistPassage.unit_swap`), and the twist of the two host letters carries the square of the twisted unit
to the units of the squares `R ⊗ R` and `L ⊗ L` (`TwistPassage.twist_units`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory
open SymPlGH.Evaluation.Odd.Structure

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C}
  {AR AL : FrobeniusAlgebra D} {τ : AL.obj ⊗ AR.obj ⟶ AR.obj ⊗ AL.obj}

/-- **The twist passage swaps the unit states.** -/
theorem TwistPassage.unit_swap (h : TwistPassage AR AL τ) :
    (λ_ (𝟙_ C)).inv ≫ (AL.unit ⊗ₘ AR.unit) ≫ τ = (λ_ (𝟙_ C)).inv ≫ (AR.unit ⊗ₘ AL.unit) := by
  calc (λ_ (𝟙_ C)).inv ≫ (AL.unit ⊗ₘ AR.unit) ≫ τ
      = (λ_ (𝟙_ C)).inv ≫ (AL.unit ▷ 𝟙_ C) ≫ ((AL.obj ◁ AR.unit) ≫ τ) := by
        rw [MonoidalCategory.tensorHom_def]; simp only [Category.assoc]
    _ = (λ_ (𝟙_ C)).inv ≫ (AL.unit ▷ 𝟙_ C) ≫ (ρ_ AL.obj).hom ≫ (λ_ AL.obj).inv ≫ (AR.unit ▷ AL.obj) := by
        rw [h.unitR]; simp only [Category.assoc]
    _ = (λ_ (𝟙_ C)).inv ≫ (AR.unit ⊗ₘ AL.unit) := by
        rw [MonoidalCategory.tensorHom_def', ← leftUnitor_inv_naturality_assoc, rightUnitor_naturality_assoc,
          ← unitors_equal, Iso.inv_hom_id_assoc]

/-- **The twist carries the square of the twisted unit to the units of the squares.** -/
theorem TwistPassage.twist_units (h : TwistPassage AR AL τ) :
    (λ_ (𝟙_ C)).inv ≫ (twistedUnit AR AL ⊗ₘ twistedUnit AR AL) ≫ twist AR.obj AL.obj τ =
      (λ_ (𝟙_ C)).inv ≫
        (((λ_ (𝟙_ C)).inv ≫ (AR.unit ⊗ₘ AR.unit)) ⊗ₘ ((λ_ (𝟙_ C)).inv ≫ (AL.unit ⊗ₘ AL.unit))) := by
  have hs : ((λ_ (𝟙_ C)).inv ≫ (AL.unit ⊗ₘ AR.unit)) ≫ τ = (λ_ (𝟙_ C)).inv ≫ (AR.unit ⊗ₘ AL.unit) := by
    rw [Category.assoc]; exact h.unit_swap
  set s := (λ_ (𝟙_ C)).inv ≫ (AL.unit ⊗ₘ AR.unit) with hsdef
  have key : (AR.unit ⊗ₘ ((λ_ (𝟙_ C)).inv ≫ (s ⊗ₘ AL.unit))) ≫
      (AR.obj ◁ ((τ ▷ AL.obj) ≫ (α_ AR.obj AL.obj AL.obj).hom)) =
      AR.unit ⊗ₘ ((λ_ (𝟙_ C)).inv ≫ ((s ≫ τ) ⊗ₘ AL.unit) ≫ (α_ AR.obj AL.obj AL.obj).hom) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id, Category.assoc,
      ← Category.assoc (s ⊗ₘ AL.unit), ← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
  calc (λ_ (𝟙_ C)).inv ≫ (twistedUnit AR AL ⊗ₘ twistedUnit AR AL) ≫ twist AR.obj AL.obj τ
      = (λ_ (𝟙_ C)).inv ≫ ((AR.unit ⊗ₘ ((λ_ (𝟙_ C)).inv ≫ (s ⊗ₘ AL.unit))) ≫
          (AR.obj ◁ ((τ ▷ AL.obj) ≫ (α_ AR.obj AL.obj AL.obj).hom))) ≫
          (α_ AR.obj AR.obj (AL.obj ⊗ AL.obj)).inv := by
        unfold twist twistedUnit
        rw [hsdef]
        simp only [MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight,
          Category.assoc]
        monoidal
    _ = _ := by
        rw [key, hs]
        simp only [MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight,
          Category.assoc]
        monoidal

/-- The square of a unit read through the right unitor is the unit of the square power. -/
theorem unit_sq_rightUnitor (A : FrobeniusAlgebra D) :
    ((λ_ (𝟙_ C)).inv ≫ (A.unit ⊗ₘ A.unit)) ≫ (A.obj ◁ (ρ_ A.obj).inv) =
      (λ_ (𝟙_ C)).inv ≫ (A.unit ⊗ₘ ((λ_ (𝟙_ C)).inv ≫ (A.unit ⊗ₘ 𝟙 (𝟙_ C)))) := by
  rw [Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id, rightUnitor_inv_naturality,
    ← unitors_inv_equal, ← tensorHom_id]

/-- **The square of the twisted unit read through the inclusion of two square powers** (Lemma 15.17): for maps
`i, j` of ranges into the square powers `R ⊗ (R ⊗ 1)`, `L ⊗ (L ⊗ 1)`, read on the two host letters through the right
unitors and the twist, the adjoint inclusion carries `η ⊗ η` to the tensor of the units of the square powers read
through `iᴴ` and `jᴴ`. -/
theorem TwistPassage.twistedUnit_liftIncl (h : TwistPassage AR AL τ) {Rt Rf : C}
    (i : Rt ⟶ AR.obj ⊗ (AR.obj ⊗ 𝟙_ C)) (j : Rf ⟶ AL.obj ⊗ (AL.obj ⊗ 𝟙_ C)) :
    ((λ_ (𝟙_ C)).inv ≫ (twistedUnit AR AL ⊗ₘ twistedUnit AR AL)) ≫
        D.adjoint (((i ≫ (AR.obj ◁ (ρ_ AR.obj).hom)) ⊗ₘ (j ≫ (AL.obj ◁ (ρ_ AL.obj).hom))) ≫
          D.adjoint (twist AR.obj AL.obj τ)) =
      (λ_ (𝟙_ C)).inv ≫ ((((λ_ (𝟙_ C)).inv ≫ (AR.unit ⊗ₘ ((λ_ (𝟙_ C)).inv ≫ (AR.unit ⊗ₘ 𝟙 (𝟙_ C))))) ≫
        D.adjoint i) ⊗ₘ (((λ_ (𝟙_ C)).inv ≫ (AL.unit ⊗ₘ ((λ_ (𝟙_ C)).inv ≫ (AL.unit ⊗ₘ 𝟙 (𝟙_ C))))) ≫
          D.adjoint j)) := by
  rw [D.adjoint_comp, D.adjoint_adjoint, SymPlGH.ComplexDagger.DaggerKaroubi.adjoint_tensor D, D.adjoint_comp,
    D.adjoint_comp, D.adjoint_whiskerLeft, D.adjoint_whiskerLeft, MonoidalDagger.adjoint_rightUnitor,
    MonoidalDagger.adjoint_rightUnitor]
  simp only [Category.assoc]
  rw [reassoc_of% h.twist_units, tensorHom_comp_tensorHom, ← Category.assoc ((λ_ (𝟙_ C)).inv ≫ _),
    ← Category.assoc ((λ_ (𝟙_ C)).inv ≫ (AL.unit ⊗ₘ AL.unit)), unit_sq_rightUnitor, unit_sq_rightUnitor]
  simp only [Category.assoc]

end SymPlGH.Evaluation.Odd.Fine
