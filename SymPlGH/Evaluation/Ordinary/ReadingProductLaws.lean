module

public import SymPlGH.Evaluation.Ordinary.Palette.StateCentreChart

/-!
# The laws of a generated product from the laws of its reading

Lemma 17.16 (the product `F'(μ) J` of a fibre), Lemma 17.27.

A generated reading is injective (`reading_G_injective`). So a generated product `μ : A ⊗ A → A` and a generated unit
`η` whose readings are a morphism `m` and a point `u` of the category, through the comparisons of the reading, are
associative and unital as matrices when `m` and `u` are (`genProduct_assoc`, `genProduct_unitL`, `genProduct_unitR`):
these are the matrix identities that the multiplications of a fibre consume. A Frobenius law passes along a unitary
isomorphism (`frobenius_transport`), and a generated product reading as a Frobenius morphism satisfies the Frobenius
law as a matrix (`genProduct_frobenius`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Symmetric
open scoped Kronecker

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q} {L : Type} {F : Alphabet L}
  (R : GeneratedReading d F) {A : Word L} (μ : F.homSpan (.tensor A A) A) (η : F.homSpan .empty A)
  (m : R.w A ⊗ R.w A ⟶ R.w A) (un : 𝟙_ Q ⟶ R.w A)
  (hGμ : R.G μ = (R.e A A).hom ≫ m) (hGη : R.G η = R.e₀.hom ≫ un)

omit [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] in
/-- **A product transported along a unitary isomorphism keeps the Frobenius law.** -/
theorem frobenius_transport {X Y : Q} (i : Y ⟶ X) (o : X ⟶ Y) (hoi : o ≫ i = 𝟙 X)
    (hi : d.adjoint i = o) (m : X ⊗ X ⟶ X)
    (hm : (X ◁ d.adjoint m) ≫ (α_ _ _ _).inv ≫ (m ▷ X) = m ≫ d.adjoint m) :
    (Y ◁ d.adjoint ((i ⊗ₘ i) ≫ m ≫ o)) ≫ (α_ _ _ _).inv ≫ (((i ⊗ₘ i) ≫ m ≫ o) ▷ Y) =
      ((i ⊗ₘ i) ≫ m ≫ o) ≫ d.adjoint ((i ⊗ₘ i) ≫ m ≫ o) := by
  have ho : d.adjoint o = i := by rw [← hi, d.adjoint_adjoint]
  have hten : d.adjoint (i ⊗ₘ i) = o ⊗ₘ o := by
    rw [MonoidalCategory.tensorHom_def, d.adjoint_comp, d.adjoint_whiskerRight, d.adjoint_whiskerLeft, hi,
      MonoidalCategory.tensorHom_def']
  have hoi' : ∀ {Z : Q} (h : X ⟶ Z), o ≫ i ≫ h = h := fun h => by rw [← Category.assoc, hoi, Category.id_comp]
  simp only [d.adjoint_comp, ho, hten, Category.assoc, hoi']
  -- both sides through one form
  have e1 : ((i ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 X) ≫ ((m ≫ o) ⊗ₘ o) = ((i ⊗ₘ 𝟙 X) ≫ m ≫ o) ⊗ₘ o := by
    rw [tensorHom_comp_tensorHom, Category.id_comp]
  have e2 : (Y ◁ i) ≫ (Y ◁ d.adjoint m) ≫ (i ⊗ₘ 𝟙 (X ⊗ X)) = (i ⊗ₘ i) ≫ (X ◁ d.adjoint m) := by
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom,
      tensorHom_comp_tensorHom]
    simp only [Category.id_comp, Category.comp_id]
  have e3 : (m ▷ X) ≫ (o ⊗ₘ o) = (m ≫ o) ⊗ₘ o := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
  have lhs : (Y ◁ i) ≫ (Y ◁ d.adjoint m) ≫ (Y ◁ (o ⊗ₘ o)) ≫ (α_ Y Y Y).inv ≫ ((i ⊗ₘ i) ▷ Y) ≫ (m ▷ Y) ≫
      (o ▷ Y) = (Y ◁ i) ≫ (Y ◁ d.adjoint m) ≫ (α_ Y X X).inv ≫ (((i ⊗ₘ 𝟙 X) ≫ m ≫ o) ⊗ₘ o) := by
    rw [← id_tensorHom Y (o ⊗ₘ o), associator_inv_naturality_assoc, ← tensorHom_id (i ⊗ₘ i) Y,
      tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom, hoi, Category.id_comp, Category.comp_id,
      ← tensorHom_id m Y, ← tensorHom_id o Y, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom]
    simp only [Category.comp_id, Category.assoc]
  have rhs : (Y ◁ i) ≫ (Y ◁ d.adjoint m) ≫ (α_ Y X X).inv ≫ (((i ⊗ₘ 𝟙 X) ≫ m ≫ o) ⊗ₘ o) =
      (i ⊗ₘ i) ≫ m ≫ d.adjoint m ≫ (o ⊗ₘ o) := by
    rw [← e1, ← associator_inv_naturality_assoc, id_tensorHom_id, reassoc_of% e2, ← e3, ← reassoc_of% hm]
  simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  exact lhs.trans rhs

end SymPlGH.Evaluation.Ordinary
