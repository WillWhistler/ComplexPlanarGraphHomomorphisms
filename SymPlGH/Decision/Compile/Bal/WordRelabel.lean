module

public import SymPlGH.Decision.Spaces.Pair.Realization
public import SymPlGH.Decision.Spaces.Pair.Relabelling
public import SymPlGH.Decision.Compile.Bal.Read

/-!
# Word functors read on relabelled letters

See Lemma 43.6. A strict functor on words `Φ` into a category whose readings of the words
in the letters `W₀` are the readings of the relabelled words in the letters `W` is a relabelling
functor (`RelabelFunctor.ofWord`): the map of `f` is `Φ f` between the identified readings. A flat
reading does not see the identification (`FlatCat.read_eqToHom`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Pair SymPlGH.Tensor.Symmetry SymPlGH.Decision.Compile

universe u v u' v'

variable {K : Type u} [Category.{v} K] [MonoidalCategory K] [Preadditive K] [Linear ℂ K]
  [MonoidalPreadditive K] [MonoidalLinear ℂ K]
variable {K' : Type u'} [Category.{v'} K'] [MonoidalCategory K'] [Preadditive K'] [Linear ℂ K']
  [MonoidalPreadditive K'] [MonoidalLinear ℂ K']
variable {dK : MonoidalDagger K} {dK' : MonoidalDagger K'} {L L' : Type} {V : L → K} {W₀ : L → K'}
  {W : L' → K'} {σ : L → L'}

/-- The associator conjugated by identifications of its factors is the associator at the identified
    objects. -/
theorem eqToHom_assoc_conj {A B E A' B' E' : K'} (ha : A = A') (hb : B = B') (he : E = E')
    (p : (A ⊗ B) ⊗ E = (A' ⊗ B') ⊗ E') (q : A ⊗ (B ⊗ E) = A' ⊗ (B' ⊗ E')) :
    eqToHom p.symm ≫ (α_ A B E).hom ≫ eqToHom q = (α_ A' B' E').hom := by
  subst ha hb he; simp

/-- The left unitor conjugated by identifications is the left unitor at the identified object. -/
theorem eqToHom_leftUnitor_conj {A A' : K'} (ha : A = A') (p : 𝟙_ K' ⊗ A = 𝟙_ K' ⊗ A') :
    eqToHom p.symm ≫ (λ_ A).hom ≫ eqToHom ha = (λ_ A').hom := by
  subst ha; simp

/-- The right unitor conjugated by identifications is the right unitor at the identified object. -/
theorem eqToHom_rightUnitor_conj {A A' : K'} (ha : A = A') (p : A ⊗ 𝟙_ K' = A' ⊗ 𝟙_ K') :
    eqToHom p.symm ≫ (ρ_ A).hom ≫ eqToHom ha = (ρ_ A').hom := by
  subst ha; simp

namespace RelabelFunctor

variable (Φ : WordFunctor dK dK' V W₀) (h : ∀ X, real W₀ X = real W (wmap σ X))

/-- **A word functor on relabelled letters** as a relabelling functor. -/
def ofWord : RelabelFunctor dK dK' V W σ where
  map {X Y} :=
    { toFun := fun f => eqToHom (h X).symm ≫ Φ.map f ≫ eqToHom (h Y)
      map_add' := fun f g => by simp only [map_add, Preadditive.add_comp, Preadditive.comp_add]
      map_smul' := fun c f => by
        simp only [map_smul, Linear.smul_comp, Linear.comp_smul, RingHom.id_apply] }
  map_id X := by simp [Φ.map_id]
  map_comp f g := by simp [Φ.map_comp]
  map_adjoint {X Y} f := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Φ.map_adjoint, dK'.adjoint_comp, adjoint_eqToHom,
      Category.assoc]
  map_tensor {X Y X' Y'} f g := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Φ.map_tensor]
    rw [eqToHom_tensor_eq (h X).symm (h X').symm (h (.tensor X X')).symm,
      eqToHom_tensor_eq (h Y) (h Y') (h (.tensor Y Y')), tensorHom_comp_tensorHom,
      tensorHom_comp_tensorHom]
  map_associator X Y Z := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Φ.map_associator]
    exact eqToHom_assoc_conj (h X) (h Y) (h Z) (h (.tensor (.tensor X Y) Z)) (h (.tensor X (.tensor Y Z)))
  map_leftUnitor X := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Φ.map_leftUnitor]
    exact eqToHom_leftUnitor_conj (h X) (h (.tensor .empty X))
  map_rightUnitor X := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Φ.map_rightUnitor]
    exact eqToHom_rightUnitor_conj (h X) (h (.tensor X .empty))

end RelabelFunctor

namespace FlatCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  {d : MonoidalDagger C} (r : FlatCat d)

/-- A flat reading does not see identifications of objects. -/
theorem read_eqToHom {X X' Y Y' : C} (p : X' = X) (q : Y = Y') (f : X ⟶ Y) :
    r.read (eqToHom p ≫ f ≫ eqToHom q) = r.read f := by
  subst p q; simp

end FlatCat

end SymPlGH.Decision.Compile.Bal
