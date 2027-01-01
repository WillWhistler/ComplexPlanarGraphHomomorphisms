module

public import SymPlGH.Decision.Compile.Bal.WordRelabel

/-!
# Word functors on relabelled source letters

Lemma 43.6 and Theorem 45.2: a certificate numbers the letters. A strict functor on
words `Φ` in the letters `V'` (indexed by `L'`) gives, for `σ : L → L'` with `V' (σ l) = V l`, a
strict functor on words in the letters `V`, sending a map `f` to `Φ` of `f` between the identified
readings (`wfPrecomp`); its letters are `W' (σ l)`.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Pair SymPlGH.Tensor.Symmetry

universe u v u' v'

variable {K : Type u} [Category.{v} K] [MonoidalCategory K] [Preadditive K] [Linear ℂ K]
  [MonoidalPreadditive K] [MonoidalLinear ℂ K]
variable {K' : Type u'} [Category.{v'} K'] [MonoidalCategory K'] [Preadditive K'] [Linear ℂ K']
  [MonoidalPreadditive K'] [MonoidalLinear ℂ K']
variable {dK : MonoidalDagger K} {dK' : MonoidalDagger K'} {L L' : Type} {V : L → K} {V' : L' → K}
  {W' : L' → K'} {σ : L → L'}

/-- The readings of relabelled words in letters agreeing along `σ`. -/
theorem real_wmap_of (hV : ∀ l, V' (σ l) = V l) : ∀ X : Word L, real V' (wmap σ X) = real V X
  | .empty => rfl
  | .letter l => hV l
  | .tensor X Y => by
    show real V' (wmap σ X) ⊗ real V' (wmap σ Y) = real V X ⊗ real V Y
    rw [real_wmap_of hV X, real_wmap_of hV Y]

/-- The readings of words in composed letters. -/
theorem real_comp_wmap : ∀ X : Word L, real (fun l => W' (σ l)) X = real W' (wmap σ X)
  | .empty => rfl
  | .letter _ => rfl
  | .tensor X Y => by
    show real (fun l => W' (σ l)) X ⊗ real (fun l => W' (σ l)) Y = real W' (wmap σ X) ⊗ real W' (wmap σ Y)
    rw [real_comp_wmap X, real_comp_wmap Y]


variable (Φ : WordFunctor dK dK' V' W') (hV : ∀ l, V' (σ l) = V l)

/-- The map of `Φ` between the identified readings. -/
def wfPmap {X Y : Word L} (f : real V X ⟶ real V Y) :
    real (fun l => W' (σ l)) X ⟶ real (fun l => W' (σ l)) Y :=
  eqToHom (real_comp_wmap X) ≫
    Φ.map (X := wmap σ X) (Y := wmap σ Y) (eqToHom (real_wmap_of hV X) ≫ f ≫ eqToHom (real_wmap_of hV Y).symm) ≫
    eqToHom (real_comp_wmap Y).symm

/-- Conjugating an associator by transports gives the associator. -/
theorem eqToHom_assoc_conj' {C : Type*} [Category C] [MonoidalCategory C] {A B E A' B' E' : C}
    (ha : A = A') (hb : B = B') (he : E = E') (p : (A ⊗ B) ⊗ E = (A' ⊗ B') ⊗ E')
    (q : A ⊗ (B ⊗ E) = A' ⊗ (B' ⊗ E')) :
    eqToHom p ≫ (α_ A' B' E').hom ≫ eqToHom q.symm = (α_ A B E).hom := by
  subst ha hb he; simp

/-- Conjugating a left unitor by transports gives the left unitor. -/
theorem eqToHom_left_conj' {C : Type*} [Category C] [MonoidalCategory C] {A A' : C} (ha : A = A')
    (p : 𝟙_ C ⊗ A = 𝟙_ C ⊗ A') : eqToHom p ≫ (λ_ A').hom ≫ eqToHom ha.symm = (λ_ A).hom := by
  subst ha; simp

/-- Conjugating a right unitor by transports gives the right unitor. -/
theorem eqToHom_right_conj' {C : Type*} [Category C] [MonoidalCategory C] {A A' : C} (ha : A = A')
    (p : A ⊗ 𝟙_ C = A' ⊗ 𝟙_ C) : eqToHom p ≫ (ρ_ A').hom ≫ eqToHom ha.symm = (ρ_ A).hom := by
  subst ha; simp

/-- **A word functor on relabelled source letters.** -/
def wfPrecomp : WordFunctor dK dK' V (fun l => W' (σ l)) where
  map {X Y} :=
    { toFun := fun f => wfPmap Φ hV f
      map_add' := fun f g => by
        simp only [wfPmap, Preadditive.add_comp, Preadditive.comp_add, map_add]
      map_smul' := fun c f => by
        simp only [wfPmap, Linear.smul_comp, Linear.comp_smul, map_smul, RingHom.id_apply] }
  injective {X Y} f g h := by
    have h1 : Φ.map (X := wmap σ X) (Y := wmap σ Y)
        (eqToHom (real_wmap_of hV X) ≫ f ≫ eqToHom (real_wmap_of hV Y).symm) =
        Φ.map (eqToHom (real_wmap_of hV X) ≫ g ≫ eqToHom (real_wmap_of hV Y).symm) := by
      have := congrArg (fun k => eqToHom (real_comp_wmap X).symm ≫ k ≫ eqToHom (real_comp_wmap Y)) h
      simpa [wfPmap] using this
    have h2 := Φ.injective h1
    have := congrArg (fun k => eqToHom (real_wmap_of hV X).symm ≫ k ≫ eqToHom (real_wmap_of hV Y)) h2
    simpa using this
  map_id X := by
    simp [wfPmap, Φ.map_id]
  map_comp {X Y Z} f g := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, wfPmap]
    have e : eqToHom (real_wmap_of hV X) ≫ (f ≫ g) ≫ eqToHom (real_wmap_of hV Z).symm =
        (eqToHom (real_wmap_of hV X) ≫ f ≫ eqToHom (real_wmap_of hV Y).symm) ≫
          (eqToHom (real_wmap_of hV Y) ≫ g ≫ eqToHom (real_wmap_of hV Z).symm) := by simp
    rw [e, Φ.map_comp]
    simp
  map_adjoint {X Y} f := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, wfPmap]
    rw [dK'.adjoint_comp, dK'.adjoint_comp, adjoint_eqToHom, adjoint_eqToHom, ← Φ.map_adjoint,
      dK.adjoint_comp, dK.adjoint_comp, adjoint_eqToHom, adjoint_eqToHom]
    simp only [Category.assoc]
  map_tensor {X Y X' Y'} f g := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, wfPmap]
    rw [eqToHom_tensor_eq (real_wmap_of hV X) (real_wmap_of hV X') (real_wmap_of hV (.tensor X X')),
      eqToHom_tensor_eq (real_wmap_of hV Y).symm (real_wmap_of hV Y').symm
        (real_wmap_of hV (.tensor Y Y')).symm, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      Φ.map_tensor,
      eqToHom_tensor_eq (real_comp_wmap X) (real_comp_wmap X') (real_comp_wmap (.tensor X X')),
      eqToHom_tensor_eq (real_comp_wmap Y).symm (real_comp_wmap Y').symm (real_comp_wmap (.tensor Y Y')).symm,
      tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
  map_associator X Y Z := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, wfPmap]
    rw [eqToHom_assoc_conj' (real_wmap_of hV X) (real_wmap_of hV Y) (real_wmap_of hV Z)
        (real_wmap_of hV (.tensor (.tensor X Y) Z)) (real_wmap_of hV (.tensor X (.tensor Y Z))),
      Φ.map_associator]
    exact eqToHom_assoc_conj' (real_comp_wmap X) (real_comp_wmap Y) (real_comp_wmap Z)
      (real_comp_wmap (.tensor (.tensor X Y) Z)) (real_comp_wmap (.tensor X (.tensor Y Z)))
  map_leftUnitor X := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, wfPmap]
    rw [eqToHom_left_conj' (real_wmap_of hV X) (real_wmap_of hV (.tensor .empty X)), Φ.map_leftUnitor]
    exact eqToHom_left_conj' (real_comp_wmap X) (real_comp_wmap (.tensor .empty X))
  map_rightUnitor X := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, wfPmap]
    rw [eqToHom_right_conj' (real_wmap_of hV X) (real_wmap_of hV (.tensor X .empty)), Φ.map_rightUnitor]
    exact eqToHom_right_conj' (real_comp_wmap X) (real_comp_wmap (.tensor X .empty))

/-- The precomposed word functor acts on maps by `wfPmap`. -/
theorem wfPrecomp_map {X Y : Word L} (f : real V X ⟶ real V Y) : (wfPrecomp Φ hV).map f = wfPmap Φ hV f := rfl

end SymPlGH.Decision.Compile.Bal
