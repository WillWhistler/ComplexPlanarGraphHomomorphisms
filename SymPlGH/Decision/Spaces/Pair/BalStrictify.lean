module

public import SymPlGH.Decision.Spaces.Pair.BalOrdinary

/-!
# Strictifying a realization of words in bimodules

Section 43 (the balanced product is used, suppressing its unitary identifications). A
`BimWordRealization` reads the maps between words of a monoidal dagger category as maps of
bimodules over the reference, monoidal up to unitary tensorators `μ` and a unitary unit
comparison `ε`. Conjugating by the composite tensorators `τ_X : obj X ≅ (real W X).bo` turns it
into a strict functor on words into the balanced word category on the letters `obj (.letter a)`
(`BimWordRealization.strictify`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory
open SymPlGH.CompactOpening SymPlGH.Decision.Spaces.Words
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat

universe u v

section Coherence

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Conjugating by isomorphisms around the associator gives the associator. -/
theorem bal_strict_assoc {X Y Z X' Y' Z' P Q R S : C} (a : X ≅ X') (b : Y ≅ Y') (c : Z ≅ Z')
    (m1 : X ⊗ Y ≅ P) (m2 : P ⊗ Z ≅ Q) (n1 : Y ⊗ Z ≅ R) (n2 : X ⊗ R ≅ S) :
    (((a.inv ⊗ₘ b.inv) ≫ m1.hom) ⊗ₘ c.inv) ≫ m2.hom ≫ m2.inv ≫ (m1.inv ▷ Z) ≫
        (α_ X Y Z).hom ≫ (X ◁ n1.hom) ≫ n2.hom ≫ n2.inv ≫ (a.hom ⊗ₘ (n1.inv ≫ (b.hom ⊗ₘ c.hom))) =
      (α_ X' Y' Z').hom := by
  simp only [Iso.hom_inv_id_assoc, ← MonoidalCategory.tensorHom_id, ← MonoidalCategory.id_tensorHom,
    tensorHom_comp_tensorHom_assoc,
    Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp, associator_naturality_assoc,
    tensorHom_comp_tensorHom, Iso.inv_hom_id, id_tensorHom_id]

/-- Conjugating by isomorphisms around the left unitor gives the left unitor. -/
theorem bal_strict_left {X X' E U : C} (t : X ≅ X') (e : 𝟙_ C ≅ E) (m : E ⊗ X ≅ U) :
    ((e.hom ⊗ₘ t.inv) ≫ m.hom) ≫ m.inv ≫ (e.inv ▷ X) ≫ (λ_ X).hom ≫ t.hom = (λ_ X').hom := by
  simp only [Category.assoc, Iso.hom_inv_id_assoc, ← MonoidalCategory.tensorHom_id,
    tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id, Category.comp_id, MonoidalCategory.id_tensorHom,
    id_whiskerLeft]
  simp

/-- Conjugating by isomorphisms around the right unitor gives the right unitor. -/
theorem bal_strict_right {X X' E U : C} (t : X ≅ X') (e : 𝟙_ C ≅ E) (m : X ⊗ E ≅ U) :
    ((t.inv ⊗ₘ e.hom) ≫ m.hom) ≫ m.inv ≫ (X ◁ e.inv) ≫ (ρ_ X).hom ≫ t.hom = (ρ_ X').hom := by
  simp only [Category.assoc, Iso.hom_inv_id_assoc, ← MonoidalCategory.id_tensorHom,
    tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id, Category.comp_id, MonoidalCategory.tensorHom_id,
    whiskerRight_id]
  simp

end Coherence

variable {K' : Type u} [Category.{v} K'] [MonoidalCategory K'] [Preadditive K'] [Linear ℂ K']
variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K]

/-- **A realization of words in bimodules over the reference**, monoidal up to unitary
tensorators `μ` and a unitary comparison `ε` of the units. -/
structure BimWordRealization (dK : MonoidalDagger K') (F : RefFrobenius K) {L : Type}
    (V : L → K') where
  obj : Word L → BimCat F
  map : ∀ {X Y : Word L}, (real V X ⟶ real V Y) →ₗ[ℂ] (obj X ⟶ obj Y)
  injective : ∀ {X Y : Word L}, Function.Injective (map (X := X) (Y := Y))
  map_id : ∀ X : Word L, map (𝟙 (real V X)) = 𝟙 (obj X)
  map_comp : ∀ {X Y Z : Word L} (f : real V X ⟶ real V Y) (g : real V Y ⟶ real V Z),
    map (f ≫ g) = map f ≫ map g
  map_adjoint : ∀ {X Y : Word L} (f : real V X ⟶ real V Y), map (dK.adjoint f) = adj (map f)
  μ : ∀ X Y : Word L, obj X ⊗ obj Y ≅ obj (.tensor X Y)
  μ_unitary : ∀ X Y : Word L, adj (μ X Y).hom = (μ X Y).inv
  ε : 𝟙_ (BimCat F) ≅ obj .empty
  ε_unitary : adj ε.hom = ε.inv
  map_tensor : ∀ {X Y X' Y' : Word L} (f : real V X ⟶ real V Y) (g : real V X' ⟶ real V Y'),
    map (X := .tensor X X') (Y := .tensor Y Y') (f ⊗ₘ g) =
      (μ X X').inv ≫ (map f ⊗ₘ map g) ≫ (μ Y Y').hom
  map_associator : ∀ X Y Z : Word L,
    map (X := .tensor (.tensor X Y) Z) (Y := .tensor X (.tensor Y Z))
        (α_ (real V X) (real V Y) (real V Z)).hom =
      (μ (.tensor X Y) Z).inv ≫ ((μ X Y).inv ▷ obj Z) ≫ (α_ (obj X) (obj Y) (obj Z)).hom ≫
        (obj X ◁ (μ Y Z).hom) ≫ (μ X (.tensor Y Z)).hom
  map_leftUnitor : ∀ X : Word L,
    map (X := .tensor .empty X) (Y := X) (λ_ (real V X)).hom =
      (μ .empty X).inv ≫ (ε.inv ▷ obj X) ≫ (λ_ (obj X)).hom
  map_rightUnitor : ∀ X : Word L,
    map (X := .tensor X .empty) (Y := X) (ρ_ (real V X)).hom =
      (μ X .empty).inv ≫ (obj X ◁ ε.inv) ≫ (ρ_ (obj X)).hom

namespace BimWordRealization

variable {F : RefFrobenius K} {dK : MonoidalDagger K'} {L : Type} {V : L → K'}
variable (R : BimWordRealization dK F V)

/-- The letters of the strictification. -/
abbrev letters (a : L) : BimCat F := R.obj (.letter a)

/-- The letter `a` as a word of the balanced word category. -/
abbrev letterObj (a : L) : BalObj R.letters := ⟨.letter a⟩

/-- **The composite tensorator** of a word. -/
def tau : ∀ X : Word L, R.obj X ≅ (real R.letterObj X).bo
  | .empty => R.ε.symm
  | .letter _ => Iso.refl _
  | .tensor X Y => (R.μ X Y).symm ≪≫ tensorIso (tau X) (tau Y)

/-- The adjoint of a tensor of bimodule maps is the tensor of the adjoints. -/
theorem adj_tensorHom {M M' N N' : BimCat F} (f : M ⟶ M') (g : N ⟶ N') :
    adj (f ⊗ₘ g) = adj f ⊗ₘ adj g :=
  BimHom.ext (tmat_conjTranspose (mat f) (mat g))

/-- The adjoint of a composite is the composite of the adjoints in reverse order. -/
theorem adj_comp {M N P : BimCat F} (f : M ⟶ N) (g : N ⟶ P) : adj (f ≫ g) = adj g ≫ adj f :=
  BimHom.ext (Matrix.conjTranspose_mul _ _)

/-- The adjoint is an involution. -/
theorem adj_adj {M N : BimCat F} (f : M ⟶ N) : adj (adj f) = f :=
  BimHom.ext (Matrix.conjTranspose_conjTranspose _)

/-- The strictifying identification of every word is unitary. -/
theorem tau_unitary : ∀ X : Word L, adj (R.tau X).hom = (R.tau X).inv
  | .empty => by
    change adj R.ε.inv = R.ε.hom
    rw [← R.ε_unitary, adj_adj]
  | .letter _ => BimHom.ext (Matrix.conjTranspose_one)
  | .tensor X Y => by
    change adj ((R.μ X Y).inv ≫ ((R.tau X).hom ⊗ₘ (R.tau Y).hom)) =
      ((R.tau X).inv ⊗ₘ (R.tau Y).inv) ≫ (R.μ X Y).hom
    rw [adj_comp, adj_tensorHom, tau_unitary X, tau_unitary Y, ← R.μ_unitary, adj_adj]

/-- The adjoint of the inverse comparison is the comparison. -/
theorem tau_unitary' (X : Word L) : adj (R.tau X).inv = (R.tau X).hom := by
  rw [← R.tau_unitary, adj_adj]

/-- The strict map: conjugation by the composite tensorators. -/
def bsmap {X Y : Word L} (f : real V X ⟶ real V Y) :
    (real R.letterObj X).bo ⟶ (real R.letterObj Y).bo :=
  (R.tau X).inv ≫ R.map f ≫ (R.tau Y).hom

/-- The realization of a map is its strict realization between the comparisons. -/
theorem map_eq_bsmap {X Y : Word L} (f : real V X ⟶ real V Y) :
    R.map f = (R.tau X).hom ≫ R.bsmap f ≫ (R.tau Y).inv := by
  simp [bsmap]

/-- The strict realization of maps is injective. -/
theorem bsmap_injective {X Y : Word L} : Function.Injective (R.bsmap (X := X) (Y := Y)) := by
  intro f g h
  apply R.injective
  rw [R.map_eq_bsmap f, R.map_eq_bsmap g, h]

/-- **The strictification of a realization of words in bimodules**: a strict functor on words
into the balanced word category on the letters `obj (.letter a)`. -/
def strictify : WordFunctor dK (BalObj.monoidalDagger R.letters) V R.letterObj where
  map {X Y} :=
    { toFun := fun f => R.bsmap f
      map_add' := fun f g => by
        change R.bsmap (f + g) = R.bsmap f + R.bsmap g
        simp only [bsmap, map_add, Preadditive.add_comp, Preadditive.comp_add]
      map_smul' := fun c f => by
        change R.bsmap (c • f) = c • R.bsmap f
        simp only [bsmap, map_smul, Linear.smul_comp, Linear.comp_smul] }
  injective := @fun _ _ => R.bsmap_injective
  map_id X := by
    change R.bsmap (𝟙 _) = 𝟙 (real R.letterObj X).bo
    simp [bsmap, R.map_id]
  map_comp f g := by
    change R.bsmap (f ≫ g) = R.bsmap f ≫ R.bsmap g
    simp [bsmap, R.map_comp]
  map_adjoint f := by
    change R.bsmap (dK.adjoint f) = adj (R.bsmap f)
    simp only [bsmap, R.map_adjoint, adj_comp, R.tau_unitary, R.tau_unitary', Category.assoc]
  map_tensor {X Y X' Y'} f g := by
    change R.bsmap (X := .tensor X X') (Y := .tensor Y Y') (f ⊗ₘ g) = R.bsmap f ⊗ₘ R.bsmap g
    simp only [bsmap, tau, Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Iso.symm_hom, tensorIso_inv,
      tensorIso_hom, R.map_tensor, Category.assoc, Iso.hom_inv_id_assoc, tensorHom_comp_tensorHom]
  map_associator X Y Z := by
    change R.bsmap (X := (X.tensor Y).tensor Z) (Y := X.tensor (Y.tensor Z))
        (α_ (real V X) (real V Y) (real V Z)).hom =
      (α_ (real R.letterObj X).bo (real R.letterObj Y).bo (real R.letterObj Z).bo).hom
    simp only [bsmap, tau, Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Iso.symm_hom, tensorIso_inv,
      tensorIso_hom, R.map_associator, Category.assoc]
    exact bal_strict_assoc (R.tau X) (R.tau Y) (R.tau Z) (R.μ X Y) (R.μ (.tensor X Y) Z)
      (R.μ Y Z) (R.μ X (.tensor Y Z))
  map_leftUnitor X := by
    change R.bsmap (X := .tensor .empty X) (Y := X) (λ_ (real V X)).hom =
      (λ_ (real R.letterObj X).bo).hom
    simp only [bsmap, tau, Iso.trans_inv, Iso.symm_inv, tensorIso_inv, R.map_leftUnitor,
      Category.assoc]
    simpa only [Category.assoc] using bal_strict_left (R.tau X) R.ε (R.μ .empty X)
  map_rightUnitor X := by
    change R.bsmap (X := .tensor X .empty) (Y := X) (ρ_ (real V X)).hom =
      (ρ_ (real R.letterObj X).bo).hom
    simp only [bsmap, tau, Iso.trans_inv, Iso.symm_inv, tensorIso_inv, R.map_rightUnitor,
      Category.assoc]
    simpa only [Category.assoc] using bal_strict_right (R.tau X) R.ε (R.μ X .empty)

end BimWordRealization

end SymPlGH.Decision.Spaces.Pair
