module

public import SymPlGH.Decision.Compile.Bal.Shape
public import SymPlGH.Decision.Spaces.Pair.Relabelling

/-!
# Right-nested words

See Section 43 and Lemma 43.2. Every word is isomorphic to the right-nested word on its leaves
(empty leaves kept) by associators alone (`toNest`). In a category with a flat reading such maps
read as the projection of their letter list (`FlatCat.Triv`), so conjugating a map by them, or by
their images under a relabelling functor, does not change its reading (`read_conj_toNest`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Compile

universe u v u' v'

/-- The leaves of a word, `none` an empty leaf. -/
def leaves {α : Type} : Word α → List (Option α)
  | .empty => [none]
  | .letter a => [some a]
  | .tensor U V => leaves U ++ leaves V

/-- Every word has a nonempty list of leaves. -/
theorem leaves_ne {α : Type} : ∀ W : Word α, leaves W ≠ []
  | .empty => by simp [leaves]
  | .letter _ => by simp [leaves]
  | .tensor U _ => by simp [leaves, leaves_ne U]

/-- The right-nested word on the leaves of a word. -/
abbrev nest {α : Type} (W : Word α) : Word α := rnest (leaves W)

/-- Renaming the letters of a right-nested word is right-nesting the renamed list. -/
theorem rnest_map {α β : Type} (f : α → β) : ∀ l : List (Option α),
    wmap f (rnest l) = rnest (l.map (Option.map f))
  | [] => rfl
  | [x] => by cases x <;> rfl
  | x :: y :: l => by
    rw [List.map_cons, List.map_cons, rnest, rnest, ← List.map_cons, ← rnest_map f (y :: l)]
    cases x <;> rfl

section Iso

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {L : Type} (V : L → C)

/-- The right-nested word on `l₁ ++ l₂` from those on `l₁` and `l₂`. -/
def appN : (l₁ l₂ : List (Option L)) → l₁ ≠ [] → l₂ ≠ [] →
    (real V (rnest l₁) ⊗ real V (rnest l₂) ≅ real V (rnest (l₁ ++ l₂)))
  | [], _, h, _ => absurd rfl h
  | _, [], _, h => absurd rfl h
  | [_], _ :: _, _, _ => Iso.refl _
  | x :: z :: l, y :: m, _, _ =>
    α_ _ _ _ ≪≫ whiskerLeftIso (real V (leafO x)) (appN (z :: l) (y :: m) (by simp) (by simp))

/-- **The associator coherence of a word with the right-nested word on its leaves.** -/
def toNest : (W : Word L) → (real V W ≅ real V (nest W))
  | .empty => Iso.refl _
  | .letter _ => Iso.refl _
  | .tensor U W => tensorIso (toNest U) (toNest W) ≪≫ appN V (leaves U) (leaves W) (leaves_ne U) (leaves_ne W)

end Iso

namespace FlatCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  {d : MonoidalDagger C} (r : FlatCat d)

/-- A map between objects with the same letter list reading as their projection. -/
def Triv {X Y : C} (f : X ⟶ Y) : Prop := r.ol X = r.ol Y ∧ r.read f = r.fP (r.ol X)

variable {r}

/-- Identities are trivial for the flat reading. -/
theorem triv_id (X : C) : r.Triv (𝟙 X) := ⟨rfl, r.read_id X⟩

/-- Trivial maps are closed under composition. -/
theorem triv_comp {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : r.Triv f) (hg : r.Triv g) :
    r.Triv (f ≫ g) := by
  refine ⟨hf.1.trans hg.1, ?_⟩
  rw [r.read_comp, hf.2, hf.1, r.read_id_mul, hg.2]

/-- Trivial maps are closed under tensor products. -/
theorem triv_tensor {X Y X' Y' : C} {f : X ⟶ Y} {g : X' ⟶ Y'} (hf : r.Triv f) (hg : r.Triv g) :
    r.Triv (f ⊗ₘ g) := by
  refine ⟨by rw [r.ol_tensor, r.ol_tensor, hf.1, hg.1], ?_⟩
  have h := r.read_tensor (𝟙 X) (𝟙 X')
  rw [MonoidalCategory.id_tensorHom_id, r.read_id, r.read_id, r.read_id, r.ol_tensor] at h
  rw [r.read_tensor, hf.2, hg.2, r.ol_tensor, ← hf.1, ← hg.1, ← h]

/-- Associators are trivial for the flat reading. -/
theorem triv_assoc (X Y Z : C) : r.Triv (α_ X Y Z).hom := by
  refine ⟨by simp only [r.ol_tensor, List.append_assoc], ?_⟩
  rw [r.read_assoc, r.ol_tensor, r.ol_tensor, List.append_assoc]

/-- The inverse of an isomorphism with trivial forward map is trivial. -/
theorem triv_inv {X Y : C} (e : X ≅ Y) (h : r.Triv e.hom) : r.Triv e.inv := by
  refine ⟨h.1.symm, ?_⟩
  have h1 := r.read_comp e.hom e.inv
  have h2 := r.read_id_mul e.inv
  rw [e.hom_inv_id, r.read_id, h.2] at h1
  have h3 := h.1
  generalize r.ol X = a at h1 h2 h3
  generalize r.ol Y = b at h1 h2 h3 ⊢
  subst h3
  rw [← h2, ← h1]

/-- Identifications between equal objects are trivial. -/
theorem triv_eqToHom {X Y : C} (h : X = Y) : r.Triv (eqToHom h) := by
  subst h; exact triv_id X

/-- **Conjugating by maps reading as projections does not change a reading.** -/
theorem read_conj {X X' Y Y' : C} {a : X' ⟶ X} {b : Y ⟶ Y'} (ha : r.Triv a) (hb : r.Triv b) (f : X ⟶ Y) :
    r.read (a ≫ f ≫ b) = r.read f := by
  rw [r.read_comp, r.read_comp, ha.2, hb.2]
  have h1 := r.read_id_mul f
  have h2 := r.read_mul_id f
  have e1 := ha.1
  have e2 := hb.1
  generalize r.ol X' = a' at e1 ⊢
  generalize r.ol Y' = b' at e2 ⊢
  subst e1 e2
  rw [h2, h1]

end FlatCat

section Relabel

variable {K : Type u} [Category.{v} K] [MonoidalCategory K] [Preadditive K] [Linear ℂ K]
  [MonoidalPreadditive K] [MonoidalLinear ℂ K]
variable {K' : Type u'} [Category.{v'} K'] [MonoidalCategory K'] [Preadditive K'] [Linear ℂ K']
  [MonoidalPreadditive K'] [MonoidalLinear ℂ K']
variable {dK : MonoidalDagger K} {dK' : MonoidalDagger K'} {L L' : Type} {V : L → K} {W : L' → K'}
  {σ : L → L'} (Ψ : RelabelFunctor dK dK' V W σ) (r : FlatCat dK')

/-- The append identification of right-nested words is read trivially. -/
theorem triv_map_appN : ∀ (l₁ l₂ : List (Option L)) (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []),
    r.Triv (Ψ.map (X := .tensor (rnest l₁) (rnest l₂)) (Y := rnest (l₁ ++ l₂)) (appN V l₁ l₂ h₁ h₂).hom)
  | [], _, h, _ => absurd rfl h
  | _ :: _, [], _, h => absurd rfl h
  | [x], y :: m, _, _ => by
    show r.Triv (Ψ.map (𝟙 (real V (rnest (x :: y :: m)))))
    rw [Ψ.map_id]; exact FlatCat.triv_id _
  | x :: z :: l, y :: m, _, _ => by
    have e := Ψ.map_comp (X := .tensor (rnest (x :: z :: l)) (rnest (y :: m)))
      (Y := .tensor (leafO x) (.tensor (rnest (z :: l)) (rnest (y :: m))))
      (Z := rnest (x :: z :: l ++ y :: m))
      (α_ (real V (leafO x)) (real V (rnest (z :: l))) (real V (rnest (y :: m)))).hom
      (𝟙 (real V (leafO x)) ⊗ₘ (appN V (z :: l) (y :: m) (by simp) (by simp)).hom)
    have e2 := Ψ.map_associator (leafO x) (rnest (z :: l)) (rnest (y :: m))
    have e3 := Ψ.map_tensor (X := leafO x) (Y := leafO x) (X' := .tensor (rnest (z :: l)) (rnest (y :: m)))
      (Y' := rnest (z :: l ++ y :: m)) (𝟙 (real V (leafO x))) (appN V (z :: l) (y :: m) (by simp) (by simp)).hom
    have e4 := Ψ.map_id (leafO x)
    have h0 : (appN V (x :: z :: l) (y :: m) (by simp) (by simp)).hom =
        (α_ (real V (leafO x)) (real V (rnest (z :: l))) (real V (rnest (y :: m)))).hom ≫
          (𝟙 (real V (leafO x)) ⊗ₘ (appN V (z :: l) (y :: m) (by simp) (by simp)).hom) := by
      rw [MonoidalCategory.id_tensorHom]; rfl
    rw [h0]
    refine (congrArg r.Triv e).mpr (FlatCat.triv_comp ((congrArg r.Triv e2).mpr (FlatCat.triv_assoc _ _ _)) ?_)
    refine (congrArg r.Triv e3).mpr (FlatCat.triv_tensor ?_ (triv_map_appN (z :: l) (y :: m) (by simp) (by simp)))
    exact (congrArg r.Triv e4).mpr (FlatCat.triv_id _)

/-- The identification of a word with its right-nested form is read trivially. -/
theorem triv_map_toNest : ∀ X : Word L, r.Triv (Ψ.map (X := X) (Y := nest X) (toNest V X).hom)
  | .empty => (congrArg r.Triv (Ψ.map_id .empty)).mpr (FlatCat.triv_id _)
  | .letter a => (congrArg r.Triv (Ψ.map_id (.letter a))).mpr (FlatCat.triv_id _)
  | .tensor U X => by
    have e := Ψ.map_comp (X := .tensor U X) (Y := .tensor (nest U) (nest X)) (Z := nest (.tensor U X))
      ((toNest V U).hom ⊗ₘ (toNest V X).hom) (appN V (leaves U) (leaves X) (leaves_ne U) (leaves_ne X)).hom
    have e2 := Ψ.map_tensor (X := U) (Y := nest U) (X' := X) (Y' := nest X) (toNest V U).hom (toNest V X).hom
    refine (congrArg r.Triv e).mpr (FlatCat.triv_comp ((congrArg r.Triv e2).mpr
      (FlatCat.triv_tensor (triv_map_toNest U) (triv_map_toNest X))) (triv_map_appN Ψ r _ _ _ _))

/-- **Conjugating by the right-nesting coherences does not change the reading of an image.** -/
theorem read_conj_toNest {X Y : Word L} (g : real V X ⟶ real V Y) :
    r.read (Ψ.map (X := nest X) (Y := nest Y) ((toNest V X).inv ≫ g ≫ (toNest V Y).hom)) = r.read (Ψ.map g) := by
  rw [Ψ.map_comp, Ψ.map_comp]
  let e : real W (wmap σ X) ≅ real W (wmap σ (nest X)) :=
    ⟨Ψ.map (toNest V X).hom, Ψ.map (toNest V X).inv,
      by rw [← Ψ.map_comp, Iso.hom_inv_id, Ψ.map_id], by rw [← Ψ.map_comp, Iso.inv_hom_id, Ψ.map_id]⟩
  exact FlatCat.read_conj (FlatCat.triv_inv e (triv_map_toNest Ψ r X)) (triv_map_toNest Ψ r Y) _

end Relabel

end SymPlGH.Decision.Compile.Bal
