module

public import SymPlGH.Decision.Spaces.Graded.Strand

/-!
# Admissible maps at a string

Section 44, the allowed maps and their closure. A map `f : A w → B w` between a `T`-object
followed by a string `w` of grading letters and another `T`-object followed by the same string is bent along the
string by the nested cup `c_w` (`bend`: `(f 1_{w̄}) (1_A c_w) : A → B F_w(1)`), and it is **admissible** when the
bent map belongs to `T` (`Admissible`). Only the string is bent; the `T`-objects keep their presentations, so no
duals of `T`-objects are needed.

Proved here: bending is natural for maps of `T` before and after (`bend_pre`, `bend_post`) and linear; with the
nested cup `c_w : 1 → w w̄` and evaluation `w̄ w → 1` built from the letters (`cV`, `evV`) the snakes hold for
strings (`snake_v`, `snake_v'`), `F_w(1) ≅ w w̄` carries the nested cup and comparison to these (`cupW_isoF`,
`muW_isoF`), and bending is `(f 1_{w̄})(1_A c_w)` (`bend_isoF`). By the snake through a map
(`snake_through`, `snake_through'`) the bent composite is the contraction of the bent maps at the join
(`bend_comp`) and the bent adjoint is the bent map's adjoint with the inserted cup (`bendV_adjoint`).
Hence admissible maps contain the identities and are closed under linear combinations, composition, adjoints
and composition with maps of `T` (`Admissible.id`, `comp`, `adjoint`, `add`, `smul`, `pre`, `post`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Graded

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

variable {κ Λ : Type} {R : κ → C} {D : Λ → C}
  {G : ∀ X Y : Word (Λ ⊕ κ), Set (real (gl R D) X ⟶ real (gl R D) Y)}

open PObj Grading

/-- The product of the letters of a string. -/
@[reducible] def strV : List (GLet (d := d) G) → C
  | [] => 𝟙_ C
  | a :: w => a.g.s ⊗ strV w

/-- **Bending along the string** (the admissibility test): `(f 1_{w̄})(1_A c_w) : A → B F_w(1)`. -/
def bend : (w : List (GLet (d := d) G)) → {A B : C} → (A ⊗ strV w ⟶ B ⊗ strV w) → (A ⟶ B ⊗ (strP w).X)
  | [], _, _, f => (ρ_ _).inv ≫ f
  | a :: w, A, B, f =>
    (ρ_ A).inv ≫ A ◁ a.cupR ≫ (α_ A a.g.s a.g.sb).inv ≫
      bend w ((α_ A a.g.s (strV w)).hom ≫ f ≫ (α_ B a.g.s (strV w)).inv) ▷ a.g.sb ≫
        (α_ B a.g.s (strP w).X).hom ▷ a.g.sb ≫ (α_ B (a.g.s ⊗ (strP w).X) a.g.sb).hom ≫
          B ◁ (α_ a.g.s (strP w).X a.g.sb).hom

/-- Bending commutes with precomposition. -/
theorem bend_pre : ∀ (w : List (GLet (d := d) G)) {A A' B : C} (h : A' ⟶ A)
    (f : A ⊗ strV w ⟶ B ⊗ strV w), bend w (h ▷ strV w ≫ f) = h ≫ bend w f
  | [], A, A', B, h, f => by
    simp only [bend, strV]
    exact (rightUnitor_inv_naturality_assoc h f).symm
  | a :: w, A, A', B, h, f => by
    have e : (α_ A' a.g.s (strV w)).hom ≫ (h ▷ strV (a :: w) ≫ f) ≫ (α_ B a.g.s (strV w)).inv =
        (h ▷ a.g.s) ▷ strV w ≫ ((α_ A a.g.s (strV w)).hom ≫ f ≫ (α_ B a.g.s (strV w)).inv) := by
      simp only [Category.assoc, ← associator_naturality_left_assoc]
    simp only [bend]
    rw [e, bend_pre w, comp_whiskerRight]
    simp only [Category.assoc, associator_inv_naturality_left_assoc, ← whisker_exchange_assoc,
      rightUnitor_inv_naturality_assoc]

/-- Bending commutes with postcomposition. -/
theorem bend_post : ∀ (w : List (GLet (d := d) G)) {A B B' : C} (f : A ⊗ strV w ⟶ B ⊗ strV w)
    (k : B ⟶ B'), bend w (f ≫ k ▷ strV w) = bend w f ≫ k ▷ (strP w).X
  | [], A, B, B', f, k => by simp only [bend]; exact (Category.assoc _ _ _).symm
  | a :: w, A, B, B', f, k => by
    have e : (α_ A a.g.s (strV w)).hom ≫ (f ≫ k ▷ strV (a :: w)) ≫ (α_ B' a.g.s (strV w)).inv =
        ((α_ A a.g.s (strV w)).hom ≫ f ≫ (α_ B a.g.s (strV w)).inv) ≫ (k ▷ a.g.s) ▷ strV w := by
      simp only [Category.assoc, associator_inv_naturality_left]
    simp only [bend]
    rw [e, bend_post w, comp_whiskerRight]
    simp only [Category.assoc]
    congr 4
    monoidal

/-- The conjugate of a string, in reverse order. -/
@[reducible] def strVb : List (GLet (d := d) G) → C
  | [] => 𝟙_ C
  | a :: w => strVb w ⊗ a.g.sb

/-- The nested cup of a string `1 → w w̄`. -/
def cV : (w : List (GLet (d := d) G)) → 𝟙_ C ⟶ strV w ⊗ strVb w
  | [] => (λ_ (𝟙_ C)).inv
  | a :: w => a.cupR ≫ a.g.s ◁ ((λ_ a.g.sb).inv ≫ cV w ▷ a.g.sb) ≫ a.g.s ◁ (α_ _ _ _).hom ≫
      (α_ a.g.s (strV w) (strVb w ⊗ a.g.sb)).inv

/-- The nested evaluation of a string `w̄ w → 1`. -/
def evV : (w : List (GLet (d := d) G)) → strVb w ⊗ strV w ⟶ 𝟙_ C
  | [] => (λ_ (𝟙_ C)).hom
  | a :: w => (α_ _ _ _).hom ≫ strVb w ◁ ((α_ _ _ _).inv ≫ d.adjoint a.g.cup ▷ strV w ≫ (λ_ _).hom) ≫
      evV w

/-- The cup and cap of a string satisfy the snake identity. -/
theorem snake_v : ∀ w : List (GLet (d := d) G),
    (λ_ (strV w)).inv ≫ cV w ▷ strV w ≫ (α_ _ _ _).hom ≫ strV w ◁ evV w ≫ (ρ_ (strV w)).hom = 𝟙 _
  | [] => by simp only [cV, evV, strV]; monoidal
  | a :: w => by
    have ih := snake_v w
    have sn := a.snake
    have h1 : (λ_ (strV (a :: w))).inv ≫ cV (a :: w) ▷ strV (a :: w) ≫ (α_ _ _ _).hom ≫
        strV (a :: w) ◁ evV (a :: w) ≫ (ρ_ (strV (a :: w))).hom =
        𝟙 _ ⊗≫ a.cupR ▷ (a.g.s ⊗ strV w) ⊗≫
          ((a.g.s ◁ cV w) ▷ (a.g.sb ⊗ (a.g.s ⊗ strV w)) ≫
            (a.g.s ⊗ (strV w ⊗ strVb w)) ◁ ((α_ _ _ _).inv ≫ d.adjoint a.g.cup ▷ strV w ≫
              (λ_ (strV w)).hom)) ⊗≫
          (a.g.s ⊗ strV w) ◁ evV w ⊗≫ 𝟙 _ := by
      simp only [cV, evV]; monoidal
    rw [h1, ← whisker_exchange]
    have h2 : 𝟙 _ ⊗≫ a.cupR ▷ (a.g.s ⊗ strV w) ⊗≫
          ((a.g.s ⊗ 𝟙_ C) ◁ ((α_ _ _ _).inv ≫ d.adjoint a.g.cup ▷ strV w ≫ (λ_ (strV w)).hom) ≫
            (a.g.s ◁ cV w) ▷ strV w) ⊗≫
          (a.g.s ⊗ strV w) ◁ evV w ⊗≫ 𝟙 _ =
        (((λ_ a.g.s).inv ≫ a.cupR ▷ a.g.s ≫ (α_ _ _ _).hom ≫ a.g.s ◁ d.adjoint a.g.cup ≫
          (ρ_ a.g.s).hom) ▷ strV w) ⊗≫
        a.g.s ◁ ((λ_ (strV w)).inv ≫ cV w ▷ strV w ≫ (α_ _ _ _).hom ≫ strV w ◁ evV w ≫
          (ρ_ (strV w)).hom) := by
      monoidal
    rw [h2, sn, ih]
    monoidal

/-- The nested wrap of the unit is the string followed by its conjugate: the comparison map. -/
def isoF : (w : List (GLet (d := d) G)) → (strP w).X ⟶ strV w ⊗ strVb w
  | [] => (λ_ (𝟙_ C)).inv
  | a :: w => a.g.s ◁ (isoF w ▷ a.g.sb) ≫ a.g.s ◁ (α_ _ _ _).hom ≫
      (α_ a.g.s (strV w) (strVb w ⊗ a.g.sb)).inv

/-- The inverse comparison. -/
def isoFi : (w : List (GLet (d := d) G)) → strV w ⊗ strVb w ⟶ (strP w).X
  | [] => (λ_ (𝟙_ C)).hom
  | a :: w => (α_ a.g.s (strV w) (strVb w ⊗ a.g.sb)).hom ≫ a.g.s ◁ (α_ _ _ _).inv ≫
      a.g.s ◁ (isoFi w ▷ a.g.sb)

/-- The identification of a string presentation followed by its inverse is the identity. -/
theorem isoF_isoFi : ∀ w : List (GLet (d := d) G), isoF w ≫ isoFi w = 𝟙 _
  | [] => by simp [isoF, isoFi]
  | a :: w => by
    simp only [isoF, isoFi, Category.assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc,
      Iso.hom_inv_id_assoc, ← whiskerLeft_comp, ← comp_whiskerRight, isoF_isoFi w]
    simp

/-- The cup of a string followed by the identification is the string cup. -/
theorem cupW_isoF : ∀ w : List (GLet (d := d) G), cupW w ≫ isoF w = cV w
  | [] => by simp [cupW, isoF, cV]
  | a :: w => by
    simp only [cupW, isoF, cV, Category.assoc, Fm]
    rw [← whiskerLeft_comp_assoc (a.g.s) (cupW w ▷ a.g.sb), ← comp_whiskerRight, cupW_isoF w]
    simp only [whiskerLeft_comp, Category.assoc]

/-- The contraction of the middle pair of `(w w̄)(w w̄)`. -/
def contrV (w : List (GLet (d := d) G)) : (strV w ⊗ strVb w) ⊗ (strV w ⊗ strVb w) ⟶ strV w ⊗ strVb w :=
  (α_ _ _ _).hom ≫ strV w ◁ ((α_ _ _ _).inv ≫ evV w ▷ strVb w ≫ (λ_ _).hom)

/-- The contraction of a string followed by the identification is the contraction of the
    identifications. -/
theorem muW_isoF : ∀ w : List (GLet (d := d) G),
    muW w ≫ isoF w = (isoF w ⊗ₘ isoF w) ≫ contrV w
  | [] => by simp only [muW, isoF, contrV, evV, strV, strVb]; monoidal
  | a :: w => by
    have ih := muW_isoF w
    have e1 : muW (a :: w) ≫ isoF (a :: w) = a.g.mu _ _ ≫
        a.g.Fm ((isoF w ⊗ₘ isoF w) ≫ contrV w) ≫ a.g.s ◁ (α_ _ _ _).hom ≫
          (α_ a.g.s (strV w) (strVb w ⊗ a.g.sb)).inv := by
      simp only [muW, isoF, Category.assoc]
      rw [← ih]
      simp only [Fm, comp_whiskerRight, whiskerLeft_comp, Category.assoc]
    rw [e1, Fm_comp, Category.assoc, ← Category.assoc (a.g.mu _ _) (a.g.Fm (isoF w ⊗ₘ isoF w)),
      a.g.mu_nat]
    simp only [isoF, Category.assoc, Fm]
    unfold Grading.mu Grading.kap contrV
    simp only [evV]
    monoidal

/-- **Bending in terms of the string and its conjugate**: `bend f = (f 1_{w̄})(1_A c_w)` after the comparison
`F_w(1) ≅ w w̄`. -/
theorem bend_isoF : ∀ (w : List (GLet (d := d) G)) {A B : C} (f : A ⊗ strV w ⟶ B ⊗ strV w),
    bend w f ≫ B ◁ isoF w =
      (ρ_ A).inv ≫ A ◁ cV w ≫ (α_ A (strV w) (strVb w)).inv ≫ f ▷ strVb w ≫ (α_ B _ _).hom
  | [], A, B, f => by simp only [bend, isoF, cV, strV, strVb]; monoidal
  | a :: w, A, B, f => by
    have step : bend (a :: w) f ≫ B ◁ isoF (a :: w) = 𝟙 _ ⊗≫ A ◁ a.cupR ⊗≫
        ((bend w ((α_ A a.g.s (strV w)).hom ≫ f ≫ (α_ B a.g.s (strV w)).inv) ≫
          (B ⊗ a.g.s) ◁ isoF w) ▷ a.g.sb) ⊗≫ 𝟙 _ := by
      simp only [bend, isoF]; monoidal
    first | rw [step, bend_isoF w] | (rw [step]; dsimp only; rw [bend_isoF w])
    simp only [cV]
    monoidal

/-- **The snake through a map** (Section 44, composition of bent maps): for a duality `(c, ev)` on `V` and
`k : B V → Y`, inserting `c` after `B`, applying `k` and contracting the new conjugate with an old `V` gives
`k` on the old `V`. -/
theorem snake_through {V Vb B Y Q : C} (c : 𝟙_ C ⟶ V ⊗ Vb) (ev : Vb ⊗ V ⟶ 𝟙_ C)
    (sn : (λ_ V).inv ≫ c ▷ V ≫ (α_ _ _ _).hom ≫ V ◁ ev ≫ (ρ_ V).hom = 𝟙 V) (k : B ⊗ V ⟶ Y) :
    ((ρ_ B).inv ≫ B ◁ c ≫ (α_ B V Vb).inv ≫ k ▷ Vb) ▷ (V ⊗ Q) ≫ (α_ Y Vb (V ⊗ Q)).hom ≫
        Y ◁ ((α_ Vb V Q).inv ≫ ev ▷ Q ≫ (λ_ Q).hom) = (α_ B V Q).inv ≫ k ▷ Q := by
  have h1 : ((ρ_ B).inv ≫ B ◁ c ≫ (α_ B V Vb).inv ≫ k ▷ Vb) ▷ (V ⊗ Q) ≫ (α_ Y Vb (V ⊗ Q)).hom ≫
        Y ◁ ((α_ Vb V Q).inv ≫ ev ▷ Q ≫ (λ_ Q).hom) =
      (((ρ_ B).inv ≫ B ◁ c ≫ (α_ B V Vb).inv) ▷ (V ⊗ Q) ≫ (α_ (B ⊗ V) Vb (V ⊗ Q)).hom ≫
        (B ⊗ V) ◁ ((α_ Vb V Q).inv ≫ ev ▷ Q ≫ (λ_ Q).hom)) ≫ k ▷ Q := by
    simp only [comp_whiskerRight, Category.assoc, associator_naturality_left_assoc]
    rw [← whisker_exchange]
  have h2 : ((ρ_ B).inv ≫ B ◁ c ≫ (α_ B V Vb).inv) ▷ (V ⊗ Q) ≫ (α_ (B ⊗ V) Vb (V ⊗ Q)).hom ≫
        (B ⊗ V) ◁ ((α_ Vb V Q).inv ≫ ev ▷ Q ≫ (λ_ Q).hom) =
      𝟙 _ ⊗≫ B ◁ (((λ_ V).inv ≫ c ▷ V ≫ (α_ _ _ _).hom ≫ V ◁ ev ≫ (ρ_ V).hom) ▷ Q) ⊗≫ 𝟙 _ := by
    monoidal
  rw [h1, h2, sn]
  monoidal

/-- **Composition of bent maps** (Section 44: contracting `[g][f]` at the join gives `[gf]` by the snake). -/
theorem bend_comp (w : List (GLet (d := d) G)) {A B E : C} (f : A ⊗ strV w ⟶ B ⊗ strV w)
    (g : B ⊗ strV w ⟶ E ⊗ strV w) :
    bend w (f ≫ g) = bend w f ≫ bend w g ▷ (strP w).X ≫ (α_ E _ _).hom ≫ E ◁ muW w := by
  suffices h : bend w (f ≫ g) ≫ E ◁ isoF w =
      (bend w f ≫ bend w g ▷ (strP w).X ≫ (α_ E _ _).hom ≫ E ◁ muW w) ≫ E ◁ isoF w by
    have := congrArg (· ≫ E ◁ isoFi w) h
    simpa only [Category.assoc, ← whiskerLeft_comp, isoF_isoFi, whiskerLeft_id, Category.comp_id]
      using this
  have ex : bend w g ▷ (strP w).X ≫ (α_ E _ _).hom ≫ E ◁ ((isoF w ⊗ₘ isoF w) ≫ contrV w) =
      B ◁ isoF w ≫ (bend w g ≫ E ◁ isoF w) ▷ (strV w ⊗ strVb w) ≫ (α_ _ _ _).hom ≫ E ◁ contrV w := by
    rw [tensorHom_def']
    simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    rw [← associator_naturality_right_assoc, ← whisker_exchange_assoc]
    monoidal
  rw [bend_isoF, Category.assoc, Category.assoc, Category.assoc, ← whiskerLeft_comp, muW_isoF, ex,
    ← Category.assoc (bend w f), bend_isoF, bend_isoF w g]
  have S := snake_through (Q := strVb w) (cV w) (evV w) (snake_v w) g
  have hR : ((ρ_ A).inv ≫ A ◁ cV w ≫ (α_ A (strV w) (strVb w)).inv ≫ f ▷ strVb w ≫ (α_ B _ _).hom) ≫
      ((ρ_ B).inv ≫ B ◁ cV w ≫ (α_ B (strV w) (strVb w)).inv ≫ g ▷ strVb w ≫ (α_ E _ _).hom) ▷
        (strV w ⊗ strVb w) ≫ (α_ _ _ _).hom ≫ E ◁ contrV w =
      𝟙 _ ⊗≫ A ◁ cV w ⊗≫ f ▷ strVb w ⊗≫
        (((ρ_ B).inv ≫ B ◁ cV w ≫ (α_ B (strV w) (strVb w)).inv ≫ g ▷ strVb w) ▷ (strV w ⊗ strVb w) ≫
          (α_ (E ⊗ strV w) (strVb w) (strV w ⊗ strVb w)).hom ≫
            (E ⊗ strV w) ◁ ((α_ (strVb w) (strV w) (strVb w)).inv ≫ evV w ▷ strVb w ≫ (λ_ _).hom)) ⊗≫
        𝟙 _ := by
    unfold contrV; monoidal
  rw [hR, S]
  monoidal

/-- Two maps agreeing after the identification are equal. -/
theorem bend_cancel (w : List (GLet (d := d) G)) {A B : C} {x y : A ⟶ B ⊗ (strP w).X}
    (h : x ≫ B ◁ isoF w = y ≫ B ◁ isoF w) : x = y := by
  have := congrArg (· ≫ B ◁ isoFi w) h
  simpa only [Category.assoc, ← whiskerLeft_comp, isoF_isoFi, whiskerLeft_id, Category.comp_id] using this

/-- The bent identity is the nested cup. -/
theorem bend_id (w : List (GLet (d := d) G)) (A : C) :
    bend w (𝟙 (A ⊗ strV w)) = (ρ_ A).inv ≫ A ◁ cupW w := by
  apply bend_cancel
  rw [bend_isoF, Category.assoc, ← whiskerLeft_comp, cupW_isoF]
  simp

/-- Bending is additive. -/
theorem bend_add (w : List (GLet (d := d) G)) {A B : C} (f g : A ⊗ strV w ⟶ B ⊗ strV w) :
    bend w (f + g) = bend w f + bend w g := by
  apply bend_cancel
  simp only [Preadditive.add_comp, bend_isoF, MonoidalPreadditive.add_whiskerRight,
    Preadditive.comp_add, Preadditive.add_comp]

/-- Bending commutes with scalar multiplication. -/
theorem bend_smul (w : List (GLet (d := d) G)) {A B : C} (c : ℂ) (f : A ⊗ strV w ⟶ B ⊗ strV w) :
    bend w (c • f) = c • bend w f := by
  apply bend_cancel
  simp only [Linear.smul_comp, bend_isoF, MonoidalLinear.smul_whiskerRight, Linear.comp_smul,
    Linear.smul_comp]

/-- **Admissible maps at a string** (the admissibility test): the bent map belongs to `T`. -/
def Admissible (w : List (GLet (d := d) G)) {A B : PObj (genWordCat d G)}
    (f : A.X ⊗ strV w ⟶ B.X ⊗ strV w) : Prop :=
  Mem A (B.tensor (strP w)) (bend w f)

/-- The inverse identification is the adjoint. -/
theorem isoFi_eq : ∀ w : List (GLet (d := d) G), isoFi w = d.adjoint (isoF w)
  | [] => by simp [isoF, isoFi, adjoint_leftUnitor_inv]
  | a :: w => by
    simp only [isoF, isoFi, d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight,
      adjoint_assoc_inv, d.adjoint_associator, isoFi_eq w, Category.assoc]

/-- The inverse identification followed by the identification is the identity. -/
theorem isoFi_isoF : ∀ w : List (GLet (d := d) G), isoFi w ≫ isoF w = 𝟙 _
  | [] => by simp [isoF, isoFi]
  | a :: w => by
    simp only [isoF, isoFi, Category.assoc]
    rw [← whiskerLeft_comp_assoc a.g.s (isoFi w ▷ a.g.sb) (isoF w ▷ a.g.sb), ← comp_whiskerRight,
      isoFi_isoF w]
    simp

/-- The adjoint cup and cap of a string satisfy the snake identity. -/
theorem snake_v' (w : List (GLet (d := d) G)) :
    (ρ_ (strV w)).inv ≫ strV w ◁ d.adjoint (evV w) ≫ (α_ _ _ _).inv ≫ d.adjoint (cV w) ▷ strV w ≫
      (λ_ (strV w)).hom = 𝟙 _ := by
  have h := congrArg d.adjoint (snake_v w)
  simpa only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_associator,
    d.adjoint_leftUnitor, adjoint_leftUnitor_inv, adjoint_rightUnitor_inv, d.adjoint_rightUnitor,
    d.adjoint_id, Category.assoc] using h

/-- **The other snake through a map**: inserting `ev^*` after the old `V`, applying `k` and contracting the
output `V` with the new conjugate by `c^*` gives `k`. -/
theorem snake_through' {V Vb X Y : C} (c : 𝟙_ C ⟶ V ⊗ Vb) (ev : Vb ⊗ V ⟶ 𝟙_ C)
    (sn : (ρ_ V).inv ≫ V ◁ d.adjoint ev ≫ (α_ _ _ _).inv ≫ d.adjoint c ▷ V ≫ (λ_ V).hom = 𝟙 V)
    (k : X ⊗ V ⟶ Y ⊗ V) :
    X ◁ ((ρ_ V).inv ≫ V ◁ d.adjoint ev) ≫ (α_ X V (Vb ⊗ V)).inv ≫ k ▷ (Vb ⊗ V) ≫
        (α_ Y V (Vb ⊗ V)).hom ≫ Y ◁ ((α_ V Vb V).inv ≫ d.adjoint c ▷ V ≫ (λ_ V).hom) = k := by
  have h1 : X ◁ ((ρ_ V).inv ≫ V ◁ d.adjoint ev) ≫ (α_ X V (Vb ⊗ V)).inv ≫ k ▷ (Vb ⊗ V) =
      (ρ_ (X ⊗ V)).inv ≫ k ▷ 𝟙_ C ≫ (Y ⊗ V) ◁ d.adjoint ev := by
    rw [whiskerLeft_comp, Category.assoc, associator_inv_naturality_right_assoc, whisker_exchange]
    monoidal
  rw [reassoc_of% h1]
  have h2 : (ρ_ (X ⊗ V)).inv ≫ k ▷ 𝟙_ C ≫ (Y ⊗ V) ◁ d.adjoint ev ≫ (α_ Y V (Vb ⊗ V)).hom ≫
        Y ◁ ((α_ V Vb V).inv ≫ d.adjoint c ▷ V ≫ (λ_ V).hom) =
      k ≫ Y ◁ ((ρ_ V).inv ≫ V ◁ d.adjoint ev ≫ (α_ _ _ _).inv ≫ d.adjoint c ▷ V ≫ (λ_ V).hom) := by
    rw [← rightUnitor_inv_naturality_assoc]
    monoidal
  rw [h2, sn]
  simp

/-- The adjoint of the inverse identification is the identification. -/
theorem adjoint_isoFi (w : List (GLet (d := d) G)) : d.adjoint (isoFi w) = isoF w := by
  rw [isoFi_eq, d.adjoint_adjoint]

/-- The identification followed by its inverse cancels in front of a map. -/
theorem isoF_isoFi_assoc (w : List (GLet (d := d) G)) {Z : C} (h : (strP w).X ⟶ Z) :
    isoF w ≫ isoFi w ≫ h = h := by rw [← Category.assoc, isoF_isoFi, Category.id_comp]

/-- The string followed by its conjugate, presented through `F_w(1)`. -/
@[reducible] def strPV (w : List (GLet (d := d) G)) : PObj (genWordCat d G) where
  X := strV w ⊗ strVb w
  ι := (strP w).ι
  P := (strP w).P
  j i := isoFi w ≫ (strP w).j i
  w := (strP w).w
  w_pos := (strP w).w_pos
  iso := by
    have e : ∑ i, ((strP w).w i : ℂ) • ((isoFi w ≫ (strP w).j i) ≫ d.adjoint (isoFi w ≫ (strP w).j i)) =
        isoFi w ≫ (∑ i, ((strP w).w i : ℂ) • ((strP w).j i ≫ d.adjoint ((strP w).j i))) ≫ isoF w := by
      rw [Preadditive.sum_comp, Preadditive.comp_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [d.adjoint_comp, adjoint_isoFi]
      simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc]
    rw [e, (strP w).iso, Category.id_comp, isoFi_isoF]
  proj i k := by
    rw [d.adjoint_comp, Category.assoc, adjoint_isoFi, isoF_isoFi_assoc]
    exact (strP w).proj i k

/-- Bending in terms of the string and its conjugate. -/
def bendV (w : List (GLet (d := d) G)) {A B : C} (f : A ⊗ strV w ⟶ B ⊗ strV w) :
    A ⟶ B ⊗ (strV w ⊗ strVb w) :=
  (ρ_ A).inv ≫ A ◁ cV w ≫ (α_ A (strV w) (strVb w)).inv ≫ f ▷ strVb w ≫ (α_ B _ _).hom

/-- A map is admissible at a string exactly when its bend is a member. -/
theorem admissible_iff (w : List (GLet (d := d) G)) {A B : PObj (genWordCat d G)}
    (f : A.X ⊗ strV w ⟶ B.X ⊗ strV w) :
    Admissible w f ↔ Mem A (B.tensor (strPV w)) (bendV w f) := by
  unfold Admissible bendV Mem
  rw [← bend_isoF]
  refine forall_congr' fun i => forall_congr' fun q => ?_
  have e : d.adjoint (A.j i) ≫ (bend w f ≫ B.X ◁ isoF w) ≫ (B.j q.1 ⊗ₘ (isoFi w ≫ (strP w).j q.2)) =
      d.adjoint (A.j i) ≫ bend w f ≫ (B.j q.1 ⊗ₘ (strP w).j q.2) := by
    rw [Category.assoc, tensorHom_def', tensorHom_def', ← whiskerLeft_comp_assoc, isoF_isoFi_assoc]
  exact Iff.of_eq (congrArg (· ∈ _) e.symm)

/-- The string cup is a member. -/
theorem mem_cV (w : List (GLet (d := d) G)) :
    Mem (PObj.ofWord (genWordCat d G) .empty) (strPV w) (cV w) := fun u m => by
  have h := mem_cupW w u m
  rw [← cupW_isoF]
  show d.adjoint (𝟙 _) ≫ (cupW w ≫ isoF w) ≫ isoFi w ≫ (strP w).j m ∈ _
  simpa only [Category.assoc, isoF_isoFi_assoc] using h

/-- The string contraction is a member. -/
theorem mem_contrV (w : List (GLet (d := d) G)) :
    Mem ((strPV w).tensor (strPV w)) (strPV w) (contrV w) := fun p m => by
  have h := mem_muW w p m
  have e : contrV w = (isoFi w ⊗ₘ isoFi w) ≫ muW w ≫ isoF w := by
    rw [muW_isoF, ← Category.assoc, tensorHom_comp_tensorHom, isoFi_isoF, tensorHom_id,
      id_whiskerRight, Category.id_comp]
  show d.adjoint ((isoFi w ≫ (strP w).j p.1) ⊗ₘ (isoFi w ≫ (strP w).j p.2)) ≫ contrV w ≫
    isoFi w ≫ (strP w).j m ∈ _
  rw [e]
  have e2 : d.adjoint ((isoFi w ≫ (strP w).j p.1) ⊗ₘ (isoFi w ≫ (strP w).j p.2)) ≫
      ((isoFi w ⊗ₘ isoFi w) ≫ muW w ≫ isoF w) ≫ isoFi w ≫ (strP w).j m =
      d.adjoint ((strP w).j p.1 ⊗ₘ (strP w).j p.2) ≫ muW w ≫ (strP w).j m := by
    rw [adjoint_tensorHom, d.adjoint_comp, adjoint_isoFi, d.adjoint_comp, adjoint_isoFi, adjoint_tensorHom]
    simp only [Category.assoc, tensorHom_comp_tensorHom_assoc, isoF_isoFi_assoc, isoF_isoFi,
      Category.comp_id]
  rw [e2]; exact h

/-- **Adjoints of bent maps** (Section 44: `[f^*] = ([f]^* 1_{X Ȳ}) c_{Y X̄}`), at the string. -/
theorem bendV_adjoint (w : List (GLet (d := d) G)) {A B : C} (f : A ⊗ strV w ⟶ B ⊗ strV w) :
    bendV w (d.adjoint f) = (ρ_ B).inv ≫ B ◁ (cV w ≫ d.adjoint (contrV w)) ≫ (α_ B _ _).inv ≫
      d.adjoint (bendV w f) ▷ (strV w ⊗ strVb w) := by
  have T := snake_through' (X := B) (Y := A) (cV w) (evV w) (snake_v' w) (d.adjoint f)
  have hR : (ρ_ B).inv ≫ B ◁ (cV w ≫ d.adjoint (contrV w)) ≫ (α_ B _ _).inv ≫
      d.adjoint (bendV w f) ▷ (strV w ⊗ strVb w) =
      𝟙 _ ⊗≫ B ◁ cV w ⊗≫
        ((B ◁ ((ρ_ (strV w)).inv ≫ strV w ◁ d.adjoint (evV w)) ≫ (α_ B (strV w) (strVb w ⊗ strV w)).inv ≫
          d.adjoint f ▷ (strVb w ⊗ strV w) ≫ (α_ A (strV w) (strVb w ⊗ strV w)).hom ≫
            A ◁ ((α_ (strV w) (strVb w) (strV w)).inv ≫ d.adjoint (cV w) ▷ strV w ≫ (λ_ (strV w)).hom))
          ▷ strVb w) ⊗≫ 𝟙 _ := by
    unfold bendV contrV
    simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_associator,
      adjoint_assoc_inv, d.adjoint_leftUnitor, adjoint_rightUnitor_inv]
    monoidal
  rw [hR, T]
  unfold bendV
  monoidal

namespace Admissible

variable {w : List (GLet (d := d) G)} {A B E : PObj (genWordCat d G)}

/-- Admissible maps are closed under addition. -/
theorem add {f g : A.X ⊗ strV w ⟶ B.X ⊗ strV w} (hf : Admissible w f) (hg : Admissible w g) :
    Admissible w (f + g) := by
  unfold Admissible at *; rw [bend_add]; exact hf.add hg

/-- Admissible maps are closed under scalar multiplication. -/
theorem smul (c : ℂ) {f : A.X ⊗ strV w ⟶ B.X ⊗ strV w} (hf : Admissible w f) :
    Admissible w (c • f) := by
  unfold Admissible at *; rw [bend_smul]; exact hf.smul c

/-- Identities are admissible. -/
theorem id (A : PObj (genWordCat d G)) : Admissible w (𝟙 (A.X ⊗ strV w)) := by
  unfold Admissible
  rw [bend_id]
  have h1 : Mem A (A.tensor (PObj.ofWord _ .empty)) (ρ_ A.X).inv := by
    rw [← d.adjoint_rightUnitor]; exact (Mem.rightUnitor A).adjoint
  exact h1.comp (Mem.whiskerLeft' (mem_cupW w))

/-- **Composition of admissible maps** (Section 44). -/
theorem comp {f : A.X ⊗ strV w ⟶ B.X ⊗ strV w} {g : B.X ⊗ strV w ⟶ E.X ⊗ strV w}
    (hf : Admissible w f) (hg : Admissible w g) : Admissible w (f ≫ g) := by
  unfold Admissible at *
  rw [bend_comp]
  exact hf.comp ((Mem.whiskerRight' hg).comp ((Mem.assoc _ _ _).comp (Mem.whiskerLeft' (mem_muW w))))

/-- Composition with a map of `T` before. -/
theorem pre {A' : PObj (genWordCat d G)} {h : A'.X ⟶ A.X} (hh : Mem A' A h)
    {f : A.X ⊗ strV w ⟶ B.X ⊗ strV w} (hf : Admissible w f) : Admissible w (h ▷ strV w ≫ f) := by
  unfold Admissible at *; rw [bend_pre]; exact hh.comp hf

/-- Composition with a map of `T` after. -/
theorem post {B' : PObj (genWordCat d G)} {k : B.X ⟶ B'.X} (hk : Mem B B' k)
    {f : A.X ⊗ strV w ⟶ B.X ⊗ strV w} (hf : Admissible w f) : Admissible w (f ≫ k ▷ strV w) := by
  unfold Admissible at *; rw [bend_post]; exact hf.comp (Mem.whiskerRight' hk)

/-- **Adjoints of admissible maps** (Section 44). -/
theorem adjoint {f : A.X ⊗ strV w ⟶ B.X ⊗ strV w} (hf : Admissible w f) :
    Admissible w (d.adjoint f) := by
  rw [admissible_iff] at hf ⊢
  rw [bendV_adjoint]
  have h1 : Mem B (B.tensor (PObj.ofWord _ .empty)) (ρ_ B.X).inv := by
    rw [← d.adjoint_rightUnitor]; exact (Mem.rightUnitor B).adjoint
  exact h1.comp ((Mem.whiskerLeft' ((mem_cV w).comp (mem_contrV w).adjoint)).comp
    ((Mem.assoc_inv _ _ _).comp (Mem.whiskerRight' hf.adjoint)))

end Admissible

end SymPlGH.Decision.Spaces.Graded
