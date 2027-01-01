module

public import SymPlGH.Decision.Spaces.Pair.BalStrictify
public import SymPlGH.Evaluation.Odd.Chains.BimRange
public import SymPlGH.Decision.Spaces.Pair.Realize
public import SymPlGH.Decision.Spaces.Pair.NaturalComponent
public import SymPlGH.Literature.CompactOpeningNeutralSubcategories

/-!
# Unitary monoidal functors into bimodules and their ranges

Section 43 (the balanced product is used, suppressing its unitary identifications; a range is given by an
isometry). A `BimFunctor d F` is a faithful linear functor from a monoidal
dagger category into the bimodules over the reference, preserving adjoints and monoidal up to
unitary tensorators `μ` and a unitary unit comparison `ε`. On the words in any letters it is a
realization of words in bimodules (`BimFunctor.toWord`). Its self-adjoint ranges are realized by the
ranges of the realized projections (`BimFunctor.ranges`): a range `(X, p)` goes to the range of
`G p`, a map to its compression, and the tensorators are compressed accordingly.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces.Words
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat
open BimWordRealization (adj_comp adj_adj adj_tensorHom)

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K]

section Core

variable {D : Type*} [Category D] [MonoidalCategory D]

/-- The associator of ranges rearranges through the range inclusions. -/
theorem rng_assoc_core {X Y Z X' Y' Z' A B W : D} (m : A ⟶ X ⊗ Y) (jx : X ⟶ X') (ix : X' ⟶ X)
    (jy : Y ⟶ Y') (iy : Y' ⟶ Y) (jz : Z ⟶ Z') (iz : Z' ⟶ Z) (n : Y ⊗ Z ⟶ B) (h : X ⊗ B ⟶ W)
    {gx : X ⟶ X} {gy : Y ⟶ Y} {gz : Z ⟶ Z} (hx : jx ≫ ix = gx) (hy : jy ≫ iy = gy)
    (hz : jz ≫ iz = gz) :
    ((m ≫ (gx ⊗ₘ gy)) ⊗ₘ gz) ≫ (α_ X Y Z).hom ≫ (𝟙 X ⊗ₘ n) ≫ h =
      ((m ≫ (jx ⊗ₘ jy)) ⊗ₘ jz) ≫ (α_ X' Y' Z').hom ≫ (ix ⊗ₘ ((iy ⊗ₘ iz) ≫ n)) ≫ h := by
  subst hx hy hz
  rw [← tensorHom_comp_tensorHom jx jy ix iy, ← Category.assoc m, ← tensorHom_comp_tensorHom _ jz _ iz,
    Category.assoc, associator_naturality_assoc, tensorHom_comp_tensorHom_assoc, Category.comp_id]

/-- A map `j` fixed by `g` on the left passes through the left unitor tensored with `e`. -/
theorem rng_left_core {A X X' : D} (e : A ⟶ 𝟙_ D) (g : X ⟶ X) (j : X ⟶ X') (hg : g ≫ j = j) :
    (e ⊗ₘ g) ≫ (λ_ X).hom ≫ j = (e ⊗ₘ j) ≫ (λ_ X').hom := by
  rw [← MonoidalCategory.leftUnitor_naturality, ← MonoidalCategory.id_tensorHom, ← Category.assoc,
    tensorHom_comp_tensorHom, Category.comp_id, hg]

/-- A map `j` fixed by `g` on the right passes through the right unitor tensored with `e`. -/
theorem rng_right_core {A X X' : D} (e : A ⟶ 𝟙_ D) (g : X ⟶ X) (j : X ⟶ X') (hg : g ≫ j = j) :
    (g ⊗ₘ e) ≫ (ρ_ X).hom ≫ j = (j ⊗ₘ e) ≫ (ρ_ X').hom := by
  rw [← MonoidalCategory.rightUnitor_naturality, ← MonoidalCategory.tensorHom_id, ← Category.assoc,
    tensorHom_comp_tensorHom, Category.comp_id, hg]

/-- The left unitor of ranges rearranges through the range inclusion. -/
theorem rng_left_core' {A X X' : D} (u : A ⟶ A) (hu : u = 𝟙 A) (e : A ⟶ 𝟙_ D) (g : X ⟶ X)
    (j : X ⟶ X') (hg : g ≫ j = j) :
    ((u ≫ e) ⊗ₘ g) ≫ (λ_ X).hom ≫ j = (e ⊗ₘ j) ≫ (λ_ X').hom := by
  subst hu; rw [Category.id_comp]; exact rng_left_core e g j hg

/-- The right unitor of ranges rearranges through the range inclusion. -/
theorem rng_right_core' {A X X' : D} (u : A ⟶ A) (hu : u = 𝟙 A) (e : A ⟶ 𝟙_ D) (g : X ⟶ X)
    (j : X ⟶ X') (hg : g ≫ j = j) :
    (g ⊗ₘ (u ≫ e)) ≫ (ρ_ X).hom ≫ j = (j ⊗ₘ e) ≫ (ρ_ X').hom := by
  subst hu; rw [Category.id_comp]; exact rng_right_core e g j hg

end Core

/-- **A unitary monoidal functor into the bimodules over the reference.** -/
structure BimFunctor (d : MonoidalDagger C) (F : RefFrobenius K) where
  obj : C → BimCat F
  map : ∀ {X Y : C}, (X ⟶ Y) →ₗ[ℂ] (obj X ⟶ obj Y)
  injective : ∀ {X Y : C}, Function.Injective (map (X := X) (Y := Y))
  map_id : ∀ X : C, map (𝟙 X) = 𝟙 (obj X)
  map_comp : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), map (f ≫ g) = map f ≫ map g
  map_adjoint : ∀ {X Y : C} (f : X ⟶ Y), map (d.adjoint f) = adj (map f)
  μ : ∀ X Y : C, obj X ⊗ obj Y ≅ obj (X ⊗ Y)
  μ_unitary : ∀ X Y : C, adj (μ X Y).hom = (μ X Y).inv
  ε : 𝟙_ (BimCat F) ≅ obj (𝟙_ C)
  ε_unitary : adj ε.hom = ε.inv
  map_tensor : ∀ {X Y X' Y' : C} (f : X ⟶ Y) (g : X' ⟶ Y'),
    map (f ⊗ₘ g) = (μ X X').inv ≫ (map f ⊗ₘ map g) ≫ (μ Y Y').hom
  map_associator : ∀ X Y Z : C,
    map (α_ X Y Z).hom = (μ (X ⊗ Y) Z).inv ≫ ((μ X Y).inv ▷ obj Z) ≫
      (α_ (obj X) (obj Y) (obj Z)).hom ≫ (obj X ◁ (μ Y Z).hom) ≫ (μ X (Y ⊗ Z)).hom
  map_leftUnitor : ∀ X : C,
    map (λ_ X).hom = (μ (𝟙_ C) X).inv ≫ (ε.inv ▷ obj X) ≫ (λ_ (obj X)).hom
  map_rightUnitor : ∀ X : C,
    map (ρ_ X).hom = (μ X (𝟙_ C)).inv ≫ (obj X ◁ ε.inv) ≫ (ρ_ (obj X)).hom

namespace BimFunctor

variable {d : MonoidalDagger C} {F : RefFrobenius K} (G : BimFunctor d F)

/-- **The realization of the words in letters** by a unitary monoidal functor. -/
def toWord {L : Type} (V : L → C) : BimWordRealization d F V where
  obj X := G.obj (real V X)
  map := G.map
  injective := @fun _ _ => G.injective
  map_id _ := G.map_id _
  map_comp := G.map_comp
  map_adjoint := G.map_adjoint
  μ X Y := G.μ (real V X) (real V Y)
  μ_unitary _ _ := G.μ_unitary _ _
  ε := G.ε
  ε_unitary := G.ε_unitary
  map_tensor := G.map_tensor
  map_associator _ _ _ := G.map_associator _ _ _
  map_leftUnitor _ := G.map_leftUnitor _
  map_rightUnitor _ := G.map_rightUnitor _

/-- **Restriction to a full monoidal subcategory.** -/
def restrictFull (P : ObjectProperty C) [P.IsMonoidal] : BimFunctor (d.fullSubcategory P) F where
  obj X := G.obj X.obj
  map :=
    { toFun := fun f => G.map f.hom
      map_add' := fun f g => map_add G.map f.hom g.hom
      map_smul' := fun c f => map_smul G.map c f.hom }
  injective h := P.ι.map_injective (G.injective h)
  map_id X := G.map_id X.obj
  map_comp f g := G.map_comp f.hom g.hom
  map_adjoint f := G.map_adjoint f.hom
  μ X Y := G.μ X.obj Y.obj
  μ_unitary X Y := G.μ_unitary X.obj Y.obj
  ε := G.ε
  ε_unitary := G.ε_unitary
  map_tensor f g := G.map_tensor f.hom g.hom
  map_associator X Y Z := G.map_associator X.obj Y.obj Z.obj
  map_leftUnitor X := G.map_leftUnitor X.obj
  map_rightUnitor X := G.map_rightUnitor X.obj

/-- **Restriction to the natural category** of a family of detectors. -/
def toNatural {Ξ : Type} (Xs : Ξ → DetectorPassage d) : BimFunctor (naturalDagger Xs) F where
  obj X := G.obj X.obj
  map :=
    { toFun := fun f => G.map f.hom
      map_add' := fun f g => map_add G.map f.hom g.hom
      map_smul' := fun c f => map_smul G.map c f.hom }
  injective h := WideSubcategory.hom_ext _ (G.injective h)
  map_id X := G.map_id X.obj
  map_comp f g := G.map_comp f.hom g.hom
  map_adjoint f := G.map_adjoint f.hom
  μ X Y := G.μ X.obj Y.obj
  μ_unitary X Y := G.μ_unitary X.obj Y.obj
  ε := G.ε
  ε_unitary := G.ε_unitary
  map_tensor f g := G.map_tensor f.hom g.hom
  map_associator X Y Z := G.map_associator X.obj Y.obj Z.obj
  map_leftUnitor X := G.map_leftUnitor X.obj
  map_rightUnitor X := G.map_rightUnitor X.obj

section Ranges

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

/-- The realized projection of a range. -/
abbrev rq (P : TargetRanges d) : G.obj P.obj.X ⟶ G.obj P.obj.X := G.map P.obj.p

/-- The range projection `rq P` is idempotent. -/
theorem rq_idem (P : TargetRanges d) : G.rq P ≫ G.rq P = G.rq P := by
  rw [← G.map_comp, P.obj.idem]

/-- The range projection `rq P` is self-adjoint. -/
theorem rq_sa (P : TargetRanges d) : adj (G.rq P) = G.rq P := by
  rw [← G.map_adjoint]; exact congrArg G.map P.property

/-- The range of the realized projection. -/
abbrev robj (P : TargetRanges d) : BimCat F := rangeObj (G.rq P) (G.rq_idem P) (G.rq_sa P)

/-- Its inclusion. -/
abbrev rι (P : TargetRanges d) : G.robj P ⟶ G.obj P.obj.X := rangeι (G.rq P) (G.rq_idem P) (G.rq_sa P)

/-- The range inclusion `rι P` is an isometry. -/
@[reassoc]
theorem rι_iso (P : TargetRanges d) : G.rι P ≫ adj (G.rι P) = 𝟙 _ := rangeι_iso _ _ _

/-- The range inclusion `rι P` has range projection `rq P`. -/
@[reassoc]
theorem rι_range (P : TargetRanges d) : adj (G.rι P) ≫ G.rι P = G.rq P := rangeι_range _ _ _

/-- The range inclusion is fixed by the realized projection. -/
@[reassoc]
theorem rι_rq (P : TargetRanges d) : G.rι P ≫ G.rq P = G.rι P := by
  rw [← G.rι_range, ← Category.assoc, G.rι_iso, Category.id_comp]

/-- The range projection fixes the adjoint of the range inclusion. -/
@[reassoc]
theorem rq_rιadj (P : TargetRanges d) : G.rq P ≫ adj (G.rι P) = adj (G.rι P) := by
  rw [← G.rι_range, Category.assoc, G.rι_iso, Category.comp_id]

/-- The image of a map between ranges is fixed by the range projections on both sides. -/
theorem rq_map {P Q : TargetRanges d} (f : P ⟶ Q) :
    G.rq P ≫ G.map f.hom.f ≫ G.rq Q = G.map f.hom.f := by
  rw [← G.map_comp, ← G.map_comp, ← Category.assoc, Karoubi.p_comp, Karoubi.comp_p]

/-- The realized projection fixes the realized map on the left. -/
@[reassoc]
theorem rq_map' {P Q : TargetRanges d} (f : P ⟶ Q) : G.rq P ≫ G.map f.hom.f = G.map f.hom.f := by
  rw [← G.map_comp, Karoubi.p_comp]

/-- The realized projection fixes the realized map on the right. -/
@[reassoc]
theorem map_rq {P Q : TargetRanges d} (f : P ⟶ Q) : G.map f.hom.f ≫ G.rq Q = G.map f.hom.f := by
  rw [← G.map_comp, Karoubi.comp_p]

/-- The compression of a map of ranges. -/
def rmap {P Q : TargetRanges d} (f : P ⟶ Q) : G.robj P ⟶ G.robj Q :=
  G.rι P ≫ G.map f.hom.f ≫ adj (G.rι Q)

/-- The realized map is the range map between the range inclusions. -/
theorem map_eq_rmap {P Q : TargetRanges d} (f : P ⟶ Q) :
    G.map f.hom.f = adj (G.rι P) ≫ G.rmap f ≫ G.rι Q := by
  simp only [rmap, ← Category.assoc, G.rι_range]
  simp only [Category.assoc, G.rι_range, G.map_rq, G.rq_map']

/-- The range projection of a tensor is the tensor of the range projections, conjugated by the
    tensor structure map. -/
@[reassoc]
theorem rq_tensor (P Q : TargetRanges d) :
    G.rq (P ⊗ Q) = (G.μ _ _).inv ≫ (G.rq P ⊗ₘ G.rq Q) ≫ (G.μ _ _).hom :=
  G.map_tensor _ _

/-- The compressed tensorator. -/
def rμ (P Q : TargetRanges d) : G.robj P ⊗ G.robj Q ≅ G.robj (P ⊗ Q) where
  hom := (G.rι P ⊗ₘ G.rι Q) ≫ (G.μ _ _).hom ≫ adj (G.rι (P ⊗ Q))
  inv := G.rι (P ⊗ Q) ≫ (G.μ _ _).inv ≫ (adj (G.rι P) ⊗ₘ adj (G.rι Q))
  hom_inv_id := by
    simp only [Category.assoc, G.rι_range_assoc, G.rq_tensor_assoc, Iso.hom_inv_id_assoc,
      tensorHom_comp_tensorHom, G.rι_rq_assoc, G.rι_iso, id_tensorHom_id]
  inv_hom_id := by
    simp only [Category.assoc, tensorHom_comp_tensorHom_assoc, G.rι_range, ← G.rq_tensor_assoc,
      G.rι_rq_assoc, G.rι_iso]

/-- The range projection of the unit range is the identity. -/
theorem rq_unit : G.rq (𝟙_ (TargetRanges d)) = 𝟙 _ := G.map_id _

/-- The compressed comparison of the units. -/
def rε : 𝟙_ (BimCat F) ≅ G.robj (𝟙_ (TargetRanges d)) where
  hom := G.ε.hom ≫ adj (G.rι (𝟙_ _))
  inv := G.rι (𝟙_ _) ≫ G.ε.inv
  hom_inv_id := by simp [G.rι_range_assoc, G.rq_unit]
  inv_hom_id := by simp [G.rι_iso]

/-- The underlying map of a tensor of range maps is the tensor of the underlying maps. -/
@[simp] theorem tensor_f {P Q P' Q' : TargetRanges d} (f : P ⟶ Q) (g : P' ⟶ Q') :
    (f ⊗ₘ g).hom.f = f.hom.f ⊗ₘ g.hom.f := rfl

/-- The range map of a tensor of maps is the tensor of the range maps between the tensorators. -/
theorem rmap_tensor {P Q P' Q' : TargetRanges d} (f : P ⟶ Q) (g : P' ⟶ Q') :
    G.rmap (f ⊗ₘ g) = (G.rμ P P').inv ≫ (G.rmap f ⊗ₘ G.rmap g) ≫ (G.rμ Q Q').hom := by
  simp only [rmap, rμ, Category.assoc, tensorHom_comp_tensorHom_assoc, G.rι_range_assoc,
    G.rq_map', G.rι_range, G.map_rq, tensor_f, G.map_tensor]

/-- The underlying map of the associator of ranges is the projections followed by the associator. -/
theorem assoc_f (P Q R : TargetRanges d) :
    (α_ P Q R).hom.hom.f = ((P.obj.p ⊗ₘ Q.obj.p) ⊗ₘ R.obj.p) ≫ (α_ P.obj.X Q.obj.X R.obj.X).hom :=
  rfl

/-- The range map of an associator is the associator between the tensorators. -/
theorem rmap_associator (P Q R : TargetRanges d) :
    G.rmap (α_ P Q R).hom = (G.rμ (P ⊗ Q) R).inv ≫ ((G.rμ P Q).inv ▷ G.robj R) ≫
      (α_ (G.robj P) (G.robj Q) (G.robj R)).hom ≫ (G.robj P ◁ (G.rμ Q R).hom) ≫
        (G.rμ P (Q ⊗ R)).hom := by
  simp only [rmap, assoc_f, rμ, G.map_comp, G.map_tensor, G.map_associator, Category.assoc,
    ← MonoidalCategory.tensorHom_id, ← MonoidalCategory.id_tensorHom, tensorHom_comp_tensorHom_assoc,
    Iso.hom_inv_id_assoc, G.rι_range_assoc, G.rι_range, G.rι_rq, Category.id_comp,
    Category.comp_id, Iso.hom_inv_id, G.rq_tensor, G.rq_rιadj,
    tensorHom_comp_tensorHom]
  exact congrArg (G.rι ((P ⊗ Q) ⊗ R) ≫ (G.μ _ _).inv ≫ ·)
    (rng_assoc_core _ _ _ _ _ _ _ _ _ (G.rι_range P) (G.rι_range Q) (G.rι_range R))

/-- The underlying map of the left unitor of ranges is the projection followed by the left unitor. -/
theorem leftUnitor_f (P : TargetRanges d) :
    (λ_ P).hom.hom.f = (𝟙 (𝟙_ C) ⊗ₘ P.obj.p) ≫ (λ_ P.obj.X).hom := rfl

/-- The underlying map of the right unitor of ranges is the projection followed by the right
    unitor. -/
theorem rightUnitor_f (P : TargetRanges d) :
    (ρ_ P).hom.hom.f = (P.obj.p ⊗ₘ 𝟙 (𝟙_ C)) ≫ (ρ_ P.obj.X).hom := rfl

/-- The range map of a left unitor is the left unitor between the tensorator and unit. -/
theorem rmap_leftUnitor (P : TargetRanges d) :
    G.rmap (λ_ P).hom = (G.rμ (𝟙_ _) P).inv ≫ (G.rε.inv ▷ G.robj P) ≫ (λ_ (G.robj P)).hom := by
  simp only [rmap, leftUnitor_f, rμ, rε, G.map_comp, G.map_tensor, G.map_leftUnitor,
    Category.assoc, ← MonoidalCategory.tensorHom_id, tensorHom_comp_tensorHom_assoc,
    Iso.hom_inv_id_assoc, G.rι_range_assoc, G.rq_unit, Category.id_comp, Category.comp_id]
  rw [rng_left_core' (G.map (𝟙 (𝟙_ C))) (G.map_id _) G.ε.inv (G.map P.obj.p) (adj (G.rι P))
    (G.rq_rιadj P)]

/-- The range map of a right unitor is the right unitor between the tensorator and unit. -/
theorem rmap_rightUnitor (P : TargetRanges d) :
    G.rmap (ρ_ P).hom = (G.rμ P (𝟙_ _)).inv ≫ (G.robj P ◁ G.rε.inv) ≫ (ρ_ (G.robj P)).hom := by
  simp only [rmap, rightUnitor_f, rμ, rε, G.map_comp, G.map_tensor, G.map_rightUnitor,
    Category.assoc, ← MonoidalCategory.id_tensorHom, tensorHom_comp_tensorHom_assoc,
    Iso.hom_inv_id_assoc, G.rι_range_assoc, G.rq_unit, Category.id_comp, Category.comp_id]
  rw [rng_right_core' (G.map (𝟙 (𝟙_ C))) (G.map_id _) G.ε.inv (G.map P.obj.p) (adj (G.rι P))
    (G.rq_rιadj P)]

/-- The underlying map of an identity is the projection of the range. -/
theorem id_f (P : TargetRanges d) : (𝟙 P : P ⟶ P).hom.f = P.obj.p := rfl

/-- The underlying map of a composite is the composite of the underlying maps. -/
theorem comp_f {P Q R : TargetRanges d} (f : P ⟶ Q) (g : Q ⟶ R) :
    (f ≫ g).hom.f = f.hom.f ≫ g.hom.f := rfl

/-- **The realization of the self-adjoint ranges** by the ranges of the realized projections. -/
def ranges : BimFunctor (DaggerKaroubi.monoidalDagger d) F where
  obj := G.robj
  map {P Q} :=
    { toFun := G.rmap
      map_add' := fun f g => by
        change G.rι P ≫ G.map (f.hom.f + g.hom.f) ≫ adj (G.rι Q) = _
        rw [map_add, Preadditive.add_comp, Preadditive.comp_add]; rfl
      map_smul' := fun c f => by
        change G.rι P ≫ G.map (c • f.hom.f) ≫ adj (G.rι Q) = _
        rw [map_smul, Linear.smul_comp, Linear.comp_smul]; rfl }
  injective {P Q} f g h := by
    apply DaggerKaroubi.underlying_injective
    apply G.injective
    change G.map f.hom.f = G.map g.hom.f
    rw [G.map_eq_rmap f, G.map_eq_rmap g]
    exact congrArg (fun k => adj (G.rι P) ≫ k ≫ G.rι Q) h
  map_id P := by
    change G.rι P ≫ G.map (𝟙 P : P ⟶ P).hom.f ≫ adj (G.rι P) = 𝟙 _
    rw [id_f, G.rι_rq_assoc, G.rι_iso]
  map_comp f g := by
    change G.rι _ ≫ G.map (f ≫ g).hom.f ≫ adj (G.rι _) =
      (G.rι _ ≫ G.map f.hom.f ≫ adj (G.rι _)) ≫ (G.rι _ ≫ G.map g.hom.f ≫ adj (G.rι _))
    rw [comp_f, G.map_comp]
    simp only [Category.assoc, G.rι_range_assoc, G.map_rq_assoc]
  map_adjoint f := by
    change G.rι _ ≫ G.map (d.adjoint f.hom.f) ≫ adj (G.rι _) =
      adj (G.rι _ ≫ G.map f.hom.f ≫ adj (G.rι _))
    rw [G.map_adjoint, adj_comp, adj_comp, adj_adj, Category.assoc]
  μ := G.rμ
  μ_unitary P Q := by
    change adj ((G.rι P ⊗ₘ G.rι Q) ≫ (G.μ _ _).hom ≫ adj (G.rι (P ⊗ Q))) =
      G.rι (P ⊗ Q) ≫ (G.μ _ _).inv ≫ (adj (G.rι P) ⊗ₘ adj (G.rι Q))
    rw [adj_comp, adj_comp, adj_adj, G.μ_unitary, adj_tensorHom, Category.assoc]
  ε := G.rε
  ε_unitary := by
    change adj (G.ε.hom ≫ adj (G.rι (𝟙_ _))) = G.rι (𝟙_ _) ≫ G.ε.inv
    rw [adj_comp, adj_adj, G.ε_unitary]
  map_tensor := G.rmap_tensor
  map_associator := G.rmap_associator
  map_leftUnitor := G.rmap_leftUnitor
  map_rightUnitor := G.rmap_rightUnitor

end Ranges

end BimFunctor

/-- **The bimodules over the reference** as a unitary monoidal functor into themselves. -/
def bimId (F : RefFrobenius K) : BimFunctor (bimMonoidalDagger (F := F)) F where
  obj M := M
  map := LinearMap.id
  injective h := h
  map_id _ := rfl
  map_comp _ _ := rfl
  map_adjoint _ := rfl
  μ _ _ := Iso.refl _
  μ_unitary _ _ := BimHom.ext Matrix.conjTranspose_one
  ε := Iso.refl _
  ε_unitary := BimHom.ext Matrix.conjTranspose_one
  map_tensor _ _ := by simp
  map_associator _ _ _ := by simp
  map_leftUnitor _ := by simp
  map_rightUnitor _ := by simp

end SymPlGH.Decision.Spaces.Pair
