module

public import SymPlGH.Decision.Spaces.Sharp.WordCat
public import SymPlGH.Tensor.Symmetry.DirectSum
public import SymPlGH.Literature.CompactOpeningRegularRepresentation
public import SymPlGH.Literature.CompactOpeningStructuralLabels
public import Mathlib.CategoryTheory.Monoidal.Widesubcategory

/-!
# The natural category of a family of detectors

See Section 44. A detector is an object `X` of an ambient `ℂ`-linear monoidal dagger
category with a passage `r_T : X T → T X` through every object `T`, unitary, multiplicative
in `T` (cabled) and trivial on the unit (`DetectorPassage`); it need not be natural. The
**natural category** of a family of detectors has the arrows `f : T → T'` of the ambient
category with

    r_{T'} (1_X f) = (f 1_X) r_T

for every detector (`NaturalCat`, the wide subcategory of these arrows). It is a
`ℂ`-linear monoidal category with the ambient adjoint (Section 44), the faithful
positive functionals and the finite dimension of the ambient Hom spaces restrict, and
orthogonal sums of the ambient category whose inclusions satisfy the detector naturality condition are sums in the
natural category. When the passages themselves satisfy the detector naturality condition and the double passages are
trivial, the detectors are central letters of the natural category (Section 44,
`naturalCentralLetters`): their half-braidings are the passages, natural by definition.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory
open SymPlGH.CompactOpening SymPlGH.Decision.Spaces.Sharp SymPlGH.Tensor.Symmetry

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C}

variable (d) in
/-- **A detector**: an object with a unitary passage through every object, multiplicative in
the object passed and trivial on the unit (Section 44). -/
structure DetectorPassage where
  obj : C
  pass : ∀ T : C, obj ⊗ T ⟶ T ⊗ obj
  tensor : ∀ T T' : C, pass (T ⊗ T') =
    (α_ _ _ _).inv ≫ pass T ▷ T' ≫ (α_ _ _ _).hom ≫ T ◁ pass T' ≫ (α_ _ _ _).inv
  unit : pass (𝟙_ C) = (ρ_ _).hom ≫ (λ_ _).inv
  unitary : ∀ T : C, d.adjoint (pass T) ≫ pass T = 𝟙 _
  unitary' : ∀ T : C, pass T ≫ d.adjoint (pass T) = 𝟙 _

namespace DetectorPassage

variable (X : DetectorPassage d)

/-- The identity for one detector. -/
def Natural {T T' : C} (f : T ⟶ T') : Prop := X.obj ◁ f ≫ X.pass T' = X.pass T ≫ f ▷ X.obj

variable {X}

/-- Identities are natural. -/
theorem natural_id (T : C) : X.Natural (𝟙 T) := by simp [Natural]

/-- Natural maps are closed under composition. -/
theorem natural_comp {T T' T'' : C} {f : T ⟶ T'} {g : T' ⟶ T''} (hf : X.Natural f)
    (hg : X.Natural g) : X.Natural (f ≫ g) := by
  unfold Natural at *
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hg, ← Category.assoc, hf,
    Category.assoc, comp_whiskerRight]

/-- Natural maps are closed under left whiskering. -/
theorem natural_whiskerLeft (U : C) {T T' : C} {f : T ⟶ T'} (hf : X.Natural f) :
    X.Natural (U ◁ f) := by
  unfold Natural at *
  first | rw [X.tensor, X.tensor] | (rw [X.tensor]; dsimp only; rw [X.tensor])
  calc X.obj ◁ U ◁ f ≫ (α_ _ _ _).inv ≫ X.pass U ▷ T' ≫ (α_ _ _ _).hom ≫ U ◁ X.pass T' ≫
        (α_ _ _ _).inv
      = (α_ _ _ _).inv ≫ ((X.obj ⊗ U) ◁ f ≫ X.pass U ▷ T') ≫ (α_ _ _ _).hom ≫ U ◁ X.pass T' ≫
          (α_ _ _ _).inv := by monoidal
    _ = (α_ _ _ _).inv ≫ (X.pass U ▷ T ≫ (U ⊗ X.obj) ◁ f) ≫ (α_ _ _ _).hom ≫ U ◁ X.pass T' ≫
          (α_ _ _ _).inv := by rw [whisker_exchange]
    _ = (α_ _ _ _).inv ≫ X.pass U ▷ T ≫ (α_ _ _ _).hom ≫ U ◁ (X.obj ◁ f ≫ X.pass T') ≫
          (α_ _ _ _).inv := by monoidal
    _ = _ := by rw [hf]; monoidal

/-- Natural maps are closed under right whiskering. -/
theorem natural_whiskerRight {T T' : C} {f : T ⟶ T'} (hf : X.Natural f) (U : C) :
    X.Natural (f ▷ U) := by
  unfold Natural at *
  first | rw [X.tensor, X.tensor] | (rw [X.tensor]; dsimp only; rw [X.tensor])
  calc X.obj ◁ f ▷ U ≫ (α_ _ _ _).inv ≫ X.pass T' ▷ U ≫ (α_ _ _ _).hom ≫ T' ◁ X.pass U ≫
        (α_ _ _ _).inv
      = (α_ _ _ _).inv ≫ (X.obj ◁ f ≫ X.pass T') ▷ U ≫ (α_ _ _ _).hom ≫ T' ◁ X.pass U ≫
          (α_ _ _ _).inv := by monoidal
    _ = (α_ _ _ _).inv ≫ X.pass T ▷ U ≫ (α_ _ _ _).hom ≫ (f ▷ (X.obj ⊗ U) ≫ T' ◁ X.pass U) ≫
          (α_ _ _ _).inv := by rw [hf]; monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

/-- Natural maps are closed under tensor products. -/
theorem natural_tensorHom {A A' B B' : C} {f : A ⟶ A'} {g : B ⟶ B'} (hf : X.Natural f)
    (hg : X.Natural g) : X.Natural (f ⊗ₘ g) := by
  rw [MonoidalCategory.tensorHom_def]
  exact natural_comp (natural_whiskerRight hf _) (natural_whiskerLeft _ hg)

/-- Associators are natural. -/
theorem natural_associator (T T' T'' : C) : X.Natural (α_ T T' T'').hom := by
  unfold Natural
  simp only [X.tensor]
  monoidal

/-- Left unitors are natural. -/
theorem natural_leftUnitor (T : C) : X.Natural (λ_ T).hom := by
  unfold Natural
  first | rw [X.tensor, X.unit] | (rw [X.tensor]; dsimp only; rw [X.unit])
  monoidal

/-- Right unitors are natural. -/
theorem natural_rightUnitor (T : C) : X.Natural (ρ_ T).hom := by
  unfold Natural
  first | rw [X.tensor, X.unit] | (rw [X.tensor]; dsimp only; rw [X.unit])
  monoidal

/-- Natural maps are closed under adjoints. -/
theorem natural_adjoint {T T' : C} {f : T ⟶ T'} (hf : X.Natural f) : X.Natural (d.adjoint f) := by
  unfold Natural at *
  have e := congrArg d.adjoint hf
  simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight] at e
  calc X.obj ◁ d.adjoint f ≫ X.pass T
      = X.pass T' ≫ (d.adjoint (X.pass T') ≫ X.obj ◁ d.adjoint f) ≫ X.pass T := by
        simp only [← Category.assoc]; rw [X.unitary', Category.id_comp]
    _ = X.pass T' ≫ d.adjoint f ▷ X.obj := by
        rw [e]; simp only [Category.assoc, X.unitary, Category.comp_id]

/-- Natural maps are closed under addition. -/
theorem natural_add {T T' : C} {f g : T ⟶ T'} (hf : X.Natural f) (hg : X.Natural g) :
    X.Natural (f + g) := by
  unfold Natural at *
  rw [MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp, hf, hg,
    MonoidalPreadditive.add_whiskerRight, Preadditive.comp_add]

/-- Natural maps are closed under scalar multiplication. -/
theorem natural_smul (c : ℂ) {T T' : C} {f : T ⟶ T'} (hf : X.Natural f) :
    X.Natural (c • f) := by
  unfold Natural at *
  rw [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, hf, MonoidalLinear.smul_whiskerRight,
    Linear.comp_smul]

/-- Zero maps are natural. -/
theorem natural_zero {T T' : C} : X.Natural (0 : T ⟶ T') := by simp [Natural]

end DetectorPassage

variable {Ξ : Type} (Xs : Ξ → DetectorPassage d)

/-- The arrows satisfying the naturality equation for every detector. -/
def naturalProp : MorphismProperty C := fun _ _ f => ∀ x, (Xs x).Natural f

/-- The natural property is closed under composition and contains identities. -/
instance naturalProp_isMultiplicative : (naturalProp Xs).IsMultiplicative where
  id_mem T _ := DetectorPassage.natural_id T
  comp_mem _ _ hf hg x := DetectorPassage.natural_comp (hf x) (hg x)

/-- The natural property is closed under the tensor product. -/
instance naturalProp_isMonoidalStable : (naturalProp Xs).IsMonoidalStable where
  whiskerLeft U _ _ _ hg x := DetectorPassage.natural_whiskerLeft U (hg x)
  whiskerRight _ hf U x := DetectorPassage.natural_whiskerRight (hf x) U
  associator_hom_mem T T' T'' x := DetectorPassage.natural_associator T T' T''
  associator_inv_mem T T' T'' x := by
    have := DetectorPassage.natural_adjoint (DetectorPassage.natural_associator
      (X := Xs x) T T' T'')
    rwa [d.adjoint_associator] at this
  leftUnitor_hom_mem T x := DetectorPassage.natural_leftUnitor T
  leftUnitor_inv_mem T x := by
    have := DetectorPassage.natural_adjoint (DetectorPassage.natural_leftUnitor (X := Xs x) T)
    rwa [d.adjoint_leftUnitor] at this
  rightUnitor_hom_mem T x := DetectorPassage.natural_rightUnitor T
  rightUnitor_inv_mem T x := by
    have := DetectorPassage.natural_adjoint (DetectorPassage.natural_rightUnitor (X := Xs x) T)
    rwa [d.adjoint_rightUnitor] at this

/-- **The natural category** of a family of detectors (Section 44). -/
abbrev NaturalCat := WideSubcategory (naturalProp Xs)

namespace NaturalCat

variable {Xs}

/-- The ambient arrow of a natural arrow. -/
abbrev val {X Y : NaturalCat Xs} (f : X ⟶ Y) : X.obj ⟶ Y.obj := f.hom

/-- Taking underlying maps of natural maps is injective. -/
theorem val_injective {X Y : NaturalCat Xs} : Function.Injective (val (X := X) (Y := Y)) :=
  fun _ _ h => WideSubcategory.hom_ext _ h

variable (X Y : NaturalCat Xs)

/-- The zero of `X ⟶ Y`. -/
instance naturalHomZero : Zero (X ⟶ Y) := ⟨⟨0, fun _ => DetectorPassage.natural_zero⟩⟩
/-- Addition on `X ⟶ Y`. -/
instance naturalHomAdd : Add (X ⟶ Y) :=
  ⟨fun f g => ⟨f.hom + g.hom, fun x => DetectorPassage.natural_add (f.2 x) (g.2 x)⟩⟩
/-- Scalar multiplication by `ℂ` on `X ⟶ Y`. -/
instance naturalHomSMul : SMul ℂ (X ⟶ Y) :=
  ⟨fun c f => ⟨c • f.hom, fun x => DetectorPassage.natural_smul c (f.2 x)⟩⟩
/-- Negation on `X ⟶ Y`. -/
instance naturalHomNeg : Neg (X ⟶ Y) :=
  ⟨fun f => ⟨-f.hom, fun x => by
    have := DetectorPassage.natural_smul (-1) (f.2 x); rwa [neg_one_smul] at this⟩⟩
/-- Subtraction on `X ⟶ Y`. -/
instance naturalHomSub : Sub (X ⟶ Y) :=
  ⟨fun f g => ⟨f.hom - g.hom, fun x => by
    rw [sub_eq_add_neg]
    refine DetectorPassage.natural_add (f.2 x) ?_
    have := DetectorPassage.natural_smul (-1) (g.2 x); rwa [neg_one_smul] at this⟩⟩
/-- Scalar multiplication by `ℕ` on `X ⟶ Y`. -/
instance naturalHomNSMul : SMul ℕ (X ⟶ Y) :=
  ⟨fun n f => ⟨n • f.hom, fun x => by
    rw [← Nat.cast_smul_eq_nsmul ℂ]; exact DetectorPassage.natural_smul _ (f.2 x)⟩⟩
/-- Scalar multiplication by `ℤ` on `X ⟶ Y`. -/
instance naturalHomZSMul : SMul ℤ (X ⟶ Y) :=
  ⟨fun n f => ⟨n • f.hom, fun x => by
    rw [← Int.cast_smul_eq_zsmul ℂ]; exact DetectorPassage.natural_smul _ (f.2 x)⟩⟩

/-- The additive group structure on `X ⟶ Y`. -/
instance naturalHomGroup : AddCommGroup (X ⟶ Y) :=
  Function.Injective.addCommGroup (val (X := X) (Y := Y)) val_injective rfl (fun _ _ => rfl)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

/-- The ambient arrow as an additive map. -/
def valAddHom : (X ⟶ Y) →+ (X.obj ⟶ Y.obj) where
  toFun := val
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The `ℂ`-module structure on `X ⟶ Y`. -/
instance naturalHomModule : Module ℂ (X ⟶ Y) :=
  Function.Injective.module ℂ (valAddHom X Y) val_injective (fun _ _ => rfl)

/-- The ambient arrow as a linear map. -/
def valLinear : (X ⟶ Y) →ₗ[ℂ] (X.obj ⟶ Y.obj) where
  toFun := val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end NaturalCat

open NaturalCat

/-- `NaturalCat Xs` is a preadditive category. -/
instance naturalPreadditive : Preadditive (NaturalCat Xs) where
  homGroup X Y := NaturalCat.naturalHomGroup X Y
  add_comp _ _ _ f g h := WideSubcategory.hom_ext _ (Preadditive.add_comp (C := C) _ _ _ f.hom g.hom h.hom)
  comp_add _ _ _ f g h := WideSubcategory.hom_ext _ (Preadditive.comp_add (C := C) _ _ _ f.hom g.hom h.hom)

/-- `NaturalCat Xs` is a `ℂ`-linear category. -/
instance naturalLinear : Linear ℂ (NaturalCat Xs) where
  homModule X Y := NaturalCat.naturalHomModule X Y
  smul_comp _ _ _ r f g := WideSubcategory.hom_ext _ (Linear.smul_comp (C := C) _ _ _ r f.hom g.hom)
  comp_smul _ _ _ f r g := WideSubcategory.hom_ext _ (Linear.comp_smul (C := C) _ _ _ f.hom r g.hom)

/-- The tensor product on `NaturalCat Xs` is additive in each variable. -/
instance naturalMonoidalPreadditive : MonoidalPreadditive (NaturalCat Xs) where
  whiskerLeft_zero := WideSubcategory.hom_ext _ (MonoidalPreadditive.whiskerLeft_zero (C := C))
  zero_whiskerRight := WideSubcategory.hom_ext _ (MonoidalPreadditive.zero_whiskerRight (C := C))
  whiskerLeft_add f g := WideSubcategory.hom_ext _
    (MonoidalPreadditive.whiskerLeft_add (C := C) f.hom g.hom)
  add_whiskerRight f g := WideSubcategory.hom_ext _
    (MonoidalPreadditive.add_whiskerRight (C := C) f.hom g.hom)

/-- The tensor product on `NaturalCat Xs` is `ℂ`-linear in each variable. -/
instance naturalMonoidalLinear : MonoidalLinear ℂ (NaturalCat Xs) where
  whiskerLeft_smul X _ _ r f := WideSubcategory.hom_ext _
    (MonoidalLinear.whiskerLeft_smul (C := C) X.obj r f.hom)
  smul_whiskerRight r _ _ f X := WideSubcategory.hom_ext _
    (MonoidalLinear.smul_whiskerRight (C := C) r f.hom X.obj)

/-- **The adjoint of the natural category** (for Theorem 33.4). -/
def naturalDagger : MonoidalDagger (NaturalCat Xs) where
  adjoint :=
    { toFun := fun f => ⟨d.adjoint f.hom, fun x => DetectorPassage.natural_adjoint (f.2 x)⟩
      map_add' := fun f g => WideSubcategory.hom_ext _ (map_add d.adjoint f.hom g.hom)
      map_smul' := fun c f => WideSubcategory.hom_ext _ (map_smulₛₗ d.adjoint c f.hom) }
  adjoint_adjoint f := WideSubcategory.hom_ext _ (d.adjoint_adjoint f.hom)
  adjoint_comp f g := WideSubcategory.hom_ext _ (d.adjoint_comp f.hom g.hom)
  adjoint_id X := WideSubcategory.hom_ext _ (d.adjoint_id X.obj)
  adjoint_whiskerLeft X _ _ f := WideSubcategory.hom_ext _ (d.adjoint_whiskerLeft X.obj f.hom)
  adjoint_whiskerRight f X := WideSubcategory.hom_ext _ (d.adjoint_whiskerRight f.hom X.obj)
  adjoint_associator X Y W := WideSubcategory.hom_ext _ (d.adjoint_associator X.obj Y.obj W.obj)
  adjoint_leftUnitor X := WideSubcategory.hom_ext _ (d.adjoint_leftUnitor X.obj)
  adjoint_rightUnitor X := WideSubcategory.hom_ext _ (d.adjoint_rightUnitor X.obj)

/-- The faithful positive functionals of the ambient category on the natural category. -/
def naturalRowState (rows : ∀ X : C, d.toComplexDagger.RowState X) (X : NaturalCat Xs) :
    (naturalDagger Xs).toComplexDagger.RowState X where
  functional := (rows X.obj).functional ∘ₗ valLinear X X
  hermitian a := (rows X.obj).hermitian a.hom
  positive Y f := (rows X.obj).positive Y.obj f.hom
  faithful Y f hf := WideSubcategory.hom_ext _ ((rows X.obj).faithful Y.obj f.hom hf)

/-- When the hom spaces of the ambient category are finite-dimensional, so are those of the natural
    category. -/
theorem natural_finiteDimensional (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y))
    (X Y : NaturalCat Xs) : FiniteDimensional ℂ (X ⟶ Y) :=
  haveI := fin X.obj Y.obj
  FiniteDimensional.of_injective (valLinear X Y) val_injective

/-- If the unit of the ambient category is nonzero, so is the unit of the natural category. -/
theorem natural_unit_ne_zero (ne : 𝟙 (𝟙_ C) ≠ 0) : 𝟙 (𝟙_ (NaturalCat Xs)) ≠ 0 :=
  fun h => ne (congrArg (fun f : 𝟙_ (NaturalCat Xs) ⟶ 𝟙_ (NaturalCat Xs) => f.hom) h)

/-- **Orthogonal sums of the natural category**: ambient orthogonal sums whose inclusions
satisfy the detector naturality condition (Section 44). -/
theorem natural_hasOrthSums
    (sums : ∀ (n : ℕ) (A : Fin n → C), ∃ (X : C) (O : OrthDecomp d X n A),
      ∀ j x, (Xs x).Natural (O.ι j))
    (n : ℕ) (A : Fin n → NaturalCat Xs) :
    ∃ X : NaturalCat Xs, Nonempty (OrthDecomp (naturalDagger Xs) X n A) := by
  obtain ⟨X, O, hO⟩ := sums n (fun j => (A j).obj)
  refine ⟨⟨X⟩, ⟨{ ι := fun j => ⟨O.ι j, fun x => hO j x⟩
                  iso := fun j => WideSubcategory.hom_ext _ (O.iso j)
                  orth := fun j k h => WideSubcategory.hom_ext _ (O.orth j k h)
                  total := WideSubcategory.hom_ext _ ?_ }⟩⟩
  exact (map_sum (valLinear (Xs := Xs) ⟨X⟩ ⟨X⟩) _ _).trans O.total

end SymPlGH.Decision.Spaces.Pair
