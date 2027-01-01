module

public import SymPlGH.Evaluation.Symmetric.VacuumBlocks
public import SymPlGH.Evaluation.Symmetric.SeparabilityCarriage

/-!
# The vacuum on one central letter (Lemma 15.17)

See Lemma 15.17 and its proof: `B` is a total-zero object of the symmetric family, with actual product `mu` and unit
`iota`, and `Z` is an actual even code whose points are the block units `p_i` (Lemma 15.16).

The vacuum is given on a letter `a` of a pair setup `U` by maps of the base category: a product
`μ : D a ⊗ D a ⟶ D a`, a unit `ι : 𝟙 ⟶ D a` and blocks `z_k : D a ⟶ D a`, each central for the
half-braidings of `U`. Read as maps of the self-adjoint ranges of central words on the range of the
identity of `a` (`letterMul`, `letterUnit`, `letterEnd`), the laws of the base category become the
laws there (`und` is faithful and carries the monoidal structure on identity ranges to that of the
base), and the half-braiding of `a` with itself becomes the symmetry. So the hypotheses of
`PairSetup.exists_fibre_gradedSimple_blocks` follow from: the five Frobenius laws of `(μ, ι)` in the
base, the equality of the two positive closures for every central endomorphism, the blocks
self-adjoint, central for the product on both sides and pairwise orthogonal, and the separability
morphism formed with the half-braiding `hb a (D a)` diagonal in the block units
(`PairSetup.exists_fibre_gradedSimple_letterBlocks`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces.Sharp
open SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Fibres SymPlGH.Tensor.Symmetry
open SymPlGH.Evaluation.Symmetric SymPlGH.Algebra.SuperStar

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {Λ : Type} {Zl : Λ → C}

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] IdempotentCompletion.symmetric

section Und

variable {Z : CentralLetters Zl d}

/-- Maps of central ranges are determined by their underlying maps. -/
theorem und_injective {X Y : CentralRanges Z} {f g : X ⟶ Y} (h : und f = und g) : f = g := by
  apply ObjectProperty.hom_ext; apply Karoubi.hom_ext; apply WideSubcategory.hom_ext
  exact h

/-- The underlying map of a composite is the composite. -/
theorem und_comp {X Y W : CentralRanges Z} (f : X ⟶ Y) (g : Y ⟶ W) :
    und (f ≫ g) = und f ≫ und g := rfl

/-- The underlying map of an identity is the projection. -/
theorem und_id (X : CentralRanges Z) : und (𝟙 X) = (X.obj.p.hom : real Zl X.obj.X.obj ⟶ real Zl X.obj.X.obj) := rfl

/-- The underlying map of `X ◁ g` is the tensor of the projection of `X` with the underlying map of
    `g`. -/
theorem und_whiskerLeft (X : CentralRanges Z) {Y W : CentralRanges Z} (g : Y ⟶ W) :
    und (X ◁ g) = MonoidalCategoryStruct.tensorHom (C := C) X.obj.p.hom (und g) := rfl

/-- The underlying map of `f ▷ W` is the tensor of the underlying map of `f` with the projection of
    `W`. -/
theorem und_whiskerRight {X Y : CentralRanges Z} (f : X ⟶ Y) (W : CentralRanges Z) :
    und (f ▷ W) = MonoidalCategoryStruct.tensorHom (C := C) (und f) W.obj.p.hom := rfl

/-- The underlying map of the inverse left unitor is the projection followed by the inverse left
    unitor. -/
theorem und_leftUnitor_inv (X : CentralRanges Z) :
    und (λ_ X).inv = CategoryStruct.comp (obj := C) X.obj.p.hom (λ_ (real Zl X.obj.X.obj)).inv := rfl

/-- The underlying map of the inverse right unitor is the projection followed by the inverse right
    unitor. -/
theorem und_rightUnitor_inv (X : CentralRanges Z) :
    und (ρ_ X).inv = CategoryStruct.comp (obj := C) X.obj.p.hom (ρ_ (real Zl X.obj.X.obj)).inv := rfl

/-- The underlying map of the associator. -/
theorem und_associator (X Y W : CentralRanges Z) :
    und (α_ X Y W).hom = CategoryStruct.comp (obj := C)
      (MonoidalCategoryStruct.tensorHom (C := C)
        (MonoidalCategoryStruct.tensorHom (C := C) X.obj.p.hom Y.obj.p.hom) W.obj.p.hom)
      (α_ (real Zl X.obj.X.obj) (real Zl Y.obj.X.obj) (real Zl W.obj.X.obj)).hom := rfl

/-- The underlying map of the inverse associator. -/
theorem und_associator_inv (X Y W : CentralRanges Z) :
    und (α_ X Y W).inv = CategoryStruct.comp (obj := C)
      (MonoidalCategoryStruct.tensorHom (C := C) X.obj.p.hom
        (MonoidalCategoryStruct.tensorHom (C := C) Y.obj.p.hom W.obj.p.hom))
      (α_ (real Zl X.obj.X.obj) (real Zl Y.obj.X.obj) (real Zl W.obj.X.obj)).inv := rfl

/-- The underlying map of an adjoint is the adjoint. -/
theorem und_adjoint {X Y : CentralRanges Z} (f : X ⟶ Y) :
    und ((DaggerKaroubi.monoidalDagger (centralDagger Z)).adjoint f) = d.adjoint (und f) := rfl

/-- The projection of a tensor product of central ranges is the tensor of the projections. -/
theorem ranges_tensor_p (X Y : CentralRanges Z) :
    (X ⊗ Y).obj.p.hom = MonoidalCategoryStruct.tensorHom (C := C) X.obj.p.hom Y.obj.p.hom := rfl

/-- The underlying map of a sum is the sum. -/
theorem und_add {X Y : CentralRanges Z} (f g : X ⟶ Y) : und (f + g) = und f + und g := rfl

/-- The underlying map is homogeneous. -/
theorem und_smul {X Y : CentralRanges Z} (c : ℂ) (f : X ⟶ Y) : und (c • f) = c • und f := rfl

/-- The underlying map of zero is zero. -/
theorem und_zero {X Y : CentralRanges Z} : und (0 : X ⟶ Y) = 0 := rfl

end Und

namespace PairSetup

variable (U : PairSetup d Zl) (a : Λ)

/-- The projection of the letter object is the identity. -/
theorem letterObj_p :
    ((U.letterObj a).obj.p.hom : real Zl (U.letterObj a).obj.X.obj ⟶ real Zl (U.letterObj a).obj.X.obj) =
      𝟙 (real Zl (U.letterObj a).obj.X.obj) := rfl

/-- The projection of the unit range is the identity. -/
theorem tensorUnit_p :
    ((𝟙_ (CentralRanges U.Z)).obj.p.hom : real Zl (𝟙_ (CentralRanges U.Z)).obj.X.obj ⟶ _) =
      𝟙 (real Zl (𝟙_ (CentralRanges U.Z)).obj.X.obj) := rfl

/-- A central product on the letter `a`, read on its identity range. -/
def letterMul (f : Zl a ⊗ Zl a ⟶ Zl a)
    (hf : IsCentral U.Z (U := .tensor (.letter a) (.letter a)) (W := .letter a) f) :
    U.letterObj a ⊗ U.letterObj a ⟶ U.letterObj a :=
  ObjectProperty.homMk ⟨⟨f, hf⟩, by
    apply WideSubcategory.hom_ext
    rw [show (U.letterObj a ⊗ U.letterObj a).obj.p = 𝟙 _ from MonoidalCategory.id_tensorHom_id _ _]
    simp [PairSetup.letterObj]
    rfl⟩

/-- A central unit of the letter `a`, read on its identity range. -/
def letterUnit (f : 𝟙_ C ⟶ Zl a) (hf : IsCentral U.Z (U := .empty) (W := .letter a) f) :
    𝟙_ (CentralRanges U.Z) ⟶ U.letterObj a :=
  ObjectProperty.homMk ⟨⟨f, hf⟩, by
    apply WideSubcategory.hom_ext
    simp only [PairSetup.letterObj, Category.comp_id]
    exact Category.id_comp f⟩

/-- A central endomorphism of the letter `a`, read on its identity range. -/
def letterEnd (f : Zl a ⟶ Zl a) (hf : IsCentral U.Z (U := .letter a) (W := .letter a) f) :
    U.letterObj a ⟶ U.letterObj a :=
  ObjectProperty.homMk ⟨⟨f, hf⟩, by
    apply WideSubcategory.hom_ext
    simp only [PairSetup.letterObj, Category.comp_id]
    exact Category.id_comp f⟩

/-- The underlying map of the letter multiplication of `f` is `f`. -/
theorem und_letterMul (f : Zl a ⊗ Zl a ⟶ Zl a)
    (hf : IsCentral U.Z (U := .tensor (.letter a) (.letter a)) (W := .letter a) f) :
    und (U.letterMul a f hf) = f := rfl

/-- The underlying map of the letter unit of `f` is `f`. -/
theorem und_letterUnit (f : 𝟙_ C ⟶ Zl a) (hf : IsCentral U.Z (U := .empty) (W := .letter a) f) :
    und (U.letterUnit a f hf) = f := rfl

/-- The underlying map of the letter endomorphism of `f` is `f`. -/
theorem und_letterEnd (f : Zl a ⟶ Zl a) (hf : IsCentral U.Z (U := .letter a) (W := .letter a) f) :
    und (U.letterEnd a f hf) = f := rfl


end PairSetup

end SymPlGH.Decision.Spaces.Pair
