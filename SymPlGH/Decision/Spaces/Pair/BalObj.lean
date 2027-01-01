module

public import SymPlGH.Evaluation.Odd.Chains.BimRealization

/-!
# The balanced word category

Section 43: words in finitely many letters, each a bimodule over the reference `K`,
with the balanced product. The objects of `BalObj A` are words; the maps are those of the
bimodules over the reference between the iterated balanced products of the letters, the empty
word standing for the reference itself (`balTree`). The tensor product is the concatenation of
words, and all structure maps are those of the balanced product.

The flat reading `bflat` writes a map in the Kronecker coordinates of the letters of its words,
the empty word contributing the coordinates of the reference: identities become the products of
the balancing projections at the joins (`bflat_id`), tensor products become Kronecker products
cut down by these projections (`bflat_tensor`), the associator becomes the permutation of the
coordinates (`bflat_associator`) and the unitors become the actions (`bflat_leftUnitor`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory Matrix
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat OrderedCoordinateMatrix
open scoped Kronecker

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {L : Type}

/-- The bracketing of bimodules of a word: the empty word is the reference. -/
@[reducible] def balTree (A : L → BimCat F) : Word L → BimTree F
  | .empty => .leaf (unitObj F)
  | .letter a => .leaf (A a)
  | .tensor X Y => .node (balTree A X) (balTree A Y)

/-- **The balanced word category**: words in letters that are bimodules over the reference. -/
structure BalObj (A : L → BimCat F) where
  word : Word L

namespace BalObj

variable {A : L → BimCat F}

/-- The iterated balanced product of the letters of an object. -/
abbrev bo (X : BalObj A) : BimCat F := BimTree.obj (balTree A X.word)

/-- The category structure on `BalObj A`. -/
instance balCategory : Category (BalObj A) where
  Hom X Y := X.bo ⟶ Y.bo
  id X := 𝟙 X.bo
  comp f g := f ≫ g
  id_comp f := Category.id_comp (obj := BimCat F) f
  comp_id f := Category.comp_id (obj := BimCat F) f
  assoc f g h := Category.assoc (obj := BimCat F) f g h

/-- The map of bimodules of a map. -/
abbrev hom {X Y : BalObj A} (f : X ⟶ Y) : X.bo ⟶ Y.bo := f

/-- An isomorphism of the balanced products as an isomorphism of words. -/
def liftIso {X Y : BalObj A} (e : X.bo ≅ Y.bo) : X ≅ Y :=
  ⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩

/-- `BalObj A` is a preadditive category. -/
instance balPreadditive : Preadditive (BalObj A) where
  homGroup X Y := inferInstanceAs (AddCommGroup (X.bo ⟶ Y.bo))
  add_comp _ _ _ f g h := Preadditive.add_comp (C := BimCat F) _ _ _ f g h
  comp_add _ _ _ f g h := Preadditive.comp_add (C := BimCat F) _ _ _ f g h

/-- `BalObj A` is a `ℂ`-linear category. -/
instance balLinear : Linear ℂ (BalObj A) where
  homModule X Y := inferInstanceAs (Module ℂ (X.bo ⟶ Y.bo))
  smul_comp _ _ _ r f g := Linear.smul_comp (C := BimCat F) _ _ _ r f g
  comp_smul _ _ _ f r g := Linear.comp_smul (C := BimCat F) _ _ _ f r g

/-- The tensor product, unit and structure morphisms on `BalObj A`. -/
instance balMonoidalStruct : MonoidalCategoryStruct (BalObj A) where
  tensorObj X Y := ⟨X.word.tensor Y.word⟩
  whiskerLeft X _ _ f := X.bo ◁ hom f
  whiskerRight f Y := hom f ▷ Y.bo
  tensorHom f g := hom f ⊗ₘ hom g
  tensorUnit := ⟨.empty⟩
  associator X Y Z := liftIso (α_ X.bo Y.bo Z.bo)
  leftUnitor X := liftIso (λ_ X.bo)
  rightUnitor X := liftIso (ρ_ X.bo)

/-- The monoidal structure on `BalObj A`. -/
instance balMonoidal : MonoidalCategory (BalObj A) where
  tensorHom_def f g := MonoidalCategory.tensorHom_def (C := BimCat F) f g
  id_tensorHom_id X Y := MonoidalCategory.id_tensorHom_id (C := BimCat F) X.bo Y.bo
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ :=
    MonoidalCategory.tensorHom_comp_tensorHom (C := BimCat F) f₁ f₂ g₁ g₂
  whiskerLeft_id X Y := MonoidalCategory.whiskerLeft_id (C := BimCat F) X.bo Y.bo
  id_whiskerRight X Y := MonoidalCategory.id_whiskerRight (C := BimCat F) X.bo Y.bo
  associator_naturality f₁ f₂ f₃ :=
    MonoidalCategory.associator_naturality (C := BimCat F) f₁ f₂ f₃
  leftUnitor_naturality f := MonoidalCategory.leftUnitor_naturality (C := BimCat F) f
  rightUnitor_naturality f := MonoidalCategory.rightUnitor_naturality (C := BimCat F) f
  pentagon W X Y Z := MonoidalCategory.pentagon (C := BimCat F) W.bo X.bo Y.bo Z.bo
  triangle X Y := MonoidalCategory.triangle (C := BimCat F) X.bo Y.bo

/-- The tensor product on `BalObj A` is additive in each variable. -/
instance balMonoidalPreadditive : MonoidalPreadditive (BalObj A) where
  whiskerLeft_zero := MonoidalPreadditive.whiskerLeft_zero (C := BimCat F)
  zero_whiskerRight := MonoidalPreadditive.zero_whiskerRight (C := BimCat F)
  whiskerLeft_add := MonoidalPreadditive.whiskerLeft_add (C := BimCat F)
  add_whiskerRight := MonoidalPreadditive.add_whiskerRight (C := BimCat F)

/-- The tensor product on `BalObj A` is `ℂ`-linear in each variable. -/
instance balMonoidalLinear : MonoidalLinear ℂ (BalObj A) where
  whiskerLeft_smul X _ _ r f := MonoidalLinear.whiskerLeft_smul (C := BimCat F) X.bo r f
  smul_whiskerRight r _ _ f X := MonoidalLinear.smul_whiskerRight (C := BimCat F) r f X.bo

variable (A) in
/-- **The adjoint of the balanced word category**: the conjugate transpose. -/
def monoidalDagger : SymPlGH.MonoidalDagger (BalObj A) where
  adjoint {X Y} := (bimMonoidalDagger (F := F)).adjoint (X := X.bo) (Y := Y.bo)
  adjoint_adjoint f := (bimMonoidalDagger (F := F)).adjoint_adjoint f
  adjoint_comp f g := (bimMonoidalDagger (F := F)).adjoint_comp f g
  adjoint_id X := (bimMonoidalDagger (F := F)).adjoint_id X.bo
  adjoint_whiskerLeft X _ _ f := (bimMonoidalDagger (F := F)).adjoint_whiskerLeft X.bo f
  adjoint_whiskerRight f X := (bimMonoidalDagger (F := F)).adjoint_whiskerRight f X.bo
  adjoint_associator X Y Z := (bimMonoidalDagger (F := F)).adjoint_associator X.bo Y.bo Z.bo
  adjoint_leftUnitor X := (bimMonoidalDagger (F := F)).adjoint_leftUnitor X.bo
  adjoint_rightUnitor X := (bimMonoidalDagger (F := F)).adjoint_rightUnitor X.bo

end BalObj

end SymPlGH.Decision.Spaces.Pair
