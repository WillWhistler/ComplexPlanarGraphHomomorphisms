module

public import SymPlGH.Evaluation.Odd.Chains.BimTwist
public import SymPlGH.Evaluation.Odd.Chains.BimDim

@[expose] public section

attribute [local simp] Function.swap

/-!
# The category of twisted correspondences

See Lemma 13.27.

For a star automorphism `a` of the reference, the objects of `BimCat.Twisted F a` are triples `(X, X', u)` of two
bimodules over the reference and a unitary `u` from `X` to `X'` twisted by `a`; its maps are the pairs `(f, f')` of
maps of bimodules with `u' f = f' u` (`Twisted.Hom`). Composition, sums, scalars, the balanced product (on the
chosen balanced coordinates of both components, with the compressed `u ⊗ v`), the unit (with the matrix of `a`), the
associator, the unitors and the adjoint are taken componentwise; they are maps of twisted correspondences because
twisted unitaries are natural for each of them (`TwistIso.tensorHom_comm`, `TwistIso.associator_comm`,
`TwistIso.leftUnitor_comm`, `TwistIso.rightUnitor_comm`, `TwistIso.adj_comm`). Every law is the pair of the laws of
the bimodules (`Twisted.Hom.ext`), so `Twisted F a` is a `ℂ`-linear monoidal category (`Twisted.monoidal`) with a
monoidal dagger (`Twisted.monoidalDagger`) and the dimension of the first component (`Twisted.dimData`). The two
projections (`Twisted.fstFunctor`, `Twisted.sndFunctor`) are strict: the components of composites, sums, scalars,
adjoints, balanced products, associators and unitors are, by definition, those of the components.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory Matrix
open scoped Kronecker

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K]

namespace BimCat

/-- **Twisted correspondences** (Lemma 13.27): two bimodules over the reference with a unitary twisted by `a`. -/
structure Twisted (F : RefFrobenius K) (a : K ≃⋆ₐ[ℂ] K) : Type 1 where
  fst : BimCat F
  snd : BimCat F
  u : TwistIso a fst snd

namespace Twisted

variable {F : RefFrobenius K} {a : K ≃⋆ₐ[ℂ] K}

/-- **A map of twisted correspondences**: maps of both components intertwined by the twisted unitaries. -/
@[ext]
structure Hom (X Y : Twisted F a) where
  fst : X.fst ⟶ Y.fst
  snd : X.snd ⟶ Y.snd
  comm : Y.u.U * mat fst = mat snd * X.u.U

/-- The category structure on `Twisted F a`. -/
instance category : Category (Twisted F a) where
  Hom := Hom
  id X := ⟨𝟙 X.fst, 𝟙 X.snd, by rw [mat_id, mat_id, Matrix.mul_one, Matrix.one_mul]⟩
  comp f g := ⟨f.fst ≫ g.fst, f.snd ≫ g.snd, by
    rw [mat_comp, mat_comp, ← Matrix.mul_assoc, g.comm, Matrix.mul_assoc, f.comm, ← Matrix.mul_assoc]⟩
  id_comp f := Hom.ext (Category.id_comp f.fst) (Category.id_comp f.snd)
  comp_id f := Hom.ext (Category.comp_id f.fst) (Category.comp_id f.snd)
  assoc f g h := Hom.ext (Category.assoc f.fst g.fst h.fst) (Category.assoc f.snd g.snd h.snd)

/-- Maps of twisted correspondences are equal when both components are. -/
theorem hom_ext {X Y : Twisted F a} {f g : X ⟶ Y} (h₁ : f.fst = g.fst) (h₂ : f.snd = g.snd) : f = g :=
  Hom.ext h₁ h₂

/-- The first component of an identity twisted map is the identity. -/
@[simp] theorem id_fst (X : Twisted F a) : (𝟙 X : X ⟶ X).fst = 𝟙 X.fst := rfl
/-- The second component of an identity twisted map is the identity. -/
@[simp] theorem id_snd (X : Twisted F a) : (𝟙 X : X ⟶ X).snd = 𝟙 X.snd := rfl
/-- The first component of a composite twisted map is the composite of the first components. -/
@[simp] theorem comp_fst {X Y Z : Twisted F a} (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).fst = f.fst ≫ g.fst := rfl
/-- The second component of a composite twisted map is the composite of the second components. -/
@[simp] theorem comp_snd {X Y Z : Twisted F a} (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).snd = f.snd ≫ g.snd := rfl

section Linear

variable (X Y : Twisted F a)

/-- The zero of `X ⟶ Y`. -/
instance homZero : Zero (X ⟶ Y) := ⟨⟨0, 0, by rw [mat_zero, mat_zero, Matrix.mul_zero, Matrix.zero_mul]⟩⟩

/-- Addition on `X ⟶ Y`. -/
instance homAdd : Add (X ⟶ Y) :=
  ⟨fun f g => ⟨f.fst + g.fst, f.snd + g.snd, by
    rw [mat_add, mat_add, Matrix.mul_add, Matrix.add_mul, f.comm, g.comm]⟩⟩

/-- Negation on `X ⟶ Y`. -/
instance homNeg : Neg (X ⟶ Y) :=
  ⟨fun f => ⟨-f.fst, -f.snd, by
    change Y.u.U * (-mat f.fst) = -mat f.snd * X.u.U
    rw [Matrix.mul_neg, Matrix.neg_mul, f.comm]⟩⟩

/-- Subtraction on `X ⟶ Y`. -/
instance homSub : Sub (X ⟶ Y) :=
  ⟨fun f g => ⟨f.fst - g.fst, f.snd - g.snd, by
    change Y.u.U * (mat f.fst - mat g.fst) = (mat f.snd - mat g.snd) * X.u.U
    rw [Matrix.mul_sub, Matrix.sub_mul, f.comm, g.comm]⟩⟩

/-- Scalar multiplication by `ℂ` on `X ⟶ Y`. -/
instance homSMul : SMul ℂ (X ⟶ Y) :=
  ⟨fun c f => ⟨c • f.fst, c • f.snd, by
    rw [mat_smul, mat_smul, Matrix.mul_smul, Matrix.smul_mul, f.comm]⟩⟩

/-- Scalar multiplication by `ℕ` on `X ⟶ Y`. -/
instance homNSMul : SMul ℕ (X ⟶ Y) :=
  ⟨fun n f => ⟨n • f.fst, n • f.snd, by
    change Y.u.U * (n • mat f.fst) = (n • mat f.snd) * X.u.U
    rw [Matrix.mul_smul, Matrix.smul_mul, f.comm]⟩⟩

/-- Scalar multiplication by `ℤ` on `X ⟶ Y`. -/
instance homZSMul : SMul ℤ (X ⟶ Y) :=
  ⟨fun n f => ⟨n • f.fst, n • f.snd, by
    change Y.u.U * (n • mat f.fst) = (n • mat f.snd) * X.u.U
    rw [Matrix.mul_smul, Matrix.smul_mul, f.comm]⟩⟩

/-- Twisted maps are determined by their two components. -/
theorem pair_injective :
    Function.Injective (fun f : X ⟶ Y => ((f.fst, f.snd) : (X.fst ⟶ Y.fst) × (X.snd ⟶ Y.snd))) :=
  fun _ _ h => Hom.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- The additive group structure on `X ⟶ Y`. -/
instance homGroup : AddCommGroup (X ⟶ Y) :=
  Function.Injective.addCommGroup _ (pair_injective X Y) rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

/-- The two components of a map, as an additive map. -/
def toPair : (X ⟶ Y) →+ (X.fst ⟶ Y.fst) × (X.snd ⟶ Y.snd) where
  toFun f := (f.fst, f.snd)
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The `ℂ`-module structure on `X ⟶ Y`. -/
instance homModule : Module ℂ (X ⟶ Y) :=
  Function.Injective.module ℂ (toPair X Y) (pair_injective X Y) (fun _ _ => rfl)

/-- `Twisted F a` is a preadditive category. -/
instance preadditive : Preadditive (Twisted F a) where
  homGroup X Y := homGroup X Y
  add_comp _ _ _ f g h := Hom.ext (Preadditive.add_comp _ _ _ f.fst g.fst h.fst)
    (Preadditive.add_comp _ _ _ f.snd g.snd h.snd)
  comp_add _ _ _ f g h := Hom.ext (Preadditive.comp_add _ _ _ f.fst g.fst h.fst)
    (Preadditive.comp_add _ _ _ f.snd g.snd h.snd)

/-- `Twisted F a` is a `ℂ`-linear category. -/
instance linear : Linear ℂ (Twisted F a) where
  homModule X Y := homModule X Y
  smul_comp _ _ _ r f g := Hom.ext (Linear.smul_comp _ _ _ r f.fst g.fst) (Linear.smul_comp _ _ _ r f.snd g.snd)
  comp_smul _ _ _ f r g := Hom.ext (Linear.comp_smul _ _ _ f.fst r g.fst) (Linear.comp_smul _ _ _ f.snd r g.snd)

/-- The first component of a sum of twisted maps is the sum of the first components. -/
@[simp] theorem add_fst {X Y : Twisted F a} (f g : X ⟶ Y) : (f + g).fst = f.fst + g.fst := rfl
/-- The second component of a sum of twisted maps is the sum of the second components. -/
@[simp] theorem add_snd {X Y : Twisted F a} (f g : X ⟶ Y) : (f + g).snd = f.snd + g.snd := rfl
/-- The first component of a scalar multiple of a twisted map is the scalar multiple of the first
    component. -/
@[simp] theorem smul_fst {X Y : Twisted F a} (c : ℂ) (f : X ⟶ Y) : (c • f).fst = c • f.fst := rfl
/-- The second component of a scalar multiple of a twisted map is the scalar multiple of the second
    component. -/
@[simp] theorem smul_snd {X Y : Twisted F a} (c : ℂ) (f : X ⟶ Y) : (c • f).snd = c • f.snd := rfl
/-- The first component of the zero twisted map is zero. -/
@[simp] theorem zero_fst {X Y : Twisted F a} : (0 : X ⟶ Y).fst = 0 := rfl
/-- The second component of the zero twisted map is zero. -/
@[simp] theorem zero_snd {X Y : Twisted F a} : (0 : X ⟶ Y).snd = 0 := rfl

/-- The first component of a finite sum of twisted maps. -/
theorem sum_fst {X Y : Twisted F a} {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y)) :
    (∑ i ∈ s, f i).fst = ∑ i ∈ s, (f i).fst :=
  (congrArg Prod.fst (map_sum (toPair X Y) f s)).trans Prod.fst_sum

/-- The second component of a finite sum of twisted maps. -/
theorem sum_snd {X Y : Twisted F a} {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y)) :
    (∑ i ∈ s, f i).snd = ∑ i ∈ s, (f i).snd :=
  (congrArg Prod.snd (map_sum (toPair X Y) f s)).trans Prod.snd_sum

end Linear

/-- The adjoint of a map of twisted correspondences, componentwise. -/
def Hom.adj {X Y : Twisted F a} (f : X ⟶ Y) : Y ⟶ X :=
  ⟨BimCat.adj f.fst, BimCat.adj f.snd, TwistIso.adj_comm X.u Y.u f.comm⟩

/-- An isomorphism of twisted correspondences from a map with unitary components. -/
def isoOfUnitary {X Y : Twisted F a} (f : X ⟶ Y) (h₁ : f.fst ≫ BimCat.adj f.fst = 𝟙 _)
    (h₂ : BimCat.adj f.fst ≫ f.fst = 𝟙 _) (h₃ : f.snd ≫ BimCat.adj f.snd = 𝟙 _)
    (h₄ : BimCat.adj f.snd ≫ f.snd = 𝟙 _) : X ≅ Y where
  hom := f
  inv := Hom.adj f
  hom_inv_id := Hom.ext h₁ h₃
  inv_hom_id := Hom.ext h₂ h₄

/-- **The balanced product of twisted correspondences**, on the chosen balanced coordinates of both components. -/
def tensorObj (X Y : Twisted F a) : Twisted F a := ⟨X.fst ⊗ Y.fst, X.snd ⊗ Y.snd, X.u.tensor Y.u⟩

/-- The balanced product of maps of twisted correspondences. -/
def tensorHom {X₁ Y₁ X₂ Y₂ : Twisted F a} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    tensorObj X₁ X₂ ⟶ tensorObj Y₁ Y₂ :=
  ⟨f.fst ⊗ₘ g.fst, f.snd ⊗ₘ g.snd, TwistIso.tensorHom_comm X₁.u Y₁.u X₂.u Y₂.u f.comm g.comm⟩

/-- **The unit**: the reference with the matrix of `a`. -/
def unitObj : Twisted F a := ⟨𝟙_ (BimCat F), 𝟙_ (BimCat F), TwistIso.unit F a⟩

/-- **The associator**, componentwise. -/
def associatorIso (X Y Z : Twisted F a) : tensorObj (tensorObj X Y) Z ≅ tensorObj X (tensorObj Y Z) :=
  isoOfUnitary ⟨(α_ X.fst Y.fst Z.fst).hom, (α_ X.snd Y.snd Z.snd).hom, TwistIso.associator_comm X.u Y.u Z.u⟩
    (α_ X.fst Y.fst Z.fst).hom_inv_id (α_ X.fst Y.fst Z.fst).inv_hom_id (α_ X.snd Y.snd Z.snd).hom_inv_id
    (α_ X.snd Y.snd Z.snd).inv_hom_id

/-- **The left unitor**, componentwise. -/
def leftUnitorIso (X : Twisted F a) : tensorObj unitObj X ≅ X :=
  isoOfUnitary ⟨(λ_ X.fst).hom, (λ_ X.snd).hom, TwistIso.leftUnitor_comm X.u⟩
    (λ_ X.fst).hom_inv_id (λ_ X.fst).inv_hom_id (λ_ X.snd).hom_inv_id (λ_ X.snd).inv_hom_id

/-- **The right unitor**, componentwise. -/
def rightUnitorIso (X : Twisted F a) : tensorObj X unitObj ≅ X :=
  isoOfUnitary ⟨(ρ_ X.fst).hom, (ρ_ X.snd).hom, TwistIso.rightUnitor_comm X.u⟩
    (ρ_ X.fst).hom_inv_id (ρ_ X.fst).inv_hom_id (ρ_ X.snd).hom_inv_id (ρ_ X.snd).inv_hom_id

/-- The tensor product, unit and structure morphisms on `Twisted F a`. -/
instance monoidalStruct : MonoidalCategoryStruct (Twisted F a) where
  tensorObj := tensorObj
  whiskerLeft X _ _ f := tensorHom (𝟙 X) f
  whiskerRight f Y := tensorHom f (𝟙 Y)
  tensorHom := tensorHom
  tensorUnit := unitObj
  associator := associatorIso
  leftUnitor := leftUnitorIso
  rightUnitor := rightUnitorIso

/-- **Twisted correspondences form a monoidal category**: every law is the pair of the laws of the bimodules. -/
instance monoidal : MonoidalCategory (Twisted F a) :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun X₁ X₂ => Hom.ext (BimCat.tensorHom_id X₁.fst X₂.fst)
      (BimCat.tensorHom_id X₁.snd X₂.snd))
    (id_tensorHom := fun _ _ _ _ => rfl)
    (tensorHom_id := fun _ _ => rfl)
    (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ =>
      Hom.ext (BimCat.tensorHom_comp f₁.fst g₁.fst f₂.fst g₂.fst).symm
        (BimCat.tensorHom_comp f₁.snd g₁.snd f₂.snd g₂.snd).symm)
    (associator_naturality := fun f₁ f₂ f₃ =>
      Hom.ext (BimCat.associator_naturality f₁.fst f₂.fst f₃.fst)
        (BimCat.associator_naturality f₁.snd f₂.snd f₃.snd))
    (leftUnitor_naturality := fun f =>
      Hom.ext (BimCat.leftUnitor_naturality f.fst) (BimCat.leftUnitor_naturality f.snd))
    (rightUnitor_naturality := fun f =>
      Hom.ext (BimCat.rightUnitor_naturality f.fst) (BimCat.rightUnitor_naturality f.snd))
    (pentagon := fun W X Y Z =>
      Hom.ext (BimCat.pentagon W.fst X.fst Y.fst Z.fst) (BimCat.pentagon W.snd X.snd Y.snd Z.snd))
    (triangle := fun X Y => Hom.ext (BimCat.triangle X.fst Y.fst) (BimCat.triangle X.snd Y.snd))

/-- The tensor product on `Twisted F a` is additive in each variable. -/
instance monoidalPreadditive : MonoidalPreadditive (Twisted F a) where
  whiskerLeft_zero := Hom.ext (BimHom.ext (tmat_zero_right _)) (BimHom.ext (tmat_zero_right _))
  zero_whiskerRight := Hom.ext (BimHom.ext (tmat_zero_left _)) (BimHom.ext (tmat_zero_left _))
  whiskerLeft_add f g := Hom.ext (BimHom.ext (tmat_add_right _ f.fst.mat g.fst.mat))
    (BimHom.ext (tmat_add_right _ f.snd.mat g.snd.mat))
  add_whiskerRight f g := Hom.ext (BimHom.ext (tmat_add_left f.fst.mat g.fst.mat _))
    (BimHom.ext (tmat_add_left f.snd.mat g.snd.mat _))

/-- The tensor product on `Twisted F a` is `ℂ`-linear in each variable. -/
instance monoidalLinear : MonoidalLinear ℂ (Twisted F a) where
  whiskerLeft_smul _ _ _ r f := Hom.ext (BimHom.ext (tmat_smul_right r _ f.fst.mat))
    (BimHom.ext (tmat_smul_right r _ f.snd.mat))
  smul_whiskerRight r _ _ f _ := Hom.ext (BimHom.ext (tmat_smul_left r f.fst.mat _))
    (BimHom.ext (tmat_smul_left r f.snd.mat _))

/-- **The monoidal dagger of twisted correspondences**: the componentwise conjugate transpose. -/
def monoidalDagger : SymPlGH.MonoidalDagger (Twisted F a) where
  adjoint :=
    { toFun := Hom.adj
      map_add' := fun f g => Hom.ext (BimHom.ext (conjTranspose_add f.fst.mat g.fst.mat))
        (BimHom.ext (conjTranspose_add f.snd.mat g.snd.mat))
      map_smul' := fun c f => Hom.ext (BimHom.ext (conjTranspose_smul c f.fst.mat))
        (BimHom.ext (conjTranspose_smul c f.snd.mat)) }
  adjoint_adjoint f := Hom.ext (BimHom.ext (conjTranspose_conjTranspose f.fst.mat))
    (BimHom.ext (conjTranspose_conjTranspose f.snd.mat))
  adjoint_comp f g := Hom.ext (BimHom.ext (conjTranspose_mul g.fst.mat f.fst.mat))
    (BimHom.ext (conjTranspose_mul g.snd.mat f.snd.mat))
  adjoint_id _ := Hom.ext (BimHom.ext conjTranspose_one) (BimHom.ext conjTranspose_one)
  adjoint_whiskerLeft X _ _ f := Hom.ext (bimMonoidalDagger.adjoint_whiskerLeft X.fst f.fst)
    (bimMonoidalDagger.adjoint_whiskerLeft X.snd f.snd)
  adjoint_whiskerRight f X := Hom.ext (bimMonoidalDagger.adjoint_whiskerRight f.fst X.fst)
    (bimMonoidalDagger.adjoint_whiskerRight f.snd X.snd)
  adjoint_associator _ _ _ := rfl
  adjoint_leftUnitor _ := rfl
  adjoint_rightUnitor _ := rfl

section Components

variable {X Y X₁ Y₁ X₂ Y₂ Z : Twisted F a}

/-- The first component of a tensor of twisted objects is the tensor of the first components. -/
@[simp] theorem tensorObj_fst : (X ⊗ Y).fst = X.fst ⊗ Y.fst := rfl
/-- The second component of a tensor of twisted objects is the tensor of the second components. -/
@[simp] theorem tensorObj_snd : (X ⊗ Y).snd = X.snd ⊗ Y.snd := rfl
/-- The first component of the twisted unit is the unit bimodule. -/
@[simp] theorem unit_fst : (𝟙_ (Twisted F a)).fst = 𝟙_ (BimCat F) := rfl
/-- The second component of the twisted unit is the unit bimodule. -/
@[simp] theorem unit_snd : (𝟙_ (Twisted F a)).snd = 𝟙_ (BimCat F) := rfl
/-- The first component of a tensor of twisted maps is the tensor of the first components. -/
@[simp] theorem tensorHom_fst (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) : (f ⊗ₘ g).fst = f.fst ⊗ₘ g.fst := rfl
/-- The second component of a tensor of twisted maps is the tensor of the second components. -/
@[simp] theorem tensorHom_snd (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) : (f ⊗ₘ g).snd = f.snd ⊗ₘ g.snd := rfl
/-- The first component of a left whiskering is the left whiskering of the first components. -/
@[simp] theorem whiskerLeft_fst (f : Y ⟶ Z) : (X ◁ f).fst = X.fst ◁ f.fst := rfl
/-- The second component of a left whiskering is the left whiskering of the second components. -/
@[simp] theorem whiskerLeft_snd (f : Y ⟶ Z) : (X ◁ f).snd = X.snd ◁ f.snd := rfl
/-- The first component of a right whiskering is the right whiskering of the first components. -/
@[simp] theorem whiskerRight_fst (f : X ⟶ Y) : (f ▷ Z).fst = f.fst ▷ Z.fst := rfl
/-- The second component of a right whiskering is the right whiskering of the second components. -/
@[simp] theorem whiskerRight_snd (f : X ⟶ Y) : (f ▷ Z).snd = f.snd ▷ Z.snd := rfl
/-- The first component of the associator is the associator of the first components. -/
@[simp] theorem associator_hom_fst : (α_ X Y Z).hom.fst = (α_ X.fst Y.fst Z.fst).hom := rfl
/-- The second component of the associator is the associator of the second components. -/
@[simp] theorem associator_hom_snd : (α_ X Y Z).hom.snd = (α_ X.snd Y.snd Z.snd).hom := rfl
/-- The first component of the inverse associator is the inverse associator of the first
    components. -/
@[simp] theorem associator_inv_fst : (α_ X Y Z).inv.fst = (α_ X.fst Y.fst Z.fst).inv := rfl
/-- The second component of the inverse associator is the inverse associator of the second
    components. -/
@[simp] theorem associator_inv_snd : (α_ X Y Z).inv.snd = (α_ X.snd Y.snd Z.snd).inv := rfl
/-- The first component of the left unitor is the left unitor of the first component. -/
@[simp] theorem leftUnitor_hom_fst : (λ_ X).hom.fst = (λ_ X.fst).hom := rfl
/-- The second component of the left unitor is the left unitor of the second component. -/
@[simp] theorem leftUnitor_hom_snd : (λ_ X).hom.snd = (λ_ X.snd).hom := rfl
/-- The first component of the inverse left unitor is the inverse left unitor of the first
    component. -/
@[simp] theorem leftUnitor_inv_fst : (λ_ X).inv.fst = (λ_ X.fst).inv := rfl
/-- The second component of the inverse left unitor is the inverse left unitor of the second
    component. -/
@[simp] theorem leftUnitor_inv_snd : (λ_ X).inv.snd = (λ_ X.snd).inv := rfl
/-- The first component of the right unitor is the right unitor of the first component. -/
@[simp] theorem rightUnitor_hom_fst : (ρ_ X).hom.fst = (ρ_ X.fst).hom := rfl
/-- The second component of the right unitor is the right unitor of the second component. -/
@[simp] theorem rightUnitor_hom_snd : (ρ_ X).hom.snd = (ρ_ X.snd).hom := rfl
/-- The first component of the inverse right unitor is the inverse right unitor of the first
    component. -/
@[simp] theorem rightUnitor_inv_fst : (ρ_ X).inv.fst = (ρ_ X.fst).inv := rfl
/-- The second component of the inverse right unitor is the inverse right unitor of the second
    component. -/
@[simp] theorem rightUnitor_inv_snd : (ρ_ X).inv.snd = (ρ_ X.snd).inv := rfl
/-- The first component of an adjoint twisted map is the adjoint. -/
@[simp] theorem adjoint_fst (f : X ⟶ Y) : (monoidalDagger.adjoint f).fst = bimMonoidalDagger.adjoint f.fst := rfl
/-- The second component of an adjoint twisted map is the adjoint. -/
@[simp] theorem adjoint_snd (f : X ⟶ Y) : (monoidalDagger.adjoint f).snd = bimMonoidalDagger.adjoint f.snd := rfl

end Components

end Twisted

end BimCat

end SymPlGH.Evaluation.Odd.Chains
