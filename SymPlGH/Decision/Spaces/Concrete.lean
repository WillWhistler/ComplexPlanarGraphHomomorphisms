module

public import SymPlGH.Decision.Spaces.Diagram
public import SymPlGH.Literature.CompactOpeningDagger
public import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# The generated maps on words as a monoidal dagger category

Lemma 43.1 (the joint calculation, the category of
generated maps). For an alphabet `F` the objects are words (`Obj F`) and the
morphisms from `X` to `Y` are the members of `F.homSpan X Y`. Composition is
the matrix product, the tensor product the Kronecker product, and the
associators and unitors the coordinate bijections. The adjoint is the
conjugate transpose (`monoidalDagger`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Decision.Spaces

open CategoryTheory MonoidalCategory
open scoped Matrix Kronecker
open OrderedCoordinateMatrix Word

/-- The words of an alphabet, as objects of its category of generated maps. -/
structure Obj {L : Type} (F : Alphabet L) where
  word : Word L

namespace Obj

variable {L : Type} {F : Alphabet L}

local notation "I[" X "]" => Index F.dim (Obj.word X)

instance : SmallCategory (Obj F) where
  Hom X Y := F.homSpan X.word Y.word
  id X := ⟨1, F.one_mem X.word⟩
  comp f g := ⟨g.1 * f.1, F.comp_mem f.2 g.2⟩
  id_comp f := Subtype.ext (Matrix.mul_one f.1)
  comp_id f := Subtype.ext (Matrix.one_mul f.1)
  assoc f g h := Subtype.ext (Matrix.mul_assoc h.1 g.1 f.1).symm

instance : Preadditive (Obj F) where
  homGroup X Y := inferInstanceAs (AddCommGroup (F.homSpan X.word Y.word))
  add_comp _ _ _ f g h := Subtype.ext (Matrix.mul_add h.1 f.1 g.1)
  comp_add _ _ _ f g h := Subtype.ext (Matrix.add_mul g.1 h.1 f.1)

instance : Linear ℂ (Obj F) where
  homModule X Y := inferInstanceAs (Module ℂ (F.homSpan X.word Y.word))
  smul_comp _ _ _ r f g := Subtype.ext (Matrix.mul_smul g.1 r f.1)
  comp_smul _ _ _ f r g := Subtype.ext (Matrix.smul_mul r g.1 f.1)

/-- The matrix of a morphism. -/
abbrev read {X Y : Obj F} (f : X ⟶ Y) : Mat F.dim X.word Y.word := f.1

/-- Reading maps of the concrete category as matrices is injective. -/
theorem read_injective {X Y : Obj F} : Function.Injective (read (X := X) (Y := Y)) :=
  Subtype.val_injective

/-- The matrix of an identity is the identity matrix. -/
@[simp] theorem read_id (X : Obj F) : read (𝟙 X) = 1 := rfl

/-- The matrix of a composite is the product of the matrices in reverse order. -/
@[simp] theorem read_comp {X Y Z : Obj F} (f : X ⟶ Y) (g : Y ⟶ Z) :
    read (f ≫ g) = read g * read f := rfl

/-- Reading maps as matrices is additive. -/
@[simp] theorem read_add {X Y : Obj F} (f g : X ⟶ Y) : read (f + g) = read f + read g := rfl

/-- Reading maps as matrices commutes with scalar multiplication. -/
@[simp] theorem read_smul {X Y : Obj F} (c : ℂ) (f : X ⟶ Y) : read (c • f) = c • read f := rfl

/-- The matrix of zero is zero. -/
@[simp] theorem read_zero {X Y : Obj F} : read (0 : X ⟶ Y) = 0 := rfl

/-- Reading maps as matrices commutes with finite sums. -/
@[simp] theorem read_sum {X Y : Obj F} {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y)) :
    read (∑ i ∈ s, f i) = ∑ i ∈ s, read (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, read_add, ih]

/-- A generated matrix as a morphism. -/
def ofMem {X Y : Obj F} (m : Mat F.dim X.word Y.word) (h : m ∈ F.homSpan X.word Y.word) :
    X ⟶ Y := ⟨m, h⟩

/-- The map built from a matrix in the span reads as that matrix. -/
@[simp] theorem read_ofMem {X Y : Obj F} (m : Mat F.dim X.word Y.word)
    (h : m ∈ F.homSpan X.word Y.word) : read (ofMem m h) = m := rfl

/-- Concatenate words. -/
def tensorObj (X Y : Obj F) : Obj F := ⟨.tensor X.word Y.word⟩

/-- The empty word. -/
def unitObj (F : Alphabet L) : Obj F := ⟨.empty⟩

/-- Juxtapose two morphisms. -/
def tensorHom {X Y Z W : Obj F} (f : X ⟶ Y) (g : Z ⟶ W) : tensorObj X Z ⟶ tensorObj Y W :=
  ⟨read f ⊗ₖ read g, F.tensor_mem f.2 g.2⟩

/-- The adjoint of a morphism. -/
def adjoint {X Y : Obj F} (f : X ⟶ Y) : Y ⟶ X := ⟨(read f)ᴴ, F.adjoint_mem f.2⟩

/-- The matrix of an adjoint is the conjugate transpose. -/
@[simp] theorem read_adjoint {X Y : Obj F} (f : X ⟶ Y) : read (adjoint f) = (read f)ᴴ := rfl

/-- A generated permutation matrix as an isomorphism, with inverse its adjoint. -/
def isoOfEquivRead {X Y : Obj F} (m : Mat F.dim X.word Y.word)
    (h : m ∈ F.homSpan X.word Y.word) (e : I[X] ≃ I[Y]) (he : m = ofEquiv e) : X ≅ Y where
  hom := ofMem m h
  inv := adjoint (ofMem m h)
  hom_inv_id := by
    apply read_injective
    change mᴴ * m = 1
    rw [he, ofEquiv_adj, ofEquiv_trans]
    rw [show e.trans e.symm = Equiv.refl _ from Equiv.ext fun x => e.symm_apply_apply x]
    exact ofEquiv_refl
  inv_hom_id := by
    apply read_injective
    change m * mᴴ = 1
    rw [he, ofEquiv_adj, ofEquiv_trans]
    rw [show e.symm.trans e = Equiv.refl _ from Equiv.ext fun x => e.apply_symm_apply x]
    exact ofEquiv_refl

/-- Rebracketing. -/
def assocIso (X Y Z : Obj F) : tensorObj (tensorObj X Y) Z ≅ tensorObj X (tensorObj Y Z) :=
  isoOfEquivRead _ (F.read_mem (.assoc X.word Y.word Z.word)) (Equiv.prodAssoc I[X] I[Y] I[Z]) rfl

/-- Remove the empty word on the left. -/
def leftUnitIso (X : Obj F) : tensorObj (unitObj F) X ≅ X :=
  isoOfEquivRead _ (F.read_mem (.unitL X.word)) (Equiv.uniqueProd I[X] Unit) rfl

/-- Remove the empty word on the right. -/
def rightUnitIso (X : Obj F) : tensorObj X (unitObj F) ≅ X :=
  isoOfEquivRead _ (F.read_mem (.unitR X.word)) (Equiv.prodUnique I[X] Unit) rfl

theorem Concrete.tensorHom_identity (X Y : Obj F) : tensorHom (𝟙 X) (𝟙 Y) = 𝟙 (tensorObj X Y) :=
  Subtype.ext Matrix.one_kronecker_one
open Concrete

theorem tensorHom_comp' {X Y Z U V W : Obj F} (f : X ⟶ Y) (g : Y ⟶ Z)
    (p : U ⟶ V) (q : V ⟶ W) :
    tensorHom (f ≫ g) (p ≫ q) = tensorHom f p ≫ tensorHom g q := by
  apply read_injective
  change ((read g * read f) ⊗ₖ (read q * read p)) = (read g ⊗ₖ read q) * (read f ⊗ₖ read p)
  rw [Matrix.mul_kronecker_mul]

theorem Concrete.assocIso_natural {X X' Y Y' Z Z' : Obj F} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    tensorHom (tensorHom f g) h ≫ (assocIso X' Y' Z').hom =
      (assocIso X Y Z).hom ≫ tensorHom f (tensorHom g h) := by
  apply read_injective
  change ofEquiv (Equiv.prodAssoc I[X'] I[Y'] I[Z']) * ((read f ⊗ₖ read g) ⊗ₖ read h) =
    (read f ⊗ₖ (read g ⊗ₖ read h)) * ofEquiv (Equiv.prodAssoc I[X] I[Y] I[Z])
  rw [ofEquiv_mul, mul_ofEquiv]
  ext ⟨x, y, z⟩ ⟨⟨u, v⟩, w⟩
  exact mul_assoc _ _ _

theorem Concrete.leftUnitIso_natural {X Y : Obj F} (f : X ⟶ Y) :
    tensorHom (𝟙 (unitObj F)) f ≫ (leftUnitIso Y).hom = (leftUnitIso X).hom ≫ f := by
  apply read_injective
  change ofEquiv (Equiv.uniqueProd I[Y] Unit) * ((1 : Matrix Unit Unit ℂ) ⊗ₖ read f) =
    read f * ofEquiv (Equiv.uniqueProd I[X] Unit)
  rw [ofEquiv_mul, mul_ofEquiv]
  ext y ⟨u, x⟩
  cases u
  change (1 : Matrix Unit Unit ℂ) () () * read f y x = read f y x
  rw [Matrix.one_apply_eq, one_mul]

theorem Concrete.rightUnitIso_natural {X Y : Obj F} (f : X ⟶ Y) :
    tensorHom f (𝟙 (unitObj F)) ≫ (rightUnitIso Y).hom = (rightUnitIso X).hom ≫ f := by
  apply read_injective
  change ofEquiv (Equiv.prodUnique I[Y] Unit) * (read f ⊗ₖ (1 : Matrix Unit Unit ℂ)) =
    read f * ofEquiv (Equiv.prodUnique I[X] Unit)
  rw [ofEquiv_mul, mul_ofEquiv]
  ext y ⟨x, u⟩
  cases u
  change read f y x * (1 : Matrix Unit Unit ℂ) () () = read f y x
  rw [Matrix.one_apply_eq, mul_one]

instance : MonoidalCategoryStruct (Obj F) where
  tensorObj := tensorObj
  whiskerLeft := fun X {_ _} f => tensorHom (𝟙 X) f
  whiskerRight := fun {_ _} f Y => tensorHom f (𝟙 Y)
  tensorHom := tensorHom
  tensorUnit := unitObj F
  associator := assocIso
  leftUnitor := leftUnitIso
  rightUnitor := rightUnitIso

instance : MonoidalCategory (Obj F) :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := tensorHom_identity)
    (id_tensorHom := fun _ {_ _} _ => rfl)
    (tensorHom_id := fun {_ _} _ _ => rfl)
    (tensorHom_comp_tensorHom := fun {_ _ _ _ _ _} f₁ f₂ g₁ g₂ => (tensorHom_comp' f₁ g₁ f₂ g₂).symm)
    (associator_naturality := assocIso_natural)
    (leftUnitor_naturality := leftUnitIso_natural)
    (rightUnitor_naturality := rightUnitIso_natural)
    (pentagon := fun W X Y Z => by
      apply read_injective
      change (((1 : Matrix I[W] I[W] ℂ) ⊗ₖ ofEquiv (Equiv.prodAssoc I[X] I[Y] I[Z])) *
          ofEquiv (Equiv.prodAssoc I[W] (I[X] × I[Y]) I[Z])) *
          (ofEquiv (Equiv.prodAssoc I[W] I[X] I[Y]) ⊗ₖ (1 : Matrix I[Z] I[Z] ℂ)) =
        ofEquiv (Equiv.prodAssoc I[W] I[X] (I[Y] × I[Z])) *
          ofEquiv (Equiv.prodAssoc (I[W] × I[X]) I[Y] I[Z])
      rw [← ofEquiv_refl (X := I[W]), ← ofEquiv_refl (X := I[Z]), ofEquiv_prod, ofEquiv_prod,
        ofEquiv_trans, ofEquiv_trans, ofEquiv_trans]
      rfl)
    (triangle := fun X Y => by
      apply read_injective
      change ((1 : Matrix I[X] I[X] ℂ) ⊗ₖ ofEquiv (Equiv.uniqueProd I[Y] Unit)) *
          ofEquiv (Equiv.prodAssoc I[X] Unit I[Y]) =
        ofEquiv (Equiv.prodUnique I[X] Unit) ⊗ₖ (1 : Matrix I[Y] I[Y] ℂ)
      rw [← ofEquiv_refl (X := I[X]), ← ofEquiv_refl (X := I[Y]), ofEquiv_prod, ofEquiv_prod,
        ofEquiv_trans]
      rfl)

/-- The forward map of the isomorphism of an equivalence matrix reads as that matrix. -/
@[simp] theorem read_isoOfEquivRead_hom {X Y : Obj F} (m : Mat F.dim X.word Y.word)
    (h : m ∈ F.homSpan X.word Y.word) (e : I[X] ≃ I[Y]) (he : m = ofEquiv e) :
    read (isoOfEquivRead m h e he).hom = m := rfl

/-- The inverse of the isomorphism of an equivalence matrix reads as the matrix of the inverse
    equivalence. -/
@[simp] theorem read_isoOfEquivRead_inv {X Y : Obj F} (m : Mat F.dim X.word Y.word)
    (h : m ∈ F.homSpan X.word Y.word) (e : I[X] ≃ I[Y]) (he : m = ofEquiv e) :
    read (isoOfEquivRead m h e he).inv = ofEquiv e.symm := by
  change mᴴ = _
  rw [he, ofEquiv_adj]

/-- The word of a tensor of objects is the tensor of the words. -/
@[simp] theorem tensorObj_word (X Y : Obj F) : (X ⊗ Y).word = .tensor X.word Y.word := rfl

/-- The tensor unit has the empty word. -/
@[simp] theorem unit_word : (𝟙_ (Obj F)).word = .empty := rfl

/-- The matrix of a tensor of maps is the Kronecker product. -/
@[simp] theorem read_tensorHom {X Y Z W : Obj F} (f : X ⟶ Y) (g : Z ⟶ W) :
    read (f ⊗ₘ g) = read f ⊗ₖ read g := rfl

/-- The matrix of `X ◁ f` is the identity Kronecker the matrix of `f`. -/
@[simp] theorem read_whiskerLeft (X : Obj F) {Y Z : Obj F} (f : Y ⟶ Z) :
    read (X ◁ f) = (1 : Matrix I[X] I[X] ℂ) ⊗ₖ read f := rfl

/-- The matrix of `f ▷ Z` is the matrix of `f` Kronecker the identity. -/
@[simp] theorem read_whiskerRight {X Y : Obj F} (f : X ⟶ Y) (Z : Obj F) :
    read (f ▷ Z) = read f ⊗ₖ (1 : Matrix I[Z] I[Z] ℂ) := rfl

/-- The matrix of the associator is the permutation matrix of the product associator. -/
@[simp] theorem read_associator_hom (X Y Z : Obj F) :
    read (α_ X Y Z).hom = ofEquiv (Equiv.prodAssoc I[X] I[Y] I[Z]) := rfl

/-- The matrix of the inverse associator is the permutation matrix of the inverse product
    associator. -/
@[simp] theorem read_associator_inv (X Y Z : Obj F) :
    read (α_ X Y Z).inv = ofEquiv (Equiv.prodAssoc I[X] I[Y] I[Z]).symm := by
  change (ofEquiv (Equiv.prodAssoc I[X] I[Y] I[Z]))ᴴ = _
  exact ofEquiv_adj _

/-- The matrix of the left unitor is the permutation matrix of `Unit × X ≃ X`. -/
@[simp] theorem read_leftUnitor_hom (X : Obj F) :
    read (λ_ X).hom = ofEquiv (Equiv.uniqueProd I[X] Unit) := rfl

/-- The matrix of the inverse left unitor is the permutation matrix of `X ≃ Unit × X`. -/
@[simp] theorem read_leftUnitor_inv (X : Obj F) :
    read (λ_ X).inv = ofEquiv (Equiv.uniqueProd I[X] Unit).symm := by
  change (ofEquiv (Equiv.uniqueProd I[X] Unit))ᴴ = _
  exact ofEquiv_adj _

/-- The matrix of the right unitor is the permutation matrix of `X × Unit ≃ X`. -/
@[simp] theorem read_rightUnitor_hom (X : Obj F) :
    read (ρ_ X).hom = ofEquiv (Equiv.prodUnique I[X] Unit) := rfl

/-- The matrix of the inverse right unitor is the permutation matrix of `X ≃ X × Unit`. -/
@[simp] theorem read_rightUnitor_inv (X : Obj F) :
    read (ρ_ X).inv = ofEquiv (Equiv.prodUnique I[X] Unit).symm := by
  change (ofEquiv (Equiv.prodUnique I[X] Unit))ᴴ = _
  exact ofEquiv_adj _

instance : MonoidalPreadditive (Obj F) where
  whiskerLeft_zero := fun {X Y Z} => by
    apply read_injective
    exact Matrix.kronecker_zero _
  zero_whiskerRight := fun {X Y Z} => by
    apply read_injective
    exact Matrix.zero_kronecker _
  whiskerLeft_add := fun {X Y Z} f g => by
    apply read_injective
    exact Matrix.kronecker_add _ (read f) (read g)
  add_whiskerRight := fun {X Y Z} f g => by
    apply read_injective
    exact Matrix.add_kronecker (read f) (read g) _

instance : MonoidalLinear ℂ (Obj F) where
  whiskerLeft_smul := fun {X Y Z} c f => by
    apply read_injective
    exact Matrix.kronecker_smul c _ (read f)
  smul_whiskerRight := fun c {X Y} f Z => by
    apply read_injective
    exact Matrix.smul_kronecker c (read f) _

variable (F) in
/-- The conjugate transpose as the dagger of the category of generated maps. -/
def complexDagger : ComplexDagger (Obj F) where
  adjoint := fun {X Y} =>
    { toFun := adjoint
      map_add' := fun f g => read_injective (Matrix.conjTranspose_add (read f) (read g))
      map_smul' := fun r f => read_injective (Matrix.conjTranspose_smul r (read f)) }
  adjoint_adjoint f := read_injective (Matrix.conjTranspose_conjTranspose (read f))
  adjoint_comp f g := read_injective (Matrix.conjTranspose_mul (read g) (read f))
  adjoint_id X := by
    apply read_injective
    change ((1 : Matrix I[X] I[X] ℂ))ᴴ = 1
    exact Matrix.conjTranspose_one

variable (F) in
/-- The dagger is monoidal. -/
def monoidalDagger : MonoidalDagger (Obj F) where
  toComplexDagger := complexDagger F
  adjoint_whiskerLeft X {Y Z} f := by
    apply read_injective
    change ((1 : Matrix I[X] I[X] ℂ) ⊗ₖ read f)ᴴ = 1 ⊗ₖ (read f)ᴴ
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  adjoint_whiskerRight {X Y} f Z := by
    apply read_injective
    change ((read f) ⊗ₖ (1 : Matrix I[Z] I[Z] ℂ))ᴴ = (read f)ᴴ ⊗ₖ 1
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  adjoint_associator _ _ _ := rfl
  adjoint_leftUnitor _ := rfl
  adjoint_rightUnitor _ := rfl

/-- The matrix of the dagger is the conjugate transpose. -/
@[simp] theorem read_dagger {X Y : Obj F} (f : X ⟶ Y) :
    read ((monoidalDagger F).adjoint f) = (read f)ᴴ := rfl

end Obj

end SymPlGH.Decision.Spaces
