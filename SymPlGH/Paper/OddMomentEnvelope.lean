module

public import SymPlGH.Decision.Spaces.Fibres.Concrete
public import SymPlGH.Decision.Spaces.Pair.TargetSums
public import SymPlGH.Core.Matrix.MatrixUnitaries

/-!
# The formal direct sums of a family of maps between strings

Section 43 takes the direct sums of strings formally (Lemma 43.6: "every string is the range of a projection of the
family on a finite sum of standard strings"). For an alphabet `F` an object of `Env F` is a finite family of words,
read as their direct sum; a map is a matrix of blocks, each block a generated map between the words (`homE`).
Composition is the matrix product, the tensor product of two families is the family of the products of their words
with the Kronecker product of the matrices (`kron`), and the adjoint is the conjugate transpose (`monoidalDagger`).

Every finite family of objects has an orthogonal sum (`hasOrthSums`), the trace is a faithful positive functional
(`traceRowState`), the maps are finite dimensional, the unit is scalar-simple (`unit_scalarSimple`), and the number
of coordinates is a size that is `1` at the unit, multiplicative and bounds the vectors (`card_idx_tensor`,
`finrank_unit_hom_le`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.OddMoment

open CategoryTheory MonoidalCategory
open scoped Matrix Kronecker
open OrderedCoordinateMatrix SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word
open SymPlGH.Tensor.Symmetry SymPlGH.CompactOpening
open scoped ComplexOrder

variable {L : Type} (F : Alphabet L)

/-- **A finite direct sum of words** of the alphabet `F`. -/
structure Env (F : Alphabet L) : Type 1 where
  ι : Type
  [fin : Fintype ι]
  [dec : DecidableEq ι]
  w : ι → Word L

attribute [instance] Env.fin Env.dec

namespace Env

variable {F}

/-- The coordinates of a direct sum of words. -/
abbrev Idx (X : Env F) : Type := Σ i : X.ι, Index F.dim (X.w i)

/-- The block of a matrix between two direct sums at a pair of summands. -/
def blk {X Y : Env F} (M : Matrix Y.Idx X.Idx ℂ) (i : Y.ι) (j : X.ι) : Mat F.dim (X.w j) (Y.w i) :=
  fun a b => M ⟨i, a⟩ ⟨j, b⟩

variable (F) in
/-- The maps between two direct sums: the matrices whose blocks are generated maps. -/
def homE (X Y : Env F) : Submodule ℂ (Matrix Y.Idx X.Idx ℂ) where
  carrier := {M | ∀ i j, blk M i j ∈ F.homSpan (X.w j) (Y.w i)}
  add_mem' := fun {a b} ha hb i j => (F.homSpan _ _).add_mem (ha i j) (hb i j)
  zero_mem' := fun i j => (F.homSpan _ _).zero_mem
  smul_mem' := fun c {a} ha i j => (F.homSpan _ _).smul_mem c (ha i j)

theorem mem_homE {X Y : Env F} {M : Matrix Y.Idx X.Idx ℂ} :
    M ∈ homE F X Y ↔ ∀ i j, blk M i j ∈ F.homSpan (X.w j) (Y.w i) := Iff.rfl

theorem blk_one_mem (X : Env F) : (1 : Matrix X.Idx X.Idx ℂ) ∈ homE F X X := by
  intro i j
  by_cases h : i = j
  · subst h
    have : blk (1 : Matrix X.Idx X.Idx ℂ) i i = 1 := by
      ext a b
      simp only [blk, Matrix.one_apply, Sigma.mk.inj_iff, heq_eq_eq, true_and]
    rw [this]; exact F.one_mem _
  · have : blk (1 : Matrix X.Idx X.Idx ℂ) i j = 0 := by
      ext a b
      simp [blk, Matrix.one_apply, h]
    rw [this]; exact (F.homSpan _ _).zero_mem

theorem blk_mul {X Y Z : Env F} (N : Matrix Z.Idx Y.Idx ℂ) (M : Matrix Y.Idx X.Idx ℂ) (i : Z.ι) (k : X.ι) :
    blk (N * M) i k = ∑ j, blk N i j * blk M j k := by
  ext a c
  simp only [blk, Matrix.mul_apply, Matrix.sum_apply]
  rw [Fintype.sum_sigma]

theorem mul_mem {X Y Z : Env F} {N : Matrix Z.Idx Y.Idx ℂ} {M : Matrix Y.Idx X.Idx ℂ}
    (hM : M ∈ homE F X Y) (hN : N ∈ homE F Y Z) : N * M ∈ homE F X Z := by
  intro i k
  rw [blk_mul]
  exact Submodule.sum_mem _ fun j _ => F.comp_mem (hM j k) (hN i j)

theorem conjTranspose_mem {X Y : Env F} {M : Matrix Y.Idx X.Idx ℂ} (hM : M ∈ homE F X Y) :
    Mᴴ ∈ homE F Y X := by
  intro i j
  have : blk Mᴴ i j = (blk M j i)ᴴ := by ext a b; rfl
  rw [this]; exact F.adjoint_mem (hM j i)

instance : Category (Env F) where
  Hom X Y := homE F X Y
  id X := ⟨1, blk_one_mem X⟩
  comp f g := ⟨g.1 * f.1, mul_mem f.2 g.2⟩
  id_comp f := Subtype.ext (Matrix.mul_one f.1)
  comp_id f := Subtype.ext (Matrix.one_mul f.1)
  assoc f g h := Subtype.ext (Matrix.mul_assoc h.1 g.1 f.1).symm

instance : Preadditive (Env F) where
  homGroup X Y := inferInstanceAs (AddCommGroup (homE F X Y))
  add_comp _ _ _ f g h := Subtype.ext (Matrix.mul_add h.1 f.1 g.1)
  comp_add _ _ _ f g h := Subtype.ext (Matrix.add_mul g.1 h.1 f.1)

instance : Linear ℂ (Env F) where
  homModule X Y := inferInstanceAs (Module ℂ (homE F X Y))
  smul_comp _ _ _ r f g := Subtype.ext (Matrix.mul_smul g.1 r f.1)
  comp_smul _ _ _ f r g := Subtype.ext (Matrix.smul_mul r g.1 f.1)

/-- The matrix of a map. -/
abbrev read {X Y : Env F} (f : X ⟶ Y) : Matrix Y.Idx X.Idx ℂ := f.1

theorem read_injective {X Y : Env F} : Function.Injective (read (X := X) (Y := Y)) :=
  Subtype.val_injective

@[simp] theorem read_id (X : Env F) : read (𝟙 X) = 1 := rfl

@[simp] theorem read_comp {X Y Z : Env F} (f : X ⟶ Y) (g : Y ⟶ Z) : read (f ≫ g) = read g * read f := rfl

@[simp] theorem read_add {X Y : Env F} (f g : X ⟶ Y) : read (f + g) = read f + read g := rfl

@[simp] theorem read_smul {X Y : Env F} (c : ℂ) (f : X ⟶ Y) : read (c • f) = c • read f := rfl

@[simp] theorem read_zero {X Y : Env F} : read (0 : X ⟶ Y) = 0 := rfl

@[simp] theorem read_sum {X Y : Env F} {κ : Type*} (s : Finset κ) (f : κ → (X ⟶ Y)) :
    read (∑ i ∈ s, f i) = ∑ i ∈ s, read (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, read_add, ih]

/-- A matrix with generated blocks as a map. -/
def ofMem {X Y : Env F} (m : Matrix Y.Idx X.Idx ℂ) (h : m ∈ homE F X Y) : X ⟶ Y := ⟨m, h⟩

@[simp] theorem read_ofMem {X Y : Env F} (m : Matrix Y.Idx X.Idx ℂ) (h : m ∈ homE F X Y) :
    read (ofMem m h) = m := rfl

/-! ### The tensor product -/

/-- The family of the products of the words of two families. -/
def tensorObj (X Y : Env F) : Env F := ⟨X.ι × Y.ι, fun p => .tensor (X.w p.1) (Y.w p.2)⟩

variable (F) in
/-- The family of the empty word alone. -/
def unitObj : Env F := ⟨Unit, fun _ => .empty⟩

/-- The coordinates of a product of two families. -/
def eprod (X Y : Env F) : X.Idx × Y.Idx ≃ (tensorObj X Y).Idx where
  toFun x := ⟨(x.1.1, x.2.1), (x.1.2, x.2.2)⟩
  invFun y := (⟨y.1.1, y.2.1⟩, ⟨y.1.2, y.2.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The Kronecker product of two matrices between families. -/
def kron {X Y Z W : Env F} (M : Matrix Y.Idx X.Idx ℂ) (N : Matrix W.Idx Z.Idx ℂ) :
    Matrix (tensorObj Y W).Idx (tensorObj X Z).Idx ℂ :=
  (M ⊗ₖ N).submatrix (eprod Y W).symm (eprod X Z).symm

theorem kron_apply {X Y Z W : Env F} (M : Matrix Y.Idx X.Idx ℂ) (N : Matrix W.Idx Z.Idx ℂ)
    (x : (tensorObj Y W).Idx) (y : (tensorObj X Z).Idx) :
    kron M N x y = M ⟨x.1.1, x.2.1⟩ ⟨y.1.1, y.2.1⟩ * N ⟨x.1.2, x.2.2⟩ ⟨y.1.2, y.2.2⟩ := rfl

theorem kron_mul {X Y Z U V W : Env F} (M : Matrix Y.Idx X.Idx ℂ) (M' : Matrix Z.Idx Y.Idx ℂ)
    (N : Matrix V.Idx U.Idx ℂ) (N' : Matrix W.Idx V.Idx ℂ) :
    kron (M' * M) (N' * N) = kron M' N' * kron M N := by
  rw [kron, kron, kron, Matrix.submatrix_mul_equiv, Matrix.mul_kronecker_mul]

theorem kron_one (X Y : Env F) :
    kron (1 : Matrix X.Idx X.Idx ℂ) (1 : Matrix Y.Idx Y.Idx ℂ) = 1 := by
  rw [kron, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

theorem kron_mem {X Y Z W : Env F} {M : Matrix Y.Idx X.Idx ℂ} {N : Matrix W.Idx Z.Idx ℂ}
    (hM : M ∈ homE F X Y) (hN : N ∈ homE F Z W) : kron M N ∈ homE F (tensorObj X Z) (tensorObj Y W) := by
  rintro ⟨i, k⟩ ⟨j, l⟩
  have : blk (kron M N) (i, k) (j, l) = (blk M i j ⊗ₖ blk N k l : Mat F.dim (.tensor (X.w j) (Z.w l))
      (.tensor (Y.w i) (W.w k))) := by
    ext a b; rfl
  rw [this]; exact F.tensor_mem (hM i j) (hN k l)

theorem kron_zero {X Y Z W : Env F} (M : Matrix Y.Idx X.Idx ℂ) :
    kron M (0 : Matrix W.Idx Z.Idx ℂ) = 0 := by
  rw [kron, Matrix.kronecker_zero, Matrix.submatrix_zero]; rfl

theorem zero_kron {X Y Z W : Env F} (N : Matrix W.Idx Z.Idx ℂ) :
    kron (0 : Matrix Y.Idx X.Idx ℂ) N = 0 := by
  rw [kron, Matrix.zero_kronecker, Matrix.submatrix_zero]; rfl

theorem kron_add {X Y Z W : Env F} (M : Matrix Y.Idx X.Idx ℂ) (N N' : Matrix W.Idx Z.Idx ℂ) :
    kron M (N + N') = kron M N + kron M N' := by
  rw [kron, kron, kron, Matrix.kronecker_add, Matrix.submatrix_add]; rfl

theorem add_kron {X Y Z W : Env F} (M M' : Matrix Y.Idx X.Idx ℂ) (N : Matrix W.Idx Z.Idx ℂ) :
    kron (M + M') N = kron M N + kron M' N := by
  rw [kron, kron, kron, Matrix.add_kronecker, Matrix.submatrix_add]; rfl

theorem kron_smul {X Y Z W : Env F} (c : ℂ) (M : Matrix Y.Idx X.Idx ℂ) (N : Matrix W.Idx Z.Idx ℂ) :
    kron M (c • N) = c • kron M N := by
  rw [kron, kron, Matrix.kronecker_smul, Matrix.submatrix_smul]; rfl

theorem smul_kron {X Y Z W : Env F} (c : ℂ) (M : Matrix Y.Idx X.Idx ℂ) (N : Matrix W.Idx Z.Idx ℂ) :
    kron (c • M) N = c • kron M N := by
  rw [kron, kron, Matrix.smul_kronecker, Matrix.submatrix_smul]; rfl

theorem kron_conjTranspose {X Y Z W : Env F} (M : Matrix Y.Idx X.Idx ℂ) (N : Matrix W.Idx Z.Idx ℂ) :
    (kron M N)ᴴ = kron Mᴴ Nᴴ := by
  rw [kron, kron, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker]

theorem submatrix_ofEquiv {α β α' β' : Type} [DecidableEq β] [DecidableEq β'] (e : α ≃ β) (s : β' ≃ β)
    (t : α' ≃ α) : (ofEquiv e).submatrix s t = ofEquiv (t.trans (e.trans s.symm)) := by
  ext b a
  simp only [Matrix.submatrix_apply, ofEquiv_apply, Equiv.trans_apply]
  exact if_congr (Equiv.eq_symm_apply s).symm rfl rfl

theorem kron_ofEquiv {X Y Z W : Env F} (e : X.Idx ≃ Y.Idx) (e' : Z.Idx ≃ W.Idx) :
    kron (ofEquiv e) (ofEquiv e') =
      ofEquiv ((eprod X Z).symm.trans ((e.prodCongr e').trans (eprod Y W))) := by
  rw [kron, ofEquiv_prod, submatrix_ofEquiv]
  rfl

/-- **The membership of a permutation of the coordinates** that maps each summand to a summand by a generated
permutation. -/
theorem ofEquiv_mem {X Y : Env F} (e : X.Idx ≃ Y.Idx) (σ : X.ι → Y.ι)
    (φ : ∀ j, Index F.dim (X.w j) ≃ Index F.dim (Y.w (σ j))) (he : ∀ j b, e ⟨j, b⟩ = ⟨σ j, φ j b⟩)
    (hφ : ∀ j, ofEquiv (φ j) ∈ F.homSpan (X.w j) (Y.w (σ j))) : ofEquiv e ∈ homE F X Y := by
  intro i j
  by_cases h : σ j = i
  · subst h
    have : blk (ofEquiv e) (σ j) j = ofEquiv (φ j) := by
      ext a b
      simp only [blk, ofEquiv_apply, he, Sigma.mk.inj_iff, heq_eq_eq, true_and]
    rw [this]; exact hφ j
  · have : blk (ofEquiv e) i j = 0 := by
      ext a b
      simp only [blk, ofEquiv_apply]
      rw [he, if_neg (fun h' => h (congrArg Sigma.fst h').symm)]; rfl
    rw [this]; exact (F.homSpan _ _).zero_mem

/-- The rebracketing of the coordinates. -/
def assocE (X Y Z : Env F) : (tensorObj (tensorObj X Y) Z).Idx ≃ (tensorObj X (tensorObj Y Z)).Idx where
  toFun x := ⟨(x.1.1.1, (x.1.1.2, x.1.2)), (x.2.1.1, (x.2.1.2, x.2.2))⟩
  invFun y := ⟨((y.1.1, y.1.2.1), y.1.2.2), ((y.2.1, y.2.2.1), y.2.2.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The coordinates of the empty word on the left removed. -/
def leftE (X : Env F) : (tensorObj (unitObj F) X).Idx ≃ X.Idx where
  toFun x := ⟨x.1.2, x.2.2⟩
  invFun y := ⟨((), y.1), ((), y.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The coordinates of the empty word on the right removed. -/
def rightE (X : Env F) : (tensorObj X (unitObj F)).Idx ≃ X.Idx where
  toFun x := ⟨x.1.1, x.2.1⟩
  invFun y := ⟨(y.1, ()), (y.2, ())⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem assocE_mem (X Y Z : Env F) :
    ofEquiv (assocE X Y Z) ∈ homE F (tensorObj (tensorObj X Y) Z) (tensorObj X (tensorObj Y Z)) :=
  ofEquiv_mem _ (fun p => (p.1.1, (p.1.2, p.2))) (fun _ => Equiv.prodAssoc _ _ _) (fun _ _ => rfl)
    (fun j => F.read_mem (.assoc _ _ _))

theorem leftE_mem (X : Env F) : ofEquiv (leftE X) ∈ homE F (tensorObj (unitObj F) X) X :=
  ofEquiv_mem _ (fun p => p.2) (fun _ => Equiv.uniqueProd _ Unit) (fun _ _ => rfl)
    (fun j => F.read_mem (.unitL _))

theorem rightE_mem (X : Env F) : ofEquiv (rightE X) ∈ homE F (tensorObj X (unitObj F)) X :=
  ofEquiv_mem _ (fun p => p.1) (fun _ => Equiv.prodUnique _ Unit) (fun _ _ => rfl)
    (fun j => F.read_mem (.unitR _))

/-- The adjoint of a map. -/
def adjoint {X Y : Env F} (f : X ⟶ Y) : Y ⟶ X := ⟨(read f)ᴴ, conjTranspose_mem f.2⟩

@[simp] theorem read_adjoint {X Y : Env F} (f : X ⟶ Y) : read (adjoint f) = (read f)ᴴ := rfl

/-- A permutation of the coordinates with generated blocks as an isomorphism, with inverse its adjoint. -/
def isoOfEquiv {X Y : Env F} (e : X.Idx ≃ Y.Idx) (h : ofEquiv e ∈ homE F X Y) : X ≅ Y where
  hom := ofMem _ h
  inv := adjoint (ofMem _ h)
  hom_inv_id := read_injective (ofEquiv_adj_mul e)
  inv_hom_id := read_injective (mul_ofEquiv_adj e)

/-- Juxtapose two maps. -/
def tensorHom {X Y Z W : Env F} (f : X ⟶ Y) (g : Z ⟶ W) : tensorObj X Z ⟶ tensorObj Y W :=
  ⟨kron (read f) (read g), kron_mem f.2 g.2⟩

theorem OddMomentEnvelope.tensorHom_identity (X Y : Env F) : tensorHom (𝟙 X) (𝟙 Y) = 𝟙 (tensorObj X Y) :=
  Subtype.ext (kron_one X Y)
open OddMomentEnvelope

theorem OddMomentEnvelope.tensorHom_comp' {X Y Z U V W : Env F} (f : X ⟶ Y) (g : Y ⟶ Z) (p : U ⟶ V) (q : V ⟶ W) :
    tensorHom (f ≫ g) (p ≫ q) = tensorHom f p ≫ tensorHom g q :=
  Subtype.ext (kron_mul (read f) (read g) (read p) (read q))

theorem assoc_natural {X X' Y Y' Z Z' : Env F} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    tensorHom (tensorHom f g) h ≫ (isoOfEquiv _ (assocE_mem X' Y' Z')).hom =
      (isoOfEquiv _ (assocE_mem X Y Z)).hom ≫ tensorHom f (tensorHom g h) := by
  apply read_injective
  change ofEquiv (assocE X' Y' Z') * kron (kron (read f) (read g)) (read h) =
    kron (read f) (kron (read g) (read h)) * ofEquiv (assocE X Y Z)
  rw [ofEquiv_mul, mul_ofEquiv]
  ext x y
  simp only [Matrix.submatrix_apply, id, kron_apply]
  exact mul_assoc _ _ _

theorem left_natural {X Y : Env F} (f : X ⟶ Y) :
    tensorHom (𝟙 (unitObj F)) f ≫ (isoOfEquiv _ (leftE_mem Y)).hom = (isoOfEquiv _ (leftE_mem X)).hom ≫ f := by
  apply read_injective
  change ofEquiv (leftE Y) * kron (1 : Matrix (unitObj F).Idx (unitObj F).Idx ℂ) (read f) =
    read f * ofEquiv (leftE X)
  rw [ofEquiv_mul, mul_ofEquiv]
  ext y x
  obtain ⟨⟨u, j⟩, ⟨u', b⟩⟩ := x
  cases u; cases u'
  change (1 : Matrix (unitObj F).Idx (unitObj F).Idx ℂ) ⟨(), ()⟩ ⟨(), ()⟩ * read f y ⟨j, b⟩ = read f y ⟨j, b⟩
  rw [Matrix.one_apply_eq, one_mul]

theorem right_natural {X Y : Env F} (f : X ⟶ Y) :
    tensorHom f (𝟙 (unitObj F)) ≫ (isoOfEquiv _ (rightE_mem Y)).hom =
      (isoOfEquiv _ (rightE_mem X)).hom ≫ f := by
  apply read_injective
  change ofEquiv (rightE Y) * kron (read f) (1 : Matrix (unitObj F).Idx (unitObj F).Idx ℂ) =
    read f * ofEquiv (rightE X)
  rw [ofEquiv_mul, mul_ofEquiv]
  ext y x
  obtain ⟨⟨j, u⟩, ⟨b, u'⟩⟩ := x
  cases u; cases u'
  change read f y ⟨j, b⟩ * (1 : Matrix (unitObj F).Idx (unitObj F).Idx ℂ) ⟨(), ()⟩ ⟨(), ()⟩ = read f y ⟨j, b⟩
  rw [Matrix.one_apply_eq, mul_one]

instance : MonoidalCategoryStruct (Env F) where
  tensorObj := tensorObj
  whiskerLeft := fun X {_ _} f => tensorHom (𝟙 X) f
  whiskerRight := fun {_ _} f Y => tensorHom f (𝟙 Y)
  tensorHom := tensorHom
  tensorUnit := unitObj F
  associator X Y Z := isoOfEquiv _ (assocE_mem X Y Z)
  leftUnitor X := isoOfEquiv _ (leftE_mem X)
  rightUnitor X := isoOfEquiv _ (rightE_mem X)

theorem one_eq_ofEquiv (X : Env F) : (1 : Matrix X.Idx X.Idx ℂ) = ofEquiv (Equiv.refl _) :=
  ofEquiv_refl.symm

instance : MonoidalCategory (Env F) :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := tensorHom_identity)
    (id_tensorHom := fun _ {_ _} _ => rfl)
    (tensorHom_id := fun {_ _} _ _ => rfl)
    (tensorHom_comp_tensorHom := fun {_ _ _ _ _ _} f₁ f₂ g₁ g₂ => (tensorHom_comp' f₁ g₁ f₂ g₂).symm)
    (associator_naturality := assoc_natural)
    (leftUnitor_naturality := left_natural)
    (rightUnitor_naturality := right_natural)
    (pentagon := fun W X Y Z => by
      apply read_injective
      change (kron (1 : Matrix W.Idx W.Idx ℂ) (ofEquiv (assocE X Y Z)) * ofEquiv (assocE W (tensorObj X Y) Z)) *
          kron (ofEquiv (assocE W X Y)) (1 : Matrix Z.Idx Z.Idx ℂ) =
        ofEquiv (assocE W X (tensorObj Y Z)) * ofEquiv (assocE (tensorObj W X) Y Z)
      rw [one_eq_ofEquiv W, one_eq_ofEquiv Z, kron_ofEquiv, kron_ofEquiv, ofEquiv_trans, ofEquiv_trans,
        ofEquiv_trans]
      exact congrArg ofEquiv (Equiv.ext fun _ => rfl))
    (triangle := fun X Y => by
      apply read_injective
      change kron (1 : Matrix X.Idx X.Idx ℂ) (ofEquiv (leftE Y)) * ofEquiv (assocE X (unitObj F) Y) =
        kron (ofEquiv (rightE X)) (1 : Matrix Y.Idx Y.Idx ℂ)
      rw [one_eq_ofEquiv X, one_eq_ofEquiv Y, kron_ofEquiv, kron_ofEquiv, ofEquiv_trans]
      exact congrArg ofEquiv (Equiv.ext fun _ => rfl))

@[simp] theorem read_tensorHom {X Y Z W : Env F} (f : X ⟶ Y) (g : Z ⟶ W) :
    read (f ⊗ₘ g) = kron (read f) (read g) := rfl

@[simp] theorem read_whiskerLeft (X : Env F) {Y Z : Env F} (f : Y ⟶ Z) :
    read (X ◁ f) = kron (1 : Matrix X.Idx X.Idx ℂ) (read f) := rfl

@[simp] theorem read_whiskerRight {X Y : Env F} (f : X ⟶ Y) (Z : Env F) :
    read (f ▷ Z) = kron (read f) (1 : Matrix Z.Idx Z.Idx ℂ) := rfl

theorem tensorObj_eq (X Y : Env F) : X ⊗ Y = tensorObj X Y := rfl

theorem unit_eq : 𝟙_ (Env F) = unitObj F := rfl

@[simp] theorem read_associator_hom (X Y Z : Env F) : read (α_ X Y Z).hom = ofEquiv (assocE X Y Z) := rfl

@[simp] theorem read_leftUnitor_hom (X : Env F) : read (λ_ X).hom = ofEquiv (leftE X) := rfl

@[simp] theorem read_rightUnitor_hom (X : Env F) : read (ρ_ X).hom = ofEquiv (rightE X) := rfl

instance : MonoidalPreadditive (Env F) where
  whiskerLeft_zero := fun {X Y Z} => read_injective (kron_zero _)
  zero_whiskerRight := fun {X Y Z} => read_injective (zero_kron _)
  whiskerLeft_add := fun {X Y Z} f g => read_injective (kron_add _ (read f) (read g))
  add_whiskerRight := fun {X Y Z} f g => read_injective (add_kron (read f) (read g) _)

instance : MonoidalLinear ℂ (Env F) where
  whiskerLeft_smul := fun {X Y Z} c f => read_injective (kron_smul c _ (read f))
  smul_whiskerRight := fun c {X Y} f Z => read_injective (smul_kron c (read f) _)

variable (F) in
/-- The conjugate transpose as the dagger of the direct sums. -/
def complexDagger : ComplexDagger (Env F) where
  adjoint := fun {X Y} =>
    { toFun := adjoint
      map_add' := fun f g => read_injective (Matrix.conjTranspose_add (read f) (read g))
      map_smul' := fun r f => read_injective (Matrix.conjTranspose_smul r (read f)) }
  adjoint_adjoint f := read_injective (Matrix.conjTranspose_conjTranspose (read f))
  adjoint_comp f g := read_injective (Matrix.conjTranspose_mul (read g) (read f))
  adjoint_id X := read_injective Matrix.conjTranspose_one

variable (F) in
/-- **The dagger of the direct sums is monoidal.** -/
def monoidalDagger : MonoidalDagger (Env F) where
  toComplexDagger := complexDagger F
  adjoint_whiskerLeft X {Y Z} f := by
    apply read_injective
    change (kron (1 : Matrix X.Idx X.Idx ℂ) (read f))ᴴ = kron 1 (read f)ᴴ
    rw [kron_conjTranspose, Matrix.conjTranspose_one]
  adjoint_whiskerRight {X Y} f Z := by
    apply read_injective
    change (kron (read f) (1 : Matrix Z.Idx Z.Idx ℂ))ᴴ = kron (read f)ᴴ 1
    rw [kron_conjTranspose, Matrix.conjTranspose_one]
  adjoint_associator _ _ _ := rfl
  adjoint_leftUnitor _ := rfl
  adjoint_rightUnitor _ := rfl

@[simp] theorem read_dagger {X Y : Env F} (f : X ⟶ Y) : read ((monoidalDagger F).adjoint f) = (read f)ᴴ := rfl

/-! ### The setting -/

instance env_finiteDimensional (X Y : Env F) : FiniteDimensional ℂ (X ⟶ Y) :=
  inferInstanceAs (FiniteDimensional ℂ (homE F X Y))

/-- **The trace** as faithful positive functional on the endomorphisms of a direct sum of words. -/
def traceRowState (X : Env F) : (monoidalDagger F).toComplexDagger.RowState X where
  functional :=
    { toFun := fun f => Matrix.trace (read f)
      map_add' := fun f g => Matrix.trace_add (read f) (read g)
      map_smul' := fun c f => Matrix.trace_smul c (read f) }
  hermitian a := Matrix.trace_conjTranspose (read a)
  positive Y f := by
    change 0 ≤ (Matrix.trace ((read f)ᴴ * read f)).re
    exact (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg).1
  faithful Y f hf := read_injective (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp hf)

/-- The one coordinate of the unit. -/
def unitIdx : (𝟙_ (Env F)).Idx := ⟨(), ()⟩

theorem unitIdx_eq (x : (𝟙_ (Env F)).Idx) : x = unitIdx := rfl

variable (F) in
/-- **The unit of the direct sums is scalar-simple.** -/
theorem unit_scalarSimple : ScalarSimple (𝟙_ (Env F)) where
  id_ne_zero h := by
    have := congrArg (fun f : 𝟙_ (Env F) ⟶ 𝟙_ (Env F) => read f unitIdx unitIdx) h
    change (1 : Matrix (𝟙_ (Env F)).Idx (𝟙_ (Env F)).Idx ℂ) unitIdx unitIdx = 0 at this
    simp at this
  scalar f := ⟨read f unitIdx unitIdx, read_injective (by
    ext x y
    rw [unitIdx_eq x, unitIdx_eq y]
    change read f unitIdx unitIdx = (read f unitIdx unitIdx • (1 : Matrix (𝟙_ (Env F)).Idx _ ℂ)) unitIdx unitIdx
    simp)⟩

/-- The size of a direct sum of words: the number of its coordinates. -/
def size (X : Env F) : ℕ := Fintype.card X.Idx

theorem size_unit : size (𝟙_ (Env F)) = 1 := by
  rw [size, Fintype.card_eq_one_iff]
  exact ⟨unitIdx, unitIdx_eq⟩

theorem size_tensor (X Y : Env F) : size (X ⊗ Y) = size X * size Y := by
  rw [size, size, size, ← Fintype.card_prod]
  exact Fintype.card_congr (eprod X Y).symm

/-- The maps from the unit into a direct sum are at most as many as its coordinates. -/
theorem finrank_unit_hom_le (X : Env F) : Module.finrank ℂ (𝟙_ (Env F) ⟶ X) ≤ size X := by
  let r : (𝟙_ (Env F) ⟶ X) →ₗ[ℂ] Matrix X.Idx (𝟙_ (Env F)).Idx ℂ :=
    { toFun := read, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  calc Module.finrank ℂ (𝟙_ (Env F) ⟶ X) ≤ Module.finrank ℂ (Matrix X.Idx (𝟙_ (Env F)).Idx ℂ) :=
        LinearMap.finrank_le_finrank_of_injective (f := r) read_injective
    _ = size X := by
        rw [Module.finrank_matrix, Module.finrank_self, mul_one]
        change size X * size (𝟙_ (Env F)) = size X
        rw [size_unit, mul_one]

/-! ### Orthogonal sums -/

section Sums

variable {n : ℕ} (A : Fin n → Env F)

/-- The direct sum of a finite family of direct sums. -/
abbrev sumObj : Env F := ⟨Σ j, (A j).ι, fun p => (A p.1).w p.2⟩

/-- The coordinates of a summand among those of the sum. -/
def emb (j : Fin n) (y : (A j).Idx) : (sumObj A).Idx := ⟨⟨j, y.1⟩, y.2⟩

/-- The coordinates of the sum, sorted by summand. -/
def sumE : (Σ j, (A j).Idx) ≃ (sumObj A).Idx where
  toFun z := emb A z.1 z.2
  invFun x := ⟨x.1.1, ⟨x.1.2, x.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem emb_eq_iff {j k : Fin n} (y : (A j).Idx) (y' : (A k).Idx) :
    emb A j y = emb A k y' ↔ (⟨j, y⟩ : Σ j, (A j).Idx) = ⟨k, y'⟩ := by
  show sumE A ⟨j, y⟩ = sumE A ⟨k, y'⟩ ↔ _
  exact (sumE A).injective.eq_iff

/-- The matrix of the inclusion of a summand. -/
def incM (j : Fin n) : Matrix (sumObj A).Idx (A j).Idx ℂ := fun x y => if x = emb A j y then 1 else 0

theorem incM_mem (j : Fin n) : incM A j ∈ homE F (A j) (sumObj A) := by
  intro p i
  by_cases h : p = ⟨j, i⟩
  · subst h
    have : blk (incM A j) ⟨j, i⟩ i = (1 : Mat F.dim ((A j).w i) ((A j).w i)) := by
      ext a b
      simp only [blk, incM, emb, Matrix.one_apply, Sigma.mk.inj_iff, heq_eq_eq, true_and]
    rw [this]; exact F.one_mem _
  · have : blk (incM A j) p i = 0 := by
      ext a b
      show (if (⟨p, a⟩ : (sumObj A).Idx) = emb A j ⟨i, b⟩ then (1 : ℂ) else 0) = 0
      rw [if_neg (fun h' => h (congrArg Sigma.fst h'))]
    rw [this]; exact (F.homSpan _ _).zero_mem

theorem incM_adj_mul (j k : Fin n) (y : (A k).Idx) (y' : (A j).Idx) :
    ((incM A k)ᴴ * incM A j) y y' = if (⟨k, y⟩ : Σ j, (A j).Idx) = ⟨j, y'⟩ then 1 else 0 := by
  rw [Matrix.mul_apply]
  have : ∀ x, (incM A k)ᴴ y x * incM A j x y' =
      if x = emb A k y then (if emb A k y = emb A j y' then 1 else 0) else 0 := by
    intro x
    simp only [Matrix.conjTranspose_apply, incM]
    by_cases h : x = emb A k y
    · subst h; simp
    · simp [h]
  simp only [this, Finset.sum_ite_eq', Finset.mem_univ, if_true, emb_eq_iff]

/-- **Every finite family of direct sums has an orthogonal sum.** -/
def orthDecomp : OrthDecomp (monoidalDagger F) (sumObj A) n A where
  ι j := ofMem _ (incM_mem A j)
  iso j := by
    apply read_injective
    change (incM A j)ᴴ * incM A j = 1
    ext y y'
    rw [incM_adj_mul, Matrix.one_apply]
    simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and]
  orth j k hjk := by
    apply read_injective
    change (incM A k)ᴴ * incM A j = 0
    ext y y'
    rw [incM_adj_mul, if_neg (fun h => hjk (congrArg Sigma.fst h).symm)]; rfl
  total := by
    apply read_injective
    rw [read_sum]
    change ∑ j, incM A j * (incM A j)ᴴ = 1
    ext x x'
    rw [Matrix.sum_apply]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, incM]
    have key : ∀ (j : Fin n) (y : (A j).Idx) (u : (sumObj A).Idx),
        (u = emb A j y) ↔ (sumE A).symm u = ⟨j, y⟩ := fun j y u => by
      show u = sumE A ⟨j, y⟩ ↔ _
      exact ((sumE A).symm_apply_eq).symm
    simp only [key]
    rw [← Fintype.sum_sigma (fun z : Σ j, (A j).Idx =>
      (if (sumE A).symm x = z then (1 : ℂ) else 0) * star (if (sumE A).symm x' = z then (1 : ℂ) else 0))]
    have hs : ∀ (c : Prop) [Decidable c], star (if c then (1 : ℂ) else 0) = if c then 1 else 0 := by
      intro c _; split_ifs <;> simp
    simp only [hs, mul_ite, mul_one, mul_zero, Matrix.one_apply]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ite_true]
    exact if_congr ((sumE A).symm.injective.eq_iff) rfl rfl

theorem hasOrthSums : Pair.HasOrthSums (monoidalDagger F) :=
  fun n A => ⟨sumObj A, ⟨orthDecomp A⟩⟩

end Sums

end Env

end SymPlGH.Paper.OddMoment
