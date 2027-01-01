module

public import SymPlGH.Tensor.Symmetry.SuperReading
public import SymPlGH.Tensor.Symmetry.Changed

/-!
# Frames of objects in words and their block matrices

Theorem 13.32, evaluating the columns: the extension to sums and orthogonal ranges is by block matrices and
ordinary ranges, and for a different word presentation the transition isometry is an arrow, so the embeddings
identify the answers unitarily.

A *frame* of an object `Y` is a finite family of words `U j` in `D, D̄` with arrows
`a j : Y ⟶ U j` whose range projections add to the identity, `∑ a_j a_j* = 1` (`WordFrame`). Given
an ordinary fibre `ω` on words, an arrow `f : Y ⟶ Z` between framed objects has the block matrix
with blocks `ω(a_j* f b_k)` (`blk`). Block matrices compose (`blk_comp`), carry adjoints to
conjugate transposes (`blk_adjoint`), are injective (`blk_injective`) and are Kronecker products
on tensor products of frames (`blk_tensor`). The block matrix of the identity is a self-adjoint
idempotent (`frameProj`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Tensor.Symmetry

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Fibres SymPlGH.Decision.Spaces.Words
open SymPlGH.CompactOpening OrderedCoordinateMatrix
open scoped Matrix Kronecker

universe u v

section Frames

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- **A frame of an object in words**: arrows into words whose range projections add to the
identity. -/
structure WordFrame (d : MonoidalDagger C) (V : Bool → C) (Y : C) where
  /-- The index type of the frame. -/
  ι : Type
  [fin : Fintype ι]
  [deq : DecidableEq ι]
  /-- The words. -/
  U : ι → Word Bool
  /-- The arrows into the words. -/
  a : ∀ j, Y ⟶ real V (U j)
  total : ∑ j, a j ≫ d.adjoint (a j) = 𝟙 Y

attribute [instance] WordFrame.fin WordFrame.deq

variable {d : MonoidalDagger C} {V : Bool → C}

/-- The tensor product of two frames. -/
def WordFrame.tensor {Y Z : C} (F : WordFrame d V Y) (G : WordFrame d V Z) : WordFrame d V (Y ⊗ Z) where
  ι := F.ι × G.ι
  U p := .tensor (F.U p.1) (G.U p.2)
  a p := F.a p.1 ⊗ₘ G.a p.2
  total := by
    simp only [adjoint_tensorHom, tensorHom_comp_tensorHom, Fintype.sum_prod_type]
    calc _ = ∑ j, ((F.a j ≫ d.adjoint (F.a j)) ⊗ₘ ∑ k, (G.a k ≫ d.adjoint (G.a k))) :=
          Finset.sum_congr rfl fun j _ => by rw [tensor_sum]
      _ = (∑ j, F.a j ≫ d.adjoint (F.a j)) ⊗ₘ ∑ k, (G.a k ≫ d.adjoint (G.a k)) := by
          rw [sum_tensor]
      _ = _ := by rw [F.total, G.total, id_tensorHom_id]

/-- The frame of a word by itself. -/
def WordFrame.word (U : Word Bool) : WordFrame d V (real V U) where
  ι := Unit
  U _ := U
  a _ := 𝟙 _
  total := by simp [d.adjoint_id]

/-- The coordinates of a frame. -/
abbrev FIdx (n : ℕ) {Y : C} (F : WordFrame d V Y) := Σ j : F.ι, Word.Index (fun _ : Bool => n) (F.U j)

/-- The coordinates of a tensor frame are pairs of coordinates. -/
def prodIdx (n : ℕ) {Y Z : C} (F : WordFrame d V Y) (G : WordFrame d V Z) :
    FIdx n F × FIdx n G ≃ FIdx n (F.tensor G) where
  toFun x := ⟨(x.1.1, x.2.1), (x.1.2, x.2.2)⟩
  invFun y := (⟨y.1.1, y.2.1⟩, ⟨y.1.2, y.2.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl

end Frames

section Blocks

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  {d : MonoidalDagger C} {V : Bool → C} (ω : WordReading d V)

/-- **The block matrix of an arrow between framed objects.** -/
def blk {Y Z : C} (F : WordFrame d V Y) (G : WordFrame d V Z) (f : Y ⟶ Z) :
    Matrix (FIdx ω.n G) (FIdx ω.n F) ℂ :=
  fun y x => ω.map (d.adjoint (F.a x.1) ≫ f ≫ G.a y.1) y.2 x.2

/-- An entry of the block matrix of a morphism between framed objects is the fibre entry of the
    morphism conjugated by the two frame components. -/
theorem blk_apply {Y Z : C} (F : WordFrame d V Y) (G : WordFrame d V Z) (f : Y ⟶ Z)
    (y : FIdx ω.n G) (x : FIdx ω.n F) :
    blk ω F G f y x = ω.map (d.adjoint (F.a x.1) ≫ f ≫ G.a y.1) y.2 x.2 := rfl

/-- The block matrix is linear. -/
def blkLin {Y Z : C} (F : WordFrame d V Y) (G : WordFrame d V Z) :
    (Y ⟶ Z) →ₗ[ℂ] Matrix (FIdx ω.n G) (FIdx ω.n F) ℂ where
  toFun := blk ω F G
  map_add' f g := by
    ext y x
    simp only [blk_apply, Preadditive.add_comp, Preadditive.comp_add, map_add, Matrix.add_apply]
  map_smul' c f := by
    ext y x
    simp only [blk_apply, Linear.smul_comp, Linear.comp_smul, map_smul, Matrix.smul_apply,
      RingHom.id_apply]

/-- **Block matrices compose.** -/
theorem blk_comp {X Y Z : C} (F : WordFrame d V X) (G : WordFrame d V Y) (H : WordFrame d V Z)
    (f : X ⟶ Y) (g : Y ⟶ Z) : blk ω G H g * blk ω F G f = blk ω F H (f ≫ g) := by
  ext y x
  rw [Matrix.mul_apply, Fintype.sum_sigma, blk_apply]
  have e : ∀ m : G.ι, ∑ z : Word.Index (fun _ : Bool => ω.n) (G.U m),
      blk ω G H g y ⟨m, z⟩ * blk ω F G f ⟨m, z⟩ x =
        ω.map ((d.adjoint (F.a x.1) ≫ f ≫ G.a m) ≫ (d.adjoint (G.a m) ≫ g ≫ H.a y.1)) y.2 x.2 := by
    intro m
    rw [ω.map_comp, Matrix.mul_apply]
    rfl
  have key : ∑ m, (d.adjoint (F.a x.1) ≫ f ≫ G.a m) ≫ (d.adjoint (G.a m) ≫ g ≫ H.a y.1) =
      d.adjoint (F.a x.1) ≫ f ≫ g ≫ H.a y.1 := by
    simp only [Category.assoc]
    rw [← Preadditive.comp_sum, ← Preadditive.comp_sum]
    have h2 : ∑ m, G.a m ≫ d.adjoint (G.a m) ≫ g ≫ H.a y.1 =
        (∑ m, G.a m ≫ d.adjoint (G.a m)) ≫ g ≫ H.a y.1 := by
      rw [Preadditive.sum_comp]
      simp only [Category.assoc]
    rw [h2, G.total, Category.id_comp]
  rw [Finset.sum_congr rfl fun m _ => e m, ← Matrix.sum_apply, ← map_sum, key, Category.assoc]

/-- The self-adjoint idempotent of a frame. -/
abbrev frameProj {Y : C} (F : WordFrame d V Y) : Matrix (FIdx ω.n F) (FIdx ω.n F) ℂ := blk ω F F (𝟙 Y)

/-- **Block matrices carry adjoints to conjugate transposes.** -/
theorem blk_adjoint {Y Z : C} (F : WordFrame d V Y) (G : WordFrame d V Z) (f : Y ⟶ Z) :
    blk ω G F (d.adjoint f) = (blk ω F G f)ᴴ := by
  ext y x
  rw [Matrix.conjTranspose_apply, blk_apply, blk_apply]
  have e : d.adjoint (G.a x.1) ≫ d.adjoint f ≫ F.a y.1 =
      d.adjoint (d.adjoint (F.a y.1) ≫ f ≫ G.a x.1) := by
    simp only [d.adjoint_comp, d.adjoint_adjoint, Category.assoc]
  rw [e, ω.map_adjoint, Matrix.conjTranspose_apply]

/-- Frame projections are self-adjoint. -/
theorem frameProj_adjoint {Y : C} (F : WordFrame d V Y) : (frameProj ω F)ᴴ = frameProj ω F := by
  rw [← blk_adjoint, d.adjoint_id]

/-- Frame projections are idempotent. -/
theorem frameProj_idem {Y : C} (F : WordFrame d V Y) : frameProj ω F * frameProj ω F = frameProj ω F := by
  rw [blk_comp, Category.id_comp]

/-- The target frame projection fixes block matrices. -/
theorem frameProj_mul_blk {Y Z : C} (F : WordFrame d V Y) (G : WordFrame d V Z) (f : Y ⟶ Z) :
    frameProj ω G * blk ω F G f = blk ω F G f := by
  rw [blk_comp, Category.comp_id]

/-- The source frame projection fixes block matrices. -/
theorem blk_mul_frameProj {Y Z : C} (F : WordFrame d V Y) (G : WordFrame d V Z) (f : Y ⟶ Z) :
    blk ω F G f * frameProj ω F = blk ω F G f := by
  rw [blk_comp, Category.id_comp]

/-- **Block matrices are injective.** -/
theorem blk_injective {Y Z : C} (F : WordFrame d V Y) (G : WordFrame d V Z) {f : Y ⟶ Z}
    (h : blk ω F G f = 0) : f = 0 := by
  have hb : ∀ j k, d.adjoint (F.a j) ≫ f ≫ G.a k = 0 := by
    intro j k
    apply ω.injective
    ext y x
    rw [map_zero]
    exact congrFun (congrFun h ⟨k, y⟩) ⟨j, x⟩
  have e : f = (∑ j, F.a j ≫ d.adjoint (F.a j)) ≫ f ≫ ∑ k, G.a k ≫ d.adjoint (G.a k) := by
    rw [F.total, G.total, Category.id_comp, Category.comp_id]
  rw [e, Preadditive.sum_comp]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Preadditive.comp_sum, Preadditive.comp_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [Category.assoc, ← Category.assoc f, ← Category.assoc (d.adjoint (F.a j)), hb j k,
    Limits.zero_comp, Limits.comp_zero]

/-- **Block matrices of tensor products are Kronecker products.** -/
theorem blk_tensor {Y Z Y' Z' : C} (F : WordFrame d V Y) (G : WordFrame d V Z) (F' : WordFrame d V Y')
    (G' : WordFrame d V Z') (f : Y ⟶ Z) (g : Y' ⟶ Z') (y : FIdx ω.n G) (y' : FIdx ω.n G')
    (x : FIdx ω.n F) (x' : FIdx ω.n F') :
    blk ω (F.tensor F') (G.tensor G') (f ⊗ₘ g) (prodIdx ω.n G G' (y, y')) (prodIdx ω.n F F' (x, x')) =
      blk ω F G f y x * blk ω F' G' g y' x' := by
  rw [blk_apply]
  have e : d.adjoint ((F.tensor F').a (prodIdx ω.n F F' (x, x')).1) ≫ (f ⊗ₘ g) ≫
      (G.tensor G').a (prodIdx ω.n G G' (y, y')).1 =
      (d.adjoint (F.a x.1) ≫ f ≫ G.a y.1) ⊗ₘ (d.adjoint (F'.a x'.1) ≫ g ≫ G'.a y'.1) := by
    change d.adjoint (F.a x.1 ⊗ₘ F'.a x'.1) ≫ (f ⊗ₘ g) ≫ (G.a y.1 ⊗ₘ G'.a y'.1) = _
    rw [adjoint_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
  rw [e]
  exact congrFun (congrFun (ω.map_tensor _ _) (y.2, y'.2)) (x.2, x'.2)

end Blocks

end SymPlGH.Tensor.Symmetry
