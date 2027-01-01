module

public import SymPlGH.Tensor.Symmetry.SuperFrames
public import SymPlGH.Tensor.Symmetry.SuperBasis

/-!
# Coordinates of objects and the unitary tensor structure

Theorem 13.32, evaluating the columns: the extension to sums and orthogonal ranges is by block matrices and
ordinary ranges, and for a different word presentation the transition isometry is an arrow, so the embeddings
identify the answers unitarily.

*Coordinates* of an object are a frame with an orthonormal basis `B` of the range of its
projection (`FrameCoord`). An arrow is read as `B_Z* blk(f) B_Y` (`cmap`); since `B B* = frameProj`
absorbs block matrices, `B_Z cmap f = blk f B_Y` (`b_mul_cmap`), so the reading is functorial,
adjoint-preserving and injective. The tensor structure `J X Y` compares the coordinates of
`X ⊗ Y` with the product coordinates through the block matrix of the identity from the tensor
frame (`K`); it is unitary (`j_unitary`) and natural (`j_natural`).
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

section Submatrix

variable {α β γ δ : Type*} [Fintype β] [Fintype γ]

/-- Left multiplication commutes with selecting columns. -/
theorem mul_submatrix_id (A : Matrix α β ℂ) (M : Matrix β γ ℂ) (e : δ → γ) :
    A * M.submatrix id e = (A * M).submatrix id e := by
  ext i j
  simp [Matrix.mul_apply]
/-- Row reindexing commutes with right multiplication. -/
theorem submatrix_id_mul (M : Matrix α β ℂ) (A : Matrix β γ ℂ) (e : δ → α) :
    M.submatrix e id * A = (M * A).submatrix e id := by
  ext i j
  simp [Matrix.mul_apply]


/-- A row-reindexed matrix times a column-reindexed one is the reindexed product. -/
theorem submatrix_mul_submatrix {ε : Type*} (M : Matrix α β ℂ) (N : Matrix β γ ℂ) (e : δ → α)
    (e' : ε → γ) : M.submatrix e id * N.submatrix id e' = (M * N).submatrix e e' := by
  ext i j
  simp [Matrix.mul_apply]

end Submatrix

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  {d : MonoidalDagger C} {V : Bool → C} (ω : WordReading d V)

/-- **Block matrices of tensor products are Kronecker products**, as matrices. -/
theorem kron_blk {Y Z Y' Z' : C} (F : WordFrame d V Y) (G : WordFrame d V Z) (F' : WordFrame d V Y')
    (G' : WordFrame d V Z') (f : Y ⟶ Z) (g : Y' ⟶ Z') :
    blk ω F G f ⊗ₖ blk ω F' G' g =
      (blk ω (F.tensor F') (G.tensor G') (f ⊗ₘ g)).submatrix (prodIdx ω.n G G') (prodIdx ω.n F F') := by
  ext ⟨y, y'⟩ ⟨x, x'⟩
  rw [Matrix.submatrix_apply, blk_tensor]
  rfl

/-- **Coordinates of an object**: a frame and an orthonormal basis of the range of its
projection. -/
structure FrameCoord (Y : C) where
  /-- The frame. -/
  F : WordFrame d V Y
  /-- The number of coordinates. -/
  m : ℕ
  /-- The basis. -/
  B : Matrix (FIdx ω.n F) (Fin m) ℂ
  iso : Bᴴ * B = 1
  range : B * Bᴴ = frameProj ω F

/-- Coordinates on any frame. -/
theorem nonempty_coord {Y : C} (F : WordFrame d V Y) : Nonempty (FrameCoord ω Y) := by
  obtain ⟨m, B, h1, h2⟩ := exists_rangeBasis (frameProj ω F) (frameProj_adjoint ω F) (frameProj_idem ω F)
  exact ⟨⟨F, m, B, h1, h2⟩⟩

namespace FrameCoord

variable {ω}

/-- The frame matrix of a coordinate frame can be cancelled on the left. -/
theorem cancel {Y : C} (cY : FrameCoord ω Y) {ι : Type*} {M N : Matrix (Fin cY.m) ι ℂ}
    (h : cY.B * M = cY.B * N) : M = N := by
  have := congrArg (cY.Bᴴ * ·) h
  simpa only [← Matrix.mul_assoc, cY.iso, Matrix.one_mul] using this

end FrameCoord

section Reading

variable {ω} (c : ∀ Y : C, FrameCoord ω Y)

/-- **The reading of an arrow in coordinates.** -/
def cmap {Y Z : C} : (Y ⟶ Z) →ₗ[ℂ] Matrix (Fin (c Z).m) (Fin (c Y).m) ℂ where
  toFun f := (c Z).Bᴴ * blk ω (c Y).F (c Z).F f * (c Y).B
  map_add' f g := by
    have e : blk ω (c Y).F (c Z).F (f + g) = blk ω (c Y).F (c Z).F f + blk ω (c Y).F (c Z).F g :=
      (blkLin ω (c Y).F (c Z).F).map_add f g
    rw [e, Matrix.mul_add, Matrix.add_mul]
  map_smul' a f := by
    have e : blk ω (c Y).F (c Z).F (a • f) = a • blk ω (c Y).F (c Z).F f :=
      (blkLin ω (c Y).F (c Z).F).map_smul a f
    simp only [e, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

/-- The coordinate map is the block conjugated by the frames. -/
theorem cmap_apply {Y Z : C} (f : Y ⟶ Z) :
    cmap c f = (c Z).Bᴴ * blk ω (c Y).F (c Z).F f * (c Y).B := rfl

/-- The basis intertwines the reading with the block matrix. -/
theorem b_mul_cmap {Y Z : C} (f : Y ⟶ Z) : (c Z).B * cmap c f = blk ω (c Y).F (c Z).F f * (c Y).B := by
  rw [cmap_apply, ← Matrix.mul_assoc, ← Matrix.mul_assoc, (c Z).range, frameProj_mul_blk]

/-- The coordinate matrix of an identity morphism is the identity matrix. -/
theorem cmap_id (Y : C) : cmap c (𝟙 Y) = 1 := by
  apply (c Y).cancel
  rw [b_mul_cmap, Matrix.mul_one]
  change frameProj ω (c Y).F * (c Y).B = (c Y).B
  rw [← (c Y).range, Matrix.mul_assoc, (c Y).iso, Matrix.mul_one]

/-- The coordinate matrix of a composite is the product of the coordinate matrices in reverse
    order. -/
theorem cmap_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : cmap c (f ≫ g) = cmap c g * cmap c f := by
  apply (c Z).cancel
  rw [b_mul_cmap, ← Matrix.mul_assoc, b_mul_cmap, Matrix.mul_assoc, b_mul_cmap, ← Matrix.mul_assoc,
    blk_comp]

/-- The coordinate matrix of a dagger is the conjugate transpose of the coordinate matrix. -/
theorem cmap_adjoint {Y Z : C} (f : Y ⟶ Z) : cmap c (d.adjoint f) = (cmap c f)ᴴ := by
  rw [cmap_apply, cmap_apply, blk_adjoint, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- The coordinate map of morphisms is injective. -/
theorem cmap_injective {Y Z : C} : Function.Injective (cmap c (Y := Y) (Z := Z)) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro f hf
  apply blk_injective ω (c Y).F (c Z).F
  have h := b_mul_cmap c f
  rw [hf, Matrix.mul_zero] at h
  rw [← blk_mul_frameProj ω (c Y).F (c Z).F f, ← (c Y).range, ← Matrix.mul_assoc, ← h, Matrix.zero_mul]

/-- The block matrix of the identity from the tensor frame to the frame of the tensor product. -/
def Kmat (X Y : C) : Matrix (FIdx ω.n (c (X ⊗ Y)).F) (FIdx ω.n (c X).F × FIdx ω.n (c Y).F) ℂ :=
  (blk ω ((c X).F.tensor (c Y).F) (c (X ⊗ Y)).F (𝟙 _)).submatrix id (prodIdx ω.n (c X).F (c Y).F)

/-- **The tensor structure** `ω X ⊗ ω Y → ω (X ⊗ Y)`. -/
def Jmat (X Y : C) : Matrix (Fin (c (X ⊗ Y)).m) (Fin (c X).m × Fin (c Y).m) ℂ :=
  (c (X ⊗ Y)).Bᴴ * Kmat c X Y * ((c X).B ⊗ₖ (c Y).B)

/-- The basis matrix of a tensor product times the comparison matrix is the second comparison
    matrix times the Kronecker product of the basis matrices. -/
theorem b_mul_Jmat (X Y : C) : (c (X ⊗ Y)).B * Jmat c X Y = Kmat c X Y * ((c X).B ⊗ₖ (c Y).B) := by
  rw [Jmat, ← Matrix.mul_assoc, ← Matrix.mul_assoc, (c (X ⊗ Y)).range, Kmat, mul_submatrix_id,
    frameProj_mul_blk]

/-- `K` times a Kronecker product of blocks is the reindexed block of the tensor. -/
theorem kmat_mul_kron {X Y X' Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    Kmat c X' Y' * (blk ω (c X).F (c X').F f ⊗ₖ blk ω (c Y).F (c Y').F g) =
      (blk ω ((c X).F.tensor (c Y).F) (c (X' ⊗ Y')).F (f ⊗ₘ g)).submatrix id
        (prodIdx ω.n (c X).F (c Y).F) := by
  rw [Kmat, kron_blk, Matrix.submatrix_mul_equiv, blk_comp, Category.comp_id]

/-- The block matrix of a morphism out of a tensor product times the comparison matrix is the block
    matrix on the tensor frame with reindexed columns. -/
theorem blk_mul_Kmat {X Y Z : C} (h : X ⊗ Y ⟶ Z) :
    blk ω (c (X ⊗ Y)).F (c Z).F h * Kmat c X Y =
      (blk ω ((c X).F.tensor (c Y).F) (c Z).F h).submatrix id (prodIdx ω.n (c X).F (c Y).F) := by
  rw [Kmat, mul_submatrix_id, blk_comp, Category.id_comp]

/-- **The tensor structure is natural.** -/
theorem j_natural {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    cmap c (f ⊗ₘ g) * Jmat c X Y = Jmat c X' Y' * (cmap c f ⊗ₖ cmap c g) := by
  apply (c (X' ⊗ Y')).cancel
  rw [← Matrix.mul_assoc, b_mul_cmap, Matrix.mul_assoc, b_mul_Jmat, ← Matrix.mul_assoc,
    blk_mul_Kmat, ← Matrix.mul_assoc, b_mul_Jmat, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
    b_mul_cmap, b_mul_cmap, Matrix.mul_kronecker_mul, ← Matrix.mul_assoc,
    kmat_mul_kron c f g]

/-- **The tensor structure is unitary.** -/
theorem j_unitary (X Y : C) :
    (Jmat c X Y)ᴴ * Jmat c X Y = 1 ∧ Jmat c X Y * (Jmat c X Y)ᴴ = 1 := by
  have hBB : ∀ Z : C, (c Z).Bᴴ * frameProj ω (c Z).F * (c Z).B = 1 := by
    intro Z
    rw [← (c Z).range, ← Matrix.mul_assoc, (c Z).iso, Matrix.one_mul, (c Z).iso]
  have hKK : (Kmat c X Y)ᴴ * Kmat c X Y = frameProj ω (c X).F ⊗ₖ frameProj ω (c Y).F := by
    rw [Kmat, Matrix.conjTranspose_submatrix, ← blk_adjoint, d.adjoint_id,
      submatrix_mul_submatrix, blk_comp, Category.id_comp, kron_blk, id_tensorHom_id]
  have hKK' : Kmat c X Y * (Kmat c X Y)ᴴ = frameProj ω (c (X ⊗ Y)).F := by
    rw [Kmat, Matrix.conjTranspose_submatrix, ← blk_adjoint, d.adjoint_id,
      Matrix.submatrix_mul_equiv, blk_comp, Category.id_comp, Matrix.submatrix_id_id]
  have hKP : Kmat c X Y * (frameProj ω (c X).F ⊗ₖ frameProj ω (c Y).F) = Kmat c X Y := by
    rw [kmat_mul_kron c (𝟙 X) (𝟙 Y), id_tensorHom_id]
    rfl
  constructor
  · rw [Jmat, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc ((c X).B ⊗ₖ (c Y).B)ᴴ * ((Kmat c X Y)ᴴ * (c (X ⊗ Y)).B) *
          ((c (X ⊗ Y)).Bᴴ * Kmat c X Y * ((c X).B ⊗ₖ (c Y).B))
        = ((c X).B ⊗ₖ (c Y).B)ᴴ * ((Kmat c X Y)ᴴ * (frameProj ω (c (X ⊗ Y)).F * Kmat c X Y)) *
          ((c X).B ⊗ₖ (c Y).B) := by
          rw [← (c (X ⊗ Y)).range]
          simp only [Matrix.mul_assoc]
      _ = ((c X).B ⊗ₖ (c Y).B)ᴴ * (frameProj ω (c X).F ⊗ₖ frameProj ω (c Y).F) * ((c X).B ⊗ₖ (c Y).B) := by
          rw [Kmat, mul_submatrix_id, frameProj_mul_blk, ← Kmat, hKK]
      _ = 1 := by
          rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
            ← Matrix.mul_kronecker_mul, hBB, hBB, Matrix.one_kronecker_one]
  · rw [Jmat, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc (c (X ⊗ Y)).Bᴴ * Kmat c X Y * ((c X).B ⊗ₖ (c Y).B) *
          (((c X).B ⊗ₖ (c Y).B)ᴴ * ((Kmat c X Y)ᴴ * (c (X ⊗ Y)).B))
        = (c (X ⊗ Y)).Bᴴ * (Kmat c X Y * (frameProj ω (c X).F ⊗ₖ frameProj ω (c Y).F)) *
          ((Kmat c X Y)ᴴ * (c (X ⊗ Y)).B) := by
          rw [← (c X).range, ← (c Y).range, Matrix.mul_kronecker_mul,
            Matrix.conjTranspose_kronecker]
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [hKP, ← Matrix.mul_assoc, Matrix.mul_assoc _ (Kmat c X Y), hKK', hBB]

end Reading

end SymPlGH.Tensor.Symmetry
