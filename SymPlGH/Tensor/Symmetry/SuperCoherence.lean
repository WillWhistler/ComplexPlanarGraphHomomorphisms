module

public import SymPlGH.Tensor.Symmetry.SuperCoords

/-!
# Associativity and units of the tensor structure

Theorem 13.32, evaluating the columns: the coordinates form a tensor functor. On
block matrices the associator of objects is the associator of words, read as the coordinate
rebracketing (`blk_assoc`), and the unitors are the unitors of words (`blk_leftUnitor`,
`blk_rightUnitor`). Hence the tensor structure is associative (`J_assoc`). The unit has the
coordinates of the empty word (`unitCoord`); every choice of coordinates can be made with these
on the unit (`coordOf`), and then the tensor structure is unital (`J_unitLeft`, `j_unitRight`).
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

section Kron

variable {α β γ α' β' γ' δ : Type*} [Fintype α] [Fintype β] [Fintype γ]
  [Fintype α'] [Fintype β'] [Fintype γ'] [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq α'] [DecidableEq β'] [DecidableEq γ']

/-- Kronecker products commute with the associator permutation. -/
theorem kron_assoc_ofEquiv (A : Matrix α' α ℂ) (B : Matrix β' β ℂ) (D : Matrix γ' γ ℂ) :
    (A ⊗ₖ (B ⊗ₖ D)) * ofEquiv (Equiv.prodAssoc α β γ) =
      ofEquiv (Equiv.prodAssoc α' β' γ') * ((A ⊗ₖ B) ⊗ₖ D) := by
  rw [mul_ofEquiv, ofEquiv_mul]
  ext ⟨i, ⟨j, k⟩⟩ ⟨⟨i', j'⟩, k'⟩
  simp [Matrix.kroneckerMap_apply, mul_assoc]

/-- Reindexing the left factor of a Kronecker product reindexes the product. -/
theorem kron_submatrix_left {κ : Type*} (M : Matrix α' α ℂ) (N : Matrix β' β ℂ) (e : κ → α) :
    M.submatrix id e ⊗ₖ N = (M ⊗ₖ N).submatrix id (Prod.map e id) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  rfl

/-- Reindexing the right factor of a Kronecker product reindexes the product. -/
theorem kron_submatrix_right {κ : Type*} (M : Matrix α' α ℂ) (N : Matrix β' β ℂ) (e : κ → β) :
    M ⊗ₖ N.submatrix id e = (M ⊗ₖ N).submatrix id (Prod.map id e) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  rfl

end Kron

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  {d : MonoidalDagger C} {V : Bool → C} (ω : WordReading d V)

/-! ## Coherence maps on block matrices -/

/-- The associator on block matrices of tensor frames. -/
theorem blk_assoc {X Y Z W : C} (F : WordFrame d V X) (G : WordFrame d V Y) (H : WordFrame d V Z)
    (E : WordFrame d V W) (g : X ⊗ (Y ⊗ Z) ⟶ W) (w : FIdx ω.n E) (x : FIdx ω.n F) (y : FIdx ω.n G)
    (z : FIdx ω.n H) :
    blk ω ((F.tensor G).tensor H) E ((α_ X Y Z).hom ≫ g) w
        (prodIdx ω.n (F.tensor G) H (prodIdx ω.n F G (x, y), z)) =
      blk ω (F.tensor (G.tensor H)) E g w (prodIdx ω.n F (G.tensor H) (x, prodIdx ω.n G H (y, z))) := by
  rw [blk_apply, blk_apply]
  have e : d.adjoint ((F.a x.1 ⊗ₘ G.a y.1) ⊗ₘ H.a z.1) ≫ ((α_ X Y Z).hom ≫ g) ≫ E.a w.1 =
      (α_ _ _ _).hom ≫ (d.adjoint (F.a x.1 ⊗ₘ (G.a y.1 ⊗ₘ H.a z.1)) ≫ g ≫ E.a w.1) := by
    simp only [adjoint_tensorHom, Category.assoc]
    rw [← Category.assoc, associator_naturality, Category.assoc]
  change ω.map (U := .tensor (.tensor (F.U x.1) (G.U y.1)) (H.U z.1)) (d.adjoint ((F.a x.1 ⊗ₘ G.a y.1) ⊗ₘ H.a z.1) ≫
    ((α_ X Y Z).hom ≫ g) ≫ E.a w.1) w.2 ((x.2, y.2), z.2) = _
  rw [e, ω.map_comp (U := .tensor (.tensor (F.U x.1) (G.U y.1)) (H.U z.1))
    (U' := .tensor (F.U x.1) (.tensor (G.U y.1) (H.U z.1))), ω.map_assoc, mul_ofEquiv]
  rfl

/-- The frame of the empty word. -/
abbrev unitFrame : WordFrame d V (𝟙_ C) := WordFrame.word (d := d) (V := V) .empty

/-- The left unitor on block matrices. -/
theorem blk_leftUnitor {Y W : C} (F : WordFrame d V Y) (E : WordFrame d V W) (g : Y ⟶ W)
    (w : FIdx ω.n E) (y : FIdx ω.n F) :
    blk ω (unitFrame.tensor F) E ((λ_ Y).hom ≫ g) w (prodIdx ω.n unitFrame F (⟨(), ()⟩, y)) =
      blk ω F E g w y := by
  rw [blk_apply, blk_apply]
  have e : d.adjoint (𝟙 (𝟙_ C) ⊗ₘ F.a y.1) ≫ ((λ_ Y).hom ≫ g) ≫ E.a w.1 =
      (λ_ _).hom ≫ (d.adjoint (F.a y.1) ≫ g ≫ E.a w.1) := by
    rw [adjoint_tensorHom, d.adjoint_id, id_tensorHom, Category.assoc, ← Category.assoc,
      leftUnitor_naturality, Category.assoc]
  change ω.map (U := .tensor .empty (F.U y.1)) (d.adjoint (𝟙 (𝟙_ C) ⊗ₘ F.a y.1) ≫ ((λ_ Y).hom ≫ g) ≫
    E.a w.1) w.2 ((), y.2) = _
  rw [e, ω.map_comp (U := .tensor .empty (F.U y.1)) (U' := F.U y.1), ω.map_leftUnitor, mul_ofEquiv]
  rfl

/-- The right unitor on block matrices. -/
theorem blk_rightUnitor {Y W : C} (F : WordFrame d V Y) (E : WordFrame d V W) (g : Y ⟶ W)
    (w : FIdx ω.n E) (y : FIdx ω.n F) :
    blk ω (F.tensor unitFrame) E ((ρ_ Y).hom ≫ g) w (prodIdx ω.n F unitFrame (y, ⟨(), ()⟩)) =
      blk ω F E g w y := by
  rw [blk_apply, blk_apply]
  have e : d.adjoint (F.a y.1 ⊗ₘ 𝟙 (𝟙_ C)) ≫ ((ρ_ Y).hom ≫ g) ≫ E.a w.1 =
      (ρ_ _).hom ≫ (d.adjoint (F.a y.1) ≫ g ≫ E.a w.1) := by
    rw [adjoint_tensorHom, d.adjoint_id, tensorHom_id, Category.assoc, ← Category.assoc,
      rightUnitor_naturality, Category.assoc]
  change ω.map (U := .tensor (F.U y.1) .empty) (d.adjoint (F.a y.1 ⊗ₘ 𝟙 (𝟙_ C)) ≫ ((ρ_ Y).hom ≫ g) ≫
    E.a w.1) w.2 (y.2, ()) = _
  rw [e, ω.map_comp (U := .tensor (F.U y.1) .empty) (U' := F.U y.1), ω.map_rightUnitor, mul_ofEquiv]
  rfl

/-! ## The coordinates of the unit -/

/-- **The coordinates of the unit**: the empty word with its single coordinate. -/
def unitCoord : FrameCoord ω (𝟙_ C) where
  F := unitFrame
  m := 1
  B := Matrix.of fun _ _ => 1
  iso := by
    ext i j
    simp [Matrix.mul_apply, Matrix.one_apply, Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j]
    change ∑ _x : Unit, ((Fintype.card Unit : ℕ) : ℂ) = 1
    simp
  range := by
    ext ⟨⟨⟩, ⟨⟩⟩ ⟨⟨⟩, ⟨⟩⟩
    change _ = blk ω unitFrame unitFrame (𝟙 _) _ _
    rw [blk_apply]
    change _ = ω.map (U := .empty) (U' := .empty) (d.adjoint (𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _) () ()
    rw [d.adjoint_id, Category.id_comp, Category.id_comp, ω.map_id]
    simp [Matrix.mul_apply]

/-- **Coordinates for every object, with the coordinates of the empty word on the unit.** -/
def coordOf (frames : ∀ Y : C, WordFrame d V Y) : ∀ Y : C, FrameCoord ω Y := fun Y => by
  classical
  exact if h : Y = 𝟙_ C then h ▸ unitCoord ω else Classical.choice (nonempty_coord ω (frames Y))

/-- A sum over the unit index is the single term. -/
theorem sum_unitIdx (f : FIdx ω.n (unitCoord ω).F → ℂ) : ∑ u, f u = f ⟨(), ()⟩ := by
  rw [Finset.sum_eq_single ⟨(), ()⟩]
  · intro b _ hb
    exact absurd (by rcases b with ⟨⟨⟩, ⟨⟩⟩; rfl) hb
  · intro hn
    exact absurd (Finset.mem_univ _) hn

/-- The coordinate system of the unit is the unit coordinate system. -/
theorem coordOf_unit (frames : ∀ Y : C, WordFrame d V Y) : coordOf ω frames (𝟙_ C) = unitCoord ω := by
  simp [coordOf]

/-! ## The tensor structure is associative and unital -/

section Tensor

variable {ω} (c : ∀ Y : C, FrameCoord ω Y)

/-- The basis matrix times a morphism matrix is the block matrix of the morphism times the basis
    matrix. -/
theorem b_mul_cmap_assoc {Y Z : C} {ι : Type*} (f : Y ⟶ Z) (M : Matrix (Fin (c Y).m) ι ℂ) :
    (c Z).B * (cmap c f * M) = blk ω (c Y).F (c Z).F f * ((c Y).B * M) := by
  rw [← Matrix.mul_assoc, b_mul_cmap, Matrix.mul_assoc]

/-- The frame of a tensor times `J` is `K` times the tensor of frames. -/
theorem b_mul_Jmat_assoc (X Y : C) {ι : Type*} (M : Matrix (Fin (c X).m × Fin (c Y).m) ι ℂ) :
    (c (X ⊗ Y)).B * (Jmat c X Y * M) = Kmat c X Y * (((c X).B ⊗ₖ (c Y).B) * M) := by
  rw [← Matrix.mul_assoc, b_mul_Jmat, Matrix.mul_assoc]

/-- `K` times a Kronecker product of blocks is the reindexed block of the tensor. -/
theorem kmat_mul_kron' {X Y X' Y' : C} (F : WordFrame d V X) (F' : WordFrame d V Y) (f : X ⟶ X')
    (g : Y ⟶ Y') :
    Kmat c X' Y' * (blk ω F (c X').F f ⊗ₖ blk ω F' (c Y').F g) =
      (blk ω (F.tensor F') (c (X' ⊗ Y')).F (f ⊗ₘ g)).submatrix id (prodIdx ω.n F F') := by
  rw [Kmat, kron_blk, Matrix.submatrix_mul_equiv, blk_comp, Category.comp_id]

/-- The frame projection fixes the frame. -/
theorem frameProj_mul_B (Y : C) : frameProj ω (c Y).F * (c Y).B = (c Y).B := by
  rw [← (c Y).range, Matrix.mul_assoc, (c Y).iso, Matrix.mul_one]

/-- **The tensor structure is associative.** -/
theorem J_assoc (X Y Z : C) :
    cmap c (α_ X Y Z).hom * Jmat c (X ⊗ Y) Z *
        (Jmat c X Y ⊗ₖ (1 : Matrix (Fin (c Z).m) (Fin (c Z).m) ℂ)) =
      Jmat c X (Y ⊗ Z) * ((1 : Matrix (Fin (c X).m) (Fin (c X).m) ℂ) ⊗ₖ Jmat c Y Z) *
        ofEquiv (Equiv.prodAssoc (Fin (c X).m) (Fin (c Y).m) (Fin (c Z).m)) := by
  apply (c (X ⊗ (Y ⊗ Z))).cancel
  simp only [Matrix.mul_assoc]
  rw [b_mul_cmap_assoc, b_mul_Jmat_assoc, ← Matrix.mul_kronecker_mul, b_mul_Jmat, Matrix.mul_one,
    b_mul_Jmat_assoc, ← Matrix.mul_assoc ((c X).B ⊗ₖ (c (Y ⊗ Z)).B), ← Matrix.mul_kronecker_mul,
    b_mul_Jmat, Matrix.mul_one]
  rw [show (c X).B ⊗ₖ (Kmat c Y Z * ((c Y).B ⊗ₖ (c Z).B)) =
      (frameProj ω (c X).F ⊗ₖ Kmat c Y Z) * ((c X).B ⊗ₖ ((c Y).B ⊗ₖ (c Z).B)) by
    rw [← Matrix.mul_kronecker_mul, frameProj_mul_B]]
  rw [show (Kmat c X Y * ((c X).B ⊗ₖ (c Y).B)) ⊗ₖ (c Z).B =
      (Kmat c X Y ⊗ₖ frameProj ω (c Z).F) * (((c X).B ⊗ₖ (c Y).B) ⊗ₖ (c Z).B) by
    rw [← Matrix.mul_kronecker_mul, frameProj_mul_B]]
  rw [Matrix.mul_assoc (frameProj ω (c X).F ⊗ₖ Kmat c Y Z), kron_assoc_ofEquiv]
  simp only [← Matrix.mul_assoc]
  congr 1
  rw [show Kmat c X Y = (blk ω ((c X).F.tensor (c Y).F) (c (X ⊗ Y)).F (𝟙 _)).submatrix id
      (prodIdx ω.n (c X).F (c Y).F) from rfl,
    show Kmat c Y Z = (blk ω ((c Y).F.tensor (c Z).F) (c (Y ⊗ Z)).F (𝟙 _)).submatrix id
      (prodIdx ω.n (c Y).F (c Z).F) from rfl]
  rw [kron_submatrix_left, kron_submatrix_right, mul_submatrix_id, mul_submatrix_id,
    Matrix.mul_assoc, kmat_mul_kron', mul_submatrix_id, blk_comp, kmat_mul_kron', mul_ofEquiv]
  ext w ⟨⟨x, y⟩, z⟩
  simp only [Matrix.submatrix_apply, id, Prod.map, Equiv.prodAssoc_apply, id_tensorHom_id,
    Category.id_comp]
  rw [← Category.comp_id (α_ X Y Z).hom]
  exact blk_assoc ω (c X).F (c Y).F (c Z).F (c (X ⊗ (Y ⊗ Z))).F (𝟙 _) w x y z

/-- **The tensor structure is unital on the left**, for coordinates of the empty word on the
unit. -/
theorem J_unitLeft (hc : c (𝟙_ C) = unitCoord ω) (h : (c (𝟙_ C)).m = 1) (X : C) :
    cmap c (λ_ X).hom * Jmat c (𝟙_ C) X =
      ofEquiv ((Equiv.prodCongr (finCongr h) (Equiv.refl _)).trans
        (Equiv.uniqueProd (Fin (c X).m) (Fin 1))) := by
  apply (c X).cancel
  rw [← Matrix.mul_assoc, b_mul_cmap, Matrix.mul_assoc, b_mul_Jmat, ← Matrix.mul_assoc,
    blk_mul_Kmat, mul_ofEquiv]
  generalize c (𝟙_ C) = κ at h hc ⊢
  subst hc
  ext y ⟨i, x⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, sum_unitIdx ω]
  have e : ∀ v : FIdx ω.n (c X).F,
      (blk ω ((unitCoord ω).F.tensor (c X).F) (c X).F (λ_ X).hom).submatrix id
          (prodIdx ω.n (unitCoord ω).F (c X).F) y (⟨(), ()⟩, v) *
        ((unitCoord ω).B ⊗ₖ (c X).B) (⟨(), ()⟩, v) (i, x) = frameProj ω (c X).F y v * (c X).B v x := by
    intro v
    rw [Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
    have hb : (unitCoord ω).B ⟨(), ()⟩ i = 1 := rfl
    rw [hb, one_mul, ← Category.comp_id (λ_ X).hom]
    exact congrArg (· * (c X).B v x) (blk_leftUnitor ω (c X).F (c X).F (𝟙 X) y v)
  rw [Finset.sum_congr rfl fun v _ => e v, ← Matrix.mul_apply, frameProj_mul_B]
  rfl

/-- **The tensor structure is unital on the right**, for coordinates of the empty word on the
unit. -/
theorem j_unitRight (hc : c (𝟙_ C) = unitCoord ω) (h : (c (𝟙_ C)).m = 1) (X : C) :
    cmap c (ρ_ X).hom * Jmat c X (𝟙_ C) =
      ofEquiv ((Equiv.prodCongr (Equiv.refl _) (finCongr h)).trans
        (Equiv.prodUnique (Fin (c X).m) (Fin 1))) := by
  apply (c X).cancel
  rw [← Matrix.mul_assoc, b_mul_cmap, Matrix.mul_assoc, b_mul_Jmat, ← Matrix.mul_assoc,
    blk_mul_Kmat, mul_ofEquiv]
  generalize c (𝟙_ C) = κ at h hc ⊢
  subst hc
  ext y ⟨x, i⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type_right, sum_unitIdx ω]
  have e : ∀ v : FIdx ω.n (c X).F,
      (blk ω ((c X).F.tensor (unitCoord ω).F) (c X).F (ρ_ X).hom).submatrix id
          (prodIdx ω.n (c X).F (unitCoord ω).F) y (v, ⟨(), ()⟩) *
        ((c X).B ⊗ₖ (unitCoord ω).B) (v, ⟨(), ()⟩) (x, i) = frameProj ω (c X).F y v * (c X).B v x := by
    intro v
    rw [Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
    have hb : (unitCoord ω).B ⟨(), ()⟩ i = 1 := rfl
    rw [hb, mul_one, ← Category.comp_id (ρ_ X).hom]
    exact congrArg (· * (c X).B v x) (blk_rightUnitor ω (c X).F (c X).F (𝟙 X) y v)
  rw [Finset.sum_congr rfl fun v _ => e v, ← Matrix.mul_apply, frameProj_mul_B]
  rfl

end Tensor

end SymPlGH.Tensor.Symmetry
