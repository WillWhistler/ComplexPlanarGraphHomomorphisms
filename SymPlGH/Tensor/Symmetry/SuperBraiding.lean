module

public import SymPlGH.Tensor.Symmetry.SuperCoherence
public import SymPlGH.Tensor.Symmetry.Generation
public import SymPlGH.Evaluation.Symmetric.Fibre

/-!
# The grading and the super flip

Theorem 13.32: the original symmetry is restored by grading each image by its two sign projections; the
original swap acts by `u_i ⊗ v_j ↦ (-1)^{ij} v_j ⊗ u_i` on homogeneous vectors (minus has bit one), all old
arrows are even, and the tensor comparison respects the grades.

The coordinates are built from an ordinary fibre for the changed symmetry `c' = c σ`. The parity
of an object is read as `γ = ω(1 − 2 p)` (`gamma`): a self-adjoint involution commuting with every
reading (`gamma_even`), multiplicative through the tensor structure (`j_gamma`) since
`1 − 2 p_{XY} = (1 − 2 p_X) ⊗ (1 − 2 p_Y)` (`gradeArrow_tensor`), and trivial on the unit. The
changed symmetry is read as the coordinate flip through `J` (`cmap_changed`, from the flip of
words, `blk_changed`), and the sign operator `1 − 2 p ⊗ p` as `½(1 + γ ⊗ 1 + 1 ⊗ γ − γ ⊗ γ)`. Hence
the original symmetry is the super flip (`cmap_braiding`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Tensor.Symmetry

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Fibres SymPlGH.Decision.Spaces.Words
open SymPlGH.CompactOpening OrderedCoordinateMatrix SymPlGH.Evaluation.Symmetric
open scoped Matrix Kronecker

universe u v

/-- Conjugating a Kronecker product by the factor-swap permutation matrices swaps the two factors. -/
theorem kron_comm_ofEquiv {α β α' β' : Type*} [Fintype α] [Fintype β] [Fintype α'] [Fintype β']
    [DecidableEq α] [DecidableEq β] [DecidableEq α'] [DecidableEq β']
    (A : Matrix β' β ℂ) (D : Matrix α' α ℂ) :
    (A ⊗ₖ D) * ofEquiv (Equiv.prodComm α β) = ofEquiv (Equiv.prodComm α' β') * (D ⊗ₖ A) := by
  rw [mul_ofEquiv, ofEquiv_mul]
  ext ⟨i, j⟩ ⟨k, l⟩
  simp [Matrix.kroneckerMap_apply, mul_comm]

/-- The super flip correction is half the sum of the grading terms. -/
theorem superFlip_eq {m n : ℕ} (γX : Matrix (Fin m) (Fin m) ℂ) (γY : Matrix (Fin n) (Fin n) ℂ) :
    (1 : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) -
        (2 : ℂ) • (((1 / 2 : ℂ) • (1 - γX)) ⊗ₖ ((1 / 2 : ℂ) • (1 - γY))) =
      (1 / 2 : ℂ) • (1 + γX ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ) +
        (1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ γY - γX ⊗ₖ γY) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Prod.mk.injEq, smul_eq_mul]
  by_cases hik : i = k <;> by_cases hjl : j = l <;> simp [hik, hjl] <;> ring

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RightRigidCategory C]
  {d : MonoidalDagger C} (S : SymmetricSetting d)

/-- The grading arrow `1 − 2 p`. -/
def gradeArrow (X : C) : X ⟶ X := 𝟙 X - (2 : ℂ) • S.parity X

/-- The grading of a tensor is the tensor of the gradings. -/
theorem gradeArrow_tensor (X Y : C) :
    gradeArrow S (X ⊗ Y) = gradeArrow S X ⊗ₘ gradeArrow S Y := by
  simp only [gradeArrow, S.parity_tensor, SymmetricSetting.plus, tensorHom_sub, sub_tensorHom,
    smul_tensorHom, tensorHom_smul, id_tensorHom_id, smul_add, smul_sub, smul_smul]
  module

/-- The grading is natural. -/
theorem gradeArrow_natural {X Y : C} (f : X ⟶ Y) : f ≫ gradeArrow S Y = gradeArrow S X ≫ f := by
  simp only [gradeArrow, Preadditive.comp_sub, Preadditive.sub_comp, Linear.comp_smul,
    Linear.smul_comp, S.parity_natural, Category.comp_id, Category.id_comp]

/-- The grading is an involution. -/
theorem gradeArrow_sq (X : C) : gradeArrow S X ≫ gradeArrow S X = 𝟙 X := by
  simp only [gradeArrow, Preadditive.comp_sub, Preadditive.sub_comp, Linear.comp_smul,
    Linear.smul_comp, S.parity_idem, Category.comp_id, Category.id_comp]
  module

/-- The grading is self-adjoint. -/
theorem gradeArrow_adjoint (X : C) : d.adjoint (gradeArrow S X) = gradeArrow S X := by
  simp only [gradeArrow, map_sub, map_smulₛₗ, d.adjoint_id, S.parity_adjoint, map_ofNat]

/-- The grading of the unit is the identity. -/
theorem gradeArrow_unit : gradeArrow S (𝟙_ C) = 𝟙 _ := by
  simp [gradeArrow, S.parity_unit]

/-- The braiding is the sign operator followed by the changed braiding. -/
theorem braiding_eq_signOp (X Y : C) :
    (β_ X Y).hom = S.signOp X Y ≫ (S.changedBraiding X Y).hom := by
  simp only [SymmetricSetting.changedBraiding]
  rw [← Category.assoc, S.signOp_sq, Category.id_comp]

variable {V : Bool → C} (ω : WordReading d V)
  (hβ : ∀ U W : Word Bool, ω.map (U := .tensor U W) (U' := .tensor W U)
    (S.changedBraiding (real V U) (real V W)).hom =
      ofEquiv (Equiv.prodComm (Word.Index (fun _ : Bool => ω.n) U) (Word.Index (fun _ : Bool => ω.n) W)))

include hβ in
/-- The changed symmetry on block matrices of tensor frames. -/
theorem blk_changed {X Y W : C} (F : WordFrame d V X) (G : WordFrame d V Y) (E : WordFrame d V W)
    (g : Y ⊗ X ⟶ W) (w : FIdx ω.n E) (x : FIdx ω.n F) (y : FIdx ω.n G) :
    blk ω (F.tensor G) E ((S.changedBraiding X Y).hom ≫ g) w (prodIdx ω.n F G (x, y)) =
      blk ω (G.tensor F) E g w (prodIdx ω.n G F (y, x)) := by
  rw [blk_apply, blk_apply]
  have e : d.adjoint (F.a x.1 ⊗ₘ G.a y.1) ≫ ((S.changedBraiding X Y).hom ≫ g) ≫ E.a w.1 =
      (S.changedBraiding _ _).hom ≫ (d.adjoint (G.a y.1 ⊗ₘ F.a x.1) ≫ g ≫ E.a w.1) := by
    rw [adjoint_tensorHom, adjoint_tensorHom, ← Category.assoc, ← Category.assoc,
      S.changed_tensorHom, Category.assoc, Category.assoc]
  change ω.map (U := .tensor (F.U x.1) (G.U y.1)) (d.adjoint (F.a x.1 ⊗ₘ G.a y.1) ≫
    ((S.changedBraiding X Y).hom ≫ g) ≫ E.a w.1) w.2 (x.2, y.2) = _
  rw [e, ω.map_comp (U := .tensor (F.U x.1) (G.U y.1)) (U' := .tensor (G.U y.1) (F.U x.1))]
  rw [hβ, mul_ofEquiv]
  rfl

section Reading

variable {ω} (c : ∀ Y : C, FrameCoord ω Y)

/-- **The parity in coordinates.** -/
def gamma (X : C) : Matrix (Fin (c X).m) (Fin (c X).m) ℂ := cmap c (gradeArrow S X)

/-- The grading matrix squares to the identity. -/
theorem gamma_sq (X : C) : gamma S c X * gamma S c X = 1 := by
  rw [gamma, ← cmap_comp, gradeArrow_sq, cmap_id]

/-- The grading matrix is self-adjoint. -/
theorem gamma_adjoint (X : C) : (gamma S c X)ᴴ = gamma S c X := by
  rw [gamma, ← cmap_adjoint, gradeArrow_adjoint]

/-- Morphism matrices commute with the grading matrices. -/
theorem gamma_even {X Y : C} (f : X ⟶ Y) : cmap c f * gamma S c X = gamma S c Y * cmap c f := by
  rw [gamma, gamma, ← cmap_comp, ← cmap_comp, gradeArrow_natural]

/-- The grading matrix of the unit is the identity. -/
theorem gamma_unit : gamma S c (𝟙_ C) = 1 := by
  rw [gamma, gradeArrow_unit, cmap_id]

/-- The tensor comparison matrix intertwines the grading of a tensor product with the Kronecker
    product of the gradings. -/
theorem j_gamma (X Y : C) :
    gamma S c (X ⊗ Y) * Jmat c X Y = Jmat c X Y * (gamma S c X ⊗ₖ gamma S c Y) := by
  rw [gamma, gradeArrow_tensor, j_natural]
  rfl

/-- The parity in coordinates is half of one minus the grading. -/
theorem cmap_parity (X : C) : cmap c (S.parity X) = (1 / 2 : ℂ) • (1 - gamma S c X) := by
  rw [gamma, gradeArrow, map_sub, map_smul, cmap_id, sub_sub_cancel, smul_smul]
  norm_num

include hβ in
/-- The changed symmetry is read as the coordinate flip. -/
theorem cmap_changed (X Y : C) :
    cmap c (S.changedBraiding X Y).hom * Jmat c X Y =
      Jmat c Y X * ofEquiv (Equiv.prodComm (Fin (c X).m) (Fin (c Y).m)) := by
  apply (c (Y ⊗ X)).cancel
  rw [b_mul_cmap_assoc, b_mul_Jmat, ← Matrix.mul_assoc, blk_mul_Kmat, ← Matrix.mul_assoc,
    b_mul_Jmat, Matrix.mul_assoc, kron_comm_ofEquiv, ← Matrix.mul_assoc]
  congr 1
  rw [Kmat, mul_ofEquiv]
  ext w ⟨x, y⟩
  simp only [Matrix.submatrix_apply, id, Equiv.prodComm_apply, Prod.swap_prod_mk]
  rw [← Category.comp_id (S.changedBraiding X Y).hom]
  exact blk_changed S ω hβ (c X).F (c Y).F (c (Y ⊗ X)).F (𝟙 _) w x y

include hβ in
/-- **The original symmetry is the super flip through the tensor structure.** -/
theorem cmap_braiding (X Y : C) :
    cmap c (β_ X Y).hom * Jmat c X Y = Jmat c Y X * superFlipFin (gamma S c X) (gamma S c Y) := by
  have hsign : cmap c (S.signOp X Y) * Jmat c X Y =
      Jmat c X Y * (1 - (2 : ℂ) • (cmap c (S.parity X) ⊗ₖ cmap c (S.parity Y))) := by
    rw [SymmetricSetting.signOp, map_sub, map_smul, cmap_id, Matrix.sub_mul, Matrix.smul_mul,
      j_natural, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul]
  rw [braiding_eq_signOp, cmap_comp, Matrix.mul_assoc, hsign, ← Matrix.mul_assoc, cmap_changed S hβ c,
    Matrix.mul_assoc, cmap_parity, cmap_parity, superFlip_eq, superFlipFin]

end Reading

end SymPlGH.Tensor.Symmetry
