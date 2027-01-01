module

public import SymPlGH.Tensor.Symmetry.SuperCoherence

/-!
# Snakes in coordinates

Theorem 13.32, positive traces: the two cup matrices are transposes under the changed
flip, so the snakes make each a unitary identification with the conjugate space.

Through the tensor structure, whiskerings are Kronecker products (`cmap_whiskerRight_J`,
`cmap_whiskerLeft_J`) and the coherence maps are coordinate permutations. A state `u : 1 → A ⊗ B`
has the coordinate column `J* ω(u)` (`stateCol`) and a costate `t : B ⊗ C → 1` the coordinate row
`ω(t) J` (`costRow`). A snake built from them, `λ⁻¹ (u ⊗ 1) α (1 ⊗ t) ρ`, is read as the contraction
of the column with the row over `B` (`cmap_snake`), and so is the mirror snake
`ρ⁻¹ (1 ⊗ u) α⁻¹ (t ⊗ 1) λ` (`cmap_snake'`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Tensor.Symmetry

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.CompactOpening OrderedCoordinateMatrix
open scoped Matrix Kronecker

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  {d : MonoidalDagger C} {V : Bool → C} {ω : WordReading d V} (c : ∀ Y : C, FrameCoord ω Y)

/-- `J` is unitary. -/
theorem J_inv (X Y : C) : Jmat c X Y * (Jmat c X Y)ᴴ = 1 := (j_unitary c X Y).2

/-- The tensor comparison matrix is an isometry. -/
theorem j_inv' (X Y : C) : (Jmat c X Y)ᴴ * Jmat c X Y = 1 := (j_unitary c X Y).1

/-- The coordinate matrix of a right whiskering, after the comparison matrix, is the comparison
    matrix after the Kronecker product with the identity. -/
theorem cmap_whiskerRight_J {X Y : C} (f : X ⟶ Y) (Z : C) {ι : Type*}
    (M : Matrix (Fin (c X).m × Fin (c Z).m) ι ℂ) :
    cmap c (f ▷ Z) * (Jmat c X Z * M) =
      Jmat c Y Z * ((cmap c f ⊗ₖ (1 : Matrix (Fin (c Z).m) (Fin (c Z).m) ℂ)) * M) := by
  rw [← tensorHom_id, ← Matrix.mul_assoc, j_natural, cmap_id, Matrix.mul_assoc]

/-- The coordinate matrix of a left whiskering, after the comparison matrix, is the comparison
    matrix after the Kronecker product with the identity on the left. -/
theorem cmap_whiskerLeft_J (Z : C) {X Y : C} (f : X ⟶ Y) {ι : Type*}
    (M : Matrix (Fin (c Z).m × Fin (c X).m) ι ℂ) :
    cmap c (Z ◁ f) * (Jmat c Z X * M) =
      Jmat c Z Y * (((1 : Matrix (Fin (c Z).m) (Fin (c Z).m) ℂ) ⊗ₖ cmap c f) * M) := by
  rw [← id_tensorHom, ← Matrix.mul_assoc, j_natural, cmap_id, Matrix.mul_assoc]

/-- The associator in coordinates intertwines the two `J` composites. -/
theorem cmap_assoc_J (X Y Z : C) {ι : Type*}
    (M : Matrix ((Fin (c X).m × Fin (c Y).m) × Fin (c Z).m) ι ℂ) :
    cmap c (α_ X Y Z).hom * (Jmat c (X ⊗ Y) Z * ((Jmat c X Y ⊗ₖ 1) * M)) =
      Jmat c X (Y ⊗ Z) * ((1 ⊗ₖ Jmat c Y Z) *
        (ofEquiv (Equiv.prodAssoc (Fin (c X).m) (Fin (c Y).m) (Fin (c Z).m)) * M)) := by
  simp only [← Matrix.mul_assoc]
  rw [J_assoc]

/-- The inverse associator in coordinates intertwines the two `J` composites. -/
theorem cmap_assoc_inv_J (X Y Z : C) {ι : Type*}
    (M : Matrix (Fin (c X).m × (Fin (c Y).m × Fin (c Z).m)) ι ℂ) :
    cmap c (α_ X Y Z).inv * (Jmat c X (Y ⊗ Z) * ((1 ⊗ₖ Jmat c Y Z) * M)) =
      Jmat c (X ⊗ Y) Z * ((Jmat c X Y ⊗ₖ 1) *
        (ofEquiv (Equiv.prodAssoc (Fin (c X).m) (Fin (c Y).m) (Fin (c Z).m)).symm * M)) := by
  have h := J_assoc c X Y Z
  have e : Jmat c X (Y ⊗ Z) * (1 ⊗ₖ Jmat c Y Z) =
      cmap c (α_ X Y Z).hom * Jmat c (X ⊗ Y) Z * (Jmat c X Y ⊗ₖ 1) *
        ofEquiv (Equiv.prodAssoc (Fin (c X).m) (Fin (c Y).m) (Fin (c Z).m)).symm := by
    rw [h, Matrix.mul_assoc _ (ofEquiv _), ofEquiv_trans, Equiv.symm_trans_self, ofEquiv_refl,
      Matrix.mul_one]
  calc _ = cmap c (α_ X Y Z).inv * (Jmat c X (Y ⊗ Z) * (1 ⊗ₖ Jmat c Y Z)) * M := by
        simp only [Matrix.mul_assoc]
    _ = cmap c (α_ X Y Z).inv * (cmap c (α_ X Y Z).hom * Jmat c (X ⊗ Y) Z * (Jmat c X Y ⊗ₖ 1) *
        ofEquiv (Equiv.prodAssoc (Fin (c X).m) (Fin (c Y).m) (Fin (c Z).m)).symm) * M := by rw [e]
    _ = _ := by
        simp only [← Matrix.mul_assoc]
        rw [← cmap_comp, Iso.hom_inv_id, cmap_id, Matrix.one_mul]

section Units

variable (hc : c (𝟙_ C) = unitCoord ω) (h : (c (𝟙_ C)).m = 1)

include hc in
/-- The inverse left unitor in coordinates is `J` times a reindexing. -/
theorem cmap_leftUnitor_inv (X : C) :
    cmap c (λ_ X).inv = Jmat c (𝟙_ C) X *
      ofEquiv ((Equiv.prodCongr (finCongr h) (Equiv.refl _)).trans
        (Equiv.uniqueProd (Fin (c X).m) (Fin 1))).symm := by
  have hJ := J_unitLeft c hc h X
  calc cmap c (λ_ X).inv = cmap c (λ_ X).inv * (cmap c (λ_ X).hom * Jmat c (𝟙_ C) X *
        ofEquiv ((Equiv.prodCongr (finCongr h) (Equiv.refl _)).trans
          (Equiv.uniqueProd (Fin (c X).m) (Fin 1))).symm) := by
        rw [hJ, ofEquiv_trans, Equiv.symm_trans_self, ofEquiv_refl, Matrix.mul_one]
    _ = _ := by
        simp only [← Matrix.mul_assoc]
        rw [← cmap_comp, Iso.hom_inv_id, cmap_id, Matrix.one_mul]

include hc in
/-- The inverse right unitor in coordinates is `J` times a reindexing. -/
theorem cmap_rightUnitor_inv (X : C) :
    cmap c (ρ_ X).inv = Jmat c X (𝟙_ C) *
      ofEquiv ((Equiv.prodCongr (Equiv.refl _) (finCongr h)).trans
        (Equiv.prodUnique (Fin (c X).m) (Fin 1))).symm := by
  have hJ := j_unitRight c hc h X
  calc cmap c (ρ_ X).inv = cmap c (ρ_ X).inv * (cmap c (ρ_ X).hom * Jmat c X (𝟙_ C) *
        ofEquiv ((Equiv.prodCongr (Equiv.refl _) (finCongr h)).trans
          (Equiv.prodUnique (Fin (c X).m) (Fin 1))).symm) := by
        rw [hJ, ofEquiv_trans, Equiv.symm_trans_self, ofEquiv_refl, Matrix.mul_one]
    _ = _ := by
        simp only [← Matrix.mul_assoc]
        rw [← cmap_comp, Iso.hom_inv_id, cmap_id, Matrix.one_mul]

/-- The single coordinate of the unit. -/
def u₀ : Fin (c (𝟙_ C)).m := (finCongr h).symm 0

/-- The unit has a single coordinate. -/
theorem eq_u₀ (i : Fin (c (𝟙_ C)).m) : i = u₀ c h := by
  apply (finCongr h).injective
  simp [u₀, Fin.fin_one_eq_zero ((finCongr h) i)]

/-- The coordinate column of a state. -/
def stateCol {A B : C} (s : 𝟙_ C ⟶ A ⊗ B) : Matrix (Fin (c A).m × Fin (c B).m) (Fin (c (𝟙_ C)).m) ℂ :=
  (Jmat c A B)ᴴ * cmap c s

/-- The coordinate row of a costate. -/
def costRow {A B : C} (t : A ⊗ B ⟶ 𝟙_ C) : Matrix (Fin (c (𝟙_ C)).m) (Fin (c A).m × Fin (c B).m) ℂ :=
  cmap c t * Jmat c A B

/-- The coordinate matrix of a state is the comparison matrix times its state column. -/
theorem cmap_state {A B : C} (s : 𝟙_ C ⟶ A ⊗ B) : cmap c s = Jmat c A B * stateCol c s := by
  rw [stateCol, ← Matrix.mul_assoc, J_inv, Matrix.one_mul]

include hc in
/-- **A snake is the contraction of a column with a row.** -/
theorem cmap_snake {A B Z : C} (s : 𝟙_ C ⟶ A ⊗ B) (t : B ⊗ Z ⟶ 𝟙_ C) :
    cmap c ((λ_ Z).inv ≫ (s ▷ Z) ≫ (α_ A B Z).hom ≫ (A ◁ t) ≫ (ρ_ A).hom) =
      Matrix.of fun i l => ∑ b, stateCol c s (i, b) (u₀ c h) * costRow c t (u₀ c h) (b, l) := by
  simp only [cmap_comp, Matrix.mul_assoc]
  rw [cmap_leftUnitor_inv c hc h, cmap_whiskerRight_J]
  rw [show cmap c s ⊗ₖ (1 : Matrix (Fin (c Z).m) (Fin (c Z).m) ℂ) =
      (Jmat c A B ⊗ₖ (1 : Matrix (Fin (c Z).m) (Fin (c Z).m) ℂ)) *
        (stateCol c s ⊗ₖ (1 : Matrix (Fin (c Z).m) (Fin (c Z).m) ℂ)) by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, ← cmap_state]]
  rw [Matrix.mul_assoc (Jmat c A B ⊗ₖ (1 : Matrix (Fin (c Z).m) (Fin (c Z).m) ℂ)), cmap_assoc_J,
    cmap_whiskerLeft_J, ← Matrix.mul_assoc ((1 : Matrix (Fin (c A).m) (Fin (c A).m) ℂ) ⊗ₖ cmap c t),
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, ← Matrix.mul_assoc (cmap c (ρ_ A).hom),
    j_unitRight c hc h]
  rw [show cmap c t * Jmat c B Z = costRow c t from rfl]
  simp only [ofEquiv_mul, mul_ofEquiv]
  ext i l
  simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Equiv.symm_trans_apply, Equiv.prodCongr_symm,
    Equiv.prodCongr_apply, Equiv.prodAssoc_symm_apply, Equiv.prodAssoc_apply, id,
    Equiv.uniqueProd_symm_apply, Equiv.prodUnique_symm_apply, Equiv.refl_symm, Equiv.refl_apply,
    Prod.map, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_eq_single i (fun x _ hx => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hx])
    (by simp)]
  simp only [↓reduceIte]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [show (finCongr h).symm default = u₀ c h from rfl]
  ring

include hc in
/-- **A mirror snake is the contraction of a row with a column.** -/
theorem cmap_snake' {A B Z : C} (s : 𝟙_ C ⟶ B ⊗ A) (t : Z ⊗ B ⟶ 𝟙_ C) :
    cmap c ((ρ_ Z).inv ≫ (Z ◁ s) ≫ (α_ Z B A).inv ≫ (t ▷ A) ≫ (λ_ A).hom) =
      Matrix.of fun i l => ∑ b, costRow c t (u₀ c h) (l, b) * stateCol c s (b, i) (u₀ c h) := by
  simp only [cmap_comp, Matrix.mul_assoc]
  rw [cmap_rightUnitor_inv c hc h, cmap_whiskerLeft_J]
  rw [show (1 : Matrix (Fin (c Z).m) (Fin (c Z).m) ℂ) ⊗ₖ cmap c s =
      ((1 : Matrix (Fin (c Z).m) (Fin (c Z).m) ℂ) ⊗ₖ Jmat c B A) *
        ((1 : Matrix (Fin (c Z).m) (Fin (c Z).m) ℂ) ⊗ₖ stateCol c s) by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, ← cmap_state]]
  rw [Matrix.mul_assoc ((1 : Matrix (Fin (c Z).m) (Fin (c Z).m) ℂ) ⊗ₖ Jmat c B A), cmap_assoc_inv_J,
    cmap_whiskerRight_J, ← Matrix.mul_assoc (cmap c t ⊗ₖ (1 : Matrix (Fin (c A).m) (Fin (c A).m) ℂ)),
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, ← Matrix.mul_assoc (cmap c (λ_ A).hom),
    J_unitLeft c hc h]
  rw [show cmap c t * Jmat c Z B = costRow c t from rfl]
  simp only [ofEquiv_mul, mul_ofEquiv]
  ext i l
  simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Equiv.symm_trans_apply, Equiv.prodCongr_symm,
    Equiv.prodCongr_apply, Equiv.prodAssoc_symm_apply, Equiv.prodAssoc_apply, id,
    Equiv.uniqueProd_symm_apply, Equiv.prodUnique_symm_apply, Equiv.refl_symm, Equiv.refl_apply,
    Equiv.symm_symm, Prod.map, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_eq_single l (fun x _ hx => Finset.sum_eq_zero fun _ _ =>
    Finset.sum_eq_zero fun _ _ => by simp [hx]) (by simp)]
  simp only [↓reduceIte, Finset.sum_ite_eq, Finset.mem_univ]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [show (finCongr h).symm default = u₀ c h from rfl]

end Units

end SymPlGH.Tensor.Symmetry
