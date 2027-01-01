module

public import SymPlGH.Evaluation.Symmetric.ReadingDiagram
public import SymPlGH.Evaluation.Symmetric.CentralPointsTensor

/-!
# Tensor points of a reading

See Lemma 17.19. The points `p_g ⊗ z_i ⊗ z_j` with unit constraints are
orthonormal and complete by tensoring the two orthogonal sum decompositions of the unit copies. The hexagon moves the
three factors past a letter in succession; on a point each move is literal, so the composite is literal. To copy,
apply the three coproducts and use these passages to group the first and second copies in order.
For a reading `R` of an alphabet, the tensor of a point of the reading of `X` and a point of the reading of `Y` is a
point of the reading of `X ⊗ Y` through the tensor comparison (`GeneratedReading.tensorPoint`).

* The reading of a tensor of diagrams of chosen maps acts on tensor points factor by factor
  (`tensorPoint_diag_tensor`); the associator diagram and its adjoint regroup them (`tensorPoint_diag_assoc`,
  `tensorPoint_diag_assoc_adjoint`), and the left unitor diagram deletes a unit factor (`tensorPoint_diag_unitL`).
* A point passes a map from `X ⊗ Y` to `Y ⊗ X` literally (`PointPasses`) when the map moves it past the reading of `Y`
  as the unit is moved; then the map exchanges the factors of every tensor point with that point first
  (`tensorPoint_pass`), and a passage cut down by projections fixing the point keeps the projection of `Y`
  (`PointPasses.proj`).
* Tensor points of two orthonormal families are orthonormal, and their projections sum to the tensor of the two sums
  (`tensorPoint_family_orth`, `tensorPoint_family_sum`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word OrderedCoordinateMatrix

universe u v

namespace GeneratedReading

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
variable {L : Type} {F : Alphabet L} (R : GeneratedReading d F)

/-- **The tensor of two points of a reading**, through the tensor comparison. -/
def tensorPoint {X Y : Word L} (p : 𝟙_ Q ⟶ R.w X) (q : 𝟙_ Q ⟶ R.w Y) : 𝟙_ Q ⟶ R.w (.tensor X Y) :=
  OpenedPoints.tensorPt p q ≫ (R.e X Y).inv

/-- A tensor point followed by the tensorator is the tensor of the two points. -/
theorem tensorPoint_e_hom {X Y : Word L} (p : 𝟙_ Q ⟶ R.w X) (q : 𝟙_ Q ⟶ R.w Y) :
    R.tensorPoint p q ≫ (R.e X Y).hom = OpenedPoints.tensorPt p q := by
  rw [tensorPoint, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Tensor points are homogeneous in the left point. -/
theorem tensorPoint_smul_left {X Y : Word L} (c : ℂ) (p : 𝟙_ Q ⟶ R.w X) (q : 𝟙_ Q ⟶ R.w Y) :
    R.tensorPoint (c • p) q = c • R.tensorPoint p q := by
  rw [tensorPoint, tensorPoint, OpenedPoints.tensorPt_smul_left, Linear.smul_comp]

/-- Tensor points are homogeneous in the right point. -/
theorem tensorPoint_smul_right {X Y : Word L} (c : ℂ) (p : 𝟙_ Q ⟶ R.w X) (q : 𝟙_ Q ⟶ R.w Y) :
    R.tensorPoint p (c • q) = c • R.tensorPoint p q := by
  rw [tensorPoint, tensorPoint, OpenedPoints.tensorPt_smul_right, Linear.smul_comp]

/-- The adjoint of the inverse tensorator is the tensorator. -/
theorem adjoint_e_inv (X Y : Word L) : d.adjoint (R.e X Y).inv = (R.e X Y).hom := by
  rw [← R.e_unitary, d.adjoint_adjoint]

/-- The adjoint of the inverse unit isomorphism is the unit isomorphism. -/
theorem adjoint_e₀_inv : d.adjoint R.e₀.inv = R.e₀.hom := by
  rw [← R.e₀_unitary, d.adjoint_adjoint]

/-- A tensor point followed by the adjoint of another. -/
theorem tensorPoint_comp_adjoint {X Y : Word L} (p p' : 𝟙_ Q ⟶ R.w X) (q q' : 𝟙_ Q ⟶ R.w Y) :
    R.tensorPoint p q ≫ d.adjoint (R.tensorPoint p' q') =
      OpenedPoints.tensorPt p q ≫ d.adjoint (OpenedPoints.tensorPt p' q') := by
  rw [tensorPoint, tensorPoint, d.adjoint_comp, adjoint_e_inv, Category.assoc, Iso.inv_hom_id_assoc]

/-- The adjoint of a tensor point followed by another. -/
theorem adjoint_tensorPoint_comp {X Y : Word L} (p p' : 𝟙_ Q ⟶ R.w X) (q q' : 𝟙_ Q ⟶ R.w Y) :
    d.adjoint (R.tensorPoint p q) ≫ R.tensorPoint p' q' =
      (R.e X Y).hom ≫ (d.adjoint (OpenedPoints.tensorPt p q) ≫ OpenedPoints.tensorPt p' q') ≫ (R.e X Y).inv := by
  rw [tensorPoint, tensorPoint, d.adjoint_comp, adjoint_e_inv]
  simp only [Category.assoc]

/-- **Tensor points of two orthonormal families are orthonormal**, numbered by `finProdFinEquiv`. -/
theorem tensorPoint_family_orth {X Y : Word L} {D₁ D₂ : ℕ} (p : Fin D₁ → (𝟙_ Q ⟶ R.w X))
    (q : Fin D₂ → (𝟙_ Q ⟶ R.w Y)) (hp : ∀ i j, p j ≫ d.adjoint (p i) = if i = j then 𝟙 _ else 0)
    (hq : ∀ i j, q j ≫ d.adjoint (q i) = if i = j then 𝟙 _ else 0) (i j : Fin (D₁ * D₂)) :
    R.tensorPoint (p (finProdFinEquiv.symm j).1) (q (finProdFinEquiv.symm j).2) ≫
        d.adjoint (R.tensorPoint (p (finProdFinEquiv.symm i).1) (q (finProdFinEquiv.symm i).2)) =
      if i = j then 𝟙 _ else 0 := by
  rw [tensorPoint_comp_adjoint]
  exact OpenedPoints.tensorPt_family_orth p q hp hq i j

/-- **The projections onto the tensor points of two families sum to the tensor of the two sums.** -/
theorem tensorPoint_family_sum {X Y : Word L} {D₁ D₂ : ℕ} (p : Fin D₁ → (𝟙_ Q ⟶ R.w X))
    (q : Fin D₂ → (𝟙_ Q ⟶ R.w Y)) :
    ∑ i : Fin (D₁ * D₂), d.adjoint (R.tensorPoint (p (finProdFinEquiv.symm i).1) (q (finProdFinEquiv.symm i).2)) ≫
        R.tensorPoint (p (finProdFinEquiv.symm i).1) (q (finProdFinEquiv.symm i).2) =
      (R.e X Y).hom ≫ ((∑ i, d.adjoint (p i) ≫ p i) ⊗ₘ (∑ j, d.adjoint (q j) ≫ q j)) ≫ (R.e X Y).inv := by
  simp only [adjoint_tensorPoint_comp]
  rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, OpenedPoints.tensorPt_family_sum]

/-! ## Diagrams of chosen maps on tensor points -/

variable {Gen : Word L → Word L → Type} (read : ∀ {X Y : Word L}, Gen X Y → F.homSpan X Y)

/-- **The reading of a tensor of diagrams acts on tensor points factor by factor.** -/
theorem tensorPoint_diag_tensor {X Y Z W : Word L} (D₁ : Diagram Gen X Y) (D₂ : Diagram Gen Z W)
    (p : 𝟙_ Q ⟶ R.w X) (q : 𝟙_ Q ⟶ R.w Z) :
    R.tensorPoint p q ≫ R.diag read (.tensor D₁ D₂) =
      R.tensorPoint (p ≫ R.diag read D₁) (q ≫ R.diag read D₂) := by
  rw [diag]
  unfold tensorPoint
  rw [Category.assoc, Iso.inv_hom_id_assoc, OpenedPoints.tensorPt_tensorHom_assoc]

/-- **The associator diagram regroups tensor points.** -/
theorem tensorPoint_diag_assoc {X Y Z : Word L} (a : 𝟙_ Q ⟶ R.w X) (b : 𝟙_ Q ⟶ R.w Y) (c : 𝟙_ Q ⟶ R.w Z) :
    R.tensorPoint (R.tensorPoint a b) c ≫ R.diag read (.assoc X Y Z) = R.tensorPoint a (R.tensorPoint b c) := by
  rw [diag]
  unfold tensorPoint
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [OpenedPoints.tensorPt_whiskerRight_assoc]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [OpenedPoints.tensorPt_assoc_assoc, OpenedPoints.tensorPt_whiskerLeft_assoc]

/-- The reading of the adjoint of the associator diagram. -/
theorem diag_assoc_adjoint (X Y Z : Word L) :
    R.diag read (.adjoint (.assoc X Y Z)) =
      (R.e X (.tensor Y Z)).hom ≫ (R.w X ◁ (R.e Y Z).hom) ≫ (α_ (R.w X) (R.w Y) (R.w Z)).inv ≫
        ((R.e X Y).inv ▷ R.w Z) ≫ (R.e (.tensor X Y) Z).inv := by
  simp only [diag, d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, R.e_unitary, adjoint_e_inv,
    d.adjoint_associator, Category.assoc]

/-- **The adjoint of the associator diagram regroups tensor points.** -/
theorem tensorPoint_diag_assoc_adjoint {X Y Z : Word L} (a : 𝟙_ Q ⟶ R.w X) (b : 𝟙_ Q ⟶ R.w Y)
    (c : 𝟙_ Q ⟶ R.w Z) :
    R.tensorPoint a (R.tensorPoint b c) ≫ R.diag read (.adjoint (.assoc X Y Z)) =
      R.tensorPoint (R.tensorPoint a b) c := by
  rw [diag_assoc_adjoint]
  unfold tensorPoint
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [OpenedPoints.tensorPt_whiskerLeft_assoc]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [OpenedPoints.tensorPt_assoc_inv_assoc, OpenedPoints.tensorPt_whiskerRight_assoc]

/-- **The left unitor diagram deletes a unit factor.** -/
theorem tensorPoint_diag_unitL {X : Word L} (q : 𝟙_ Q ⟶ R.w X) :
    R.tensorPoint R.e₀.inv q ≫ R.diag read (.unitL X) = q := by
  rw [diag]
  unfold tensorPoint
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [OpenedPoints.tensorPt_whiskerRight_assoc, Iso.inv_hom_id, OpenedPoints.tensorPt_leftUnitor]

/-! ## Literal passages of points -/

/-- **A point passes a map literally**: the map from `X ⊗ Y` to `Y ⊗ X` moves the point past the reading of `Y` as the
unit is moved. -/
def PointPasses {X Y : Word L} (x : 𝟙_ Q ⟶ R.w X) (c : R.w (.tensor X Y) ⟶ R.w (.tensor Y X)) : Prop :=
  (x ▷ R.w Y) ≫ (R.e X Y).inv ≫ c ≫ (R.e Y X).hom = (λ_ _).hom ≫ (ρ_ _).inv ≫ (R.w Y ◁ x)

variable {R}

/-- **A map passed literally by a point exchanges the factors of every tensor point with that point first.** -/
theorem tensorPoint_pass {X Y : Word L} {x : 𝟙_ Q ⟶ R.w X} {c : R.w (.tensor X Y) ⟶ R.w (.tensor Y X)}
    (h : R.PointPasses x c) (y : 𝟙_ Q ⟶ R.w Y) : R.tensorPoint x y ≫ c = R.tensorPoint y x := by
  have h' : (x ▷ R.w Y) ≫ ((R.e X Y).inv ≫ c ≫ (R.e Y X).hom) = (λ_ _).hom ≫ (ρ_ _).inv ≫ (R.w Y ◁ x) := h
  unfold tensorPoint
  rw [Category.assoc]
  calc OpenedPoints.tensorPt x y ≫ (R.e X Y).inv ≫ c
      = OpenedPoints.tensorPt x y ≫ ((R.e X Y).inv ≫ c ≫ (R.e Y X).hom) ≫ (R.e Y X).inv := by
        simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    _ = OpenedPoints.tensorPt y x ≫ (R.e Y X).inv := by
        rw [OpenedPoints.tensorPt_pass_assoc _ x y h']

/-- **A passage cut down by projections fixing the point** is passed literally up to the projection of the other
word. -/
theorem PointPasses.proj {X Y : Word L} {x : 𝟙_ Q ⟶ R.w X} {c : R.w (.tensor X Y) ⟶ R.w (.tensor Y X)}
    (h : R.PointPasses x c) (PX : R.w X ⟶ R.w X) (PY : R.w Y ⟶ R.w Y) (hx : x ≫ PX = x)
    (hPY : PY ≫ PY = PY) :
    (x ▷ R.w Y) ≫ (R.e X Y).inv ≫ ((R.e X Y).hom ≫ (PX ⊗ₘ PY) ≫ (R.e X Y).inv) ≫ c ≫
        ((R.e Y X).hom ≫ (PY ⊗ₘ PX) ≫ (R.e Y X).inv) ≫ (R.e Y X).hom =
      (λ_ _).hom ≫ PY ≫ (ρ_ _).inv ≫ (R.w Y ◁ x) := by
  have h' : (x ▷ R.w Y) ≫ (R.e X Y).inv ≫ c ≫ (R.e Y X).hom = (λ_ _).hom ≫ (ρ_ _).inv ≫ (R.w Y ◁ x) := h
  have e1 : (x ▷ R.w Y) ≫ (PX ⊗ₘ PY) = (𝟙_ Q ◁ PY) ≫ (x ▷ R.w Y) := by
    rw [tensorHom_def', ← whisker_exchange_assoc, ← comp_whiskerRight, hx]
  have e2 : (R.w Y ◁ x) ≫ (PY ⊗ₘ PX) = (PY ▷ 𝟙_ Q) ≫ (R.w Y ◁ x) := by
    rw [MonoidalCategory.tensorHom_def, whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp, hx]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [reassoc_of% e1, reassoc_of% h', e2, leftUnitor_naturality_assoc, ← rightUnitor_inv_naturality_assoc,
    reassoc_of% hPY]

end GeneratedReading

end SymPlGH.Evaluation.Symmetric
