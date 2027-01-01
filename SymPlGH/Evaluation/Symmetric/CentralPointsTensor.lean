module

public import SymPlGH.Evaluation.Symmetric.OpenedPointsCentral
public import SymPlGH.Literature.CompactOpeningDaggerKaroubi

/-!
# Tensors of opened points and the cabled passage

See Section 17: this is one ordinary code of centre points, and each tag comes from an ordinary code with a literal
passage in the opening; the record code is the tensor of the code of the grades and the two centre
codes. The tensors of complete orthonormal
opened points of two objects are complete orthonormal opened points of their tensor (`OpenedPoints.tensor`), so the
tensor carries the half-braiding of a sum of units for which every tensor point is central
(`OpenedPoints.sumCentral`). The cabled passage of a tensor past an object, the second factor first, is passed
literally by a tensor of points as soon as each factor passes its own passage literally (`tensorPt_cabled`): the
hexagon moves the factors past the object in succession, and on points each move is literal. Likewise a point passes
the cabled passage of the point past a tensor, the first factor first, when it passes each factor (`point_cabled₂`).

Maps act on tensor points factor by factor (`OpenedPoints.tensorPt_tensorHom`), the associator regroups them, and a map
passed literally by the first factor exchanges the two factors (`OpenedPoints.tensorPt_pass`). Tensors of orthonormal
families are orthonormal, with the tensor of the two sums of projections (`OpenedPoints.tensorPt_family_orth`,
`OpenedPoints.tensorPt_family_sum`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q]

namespace OpenedPoints

/-- **The tensor of two points of the unit.** -/
def tensorPt {K₁ K₂ : Q} (p : 𝟙_ Q ⟶ K₁) (q : 𝟙_ Q ⟶ K₂) : 𝟙_ Q ⟶ K₁ ⊗ K₂ :=
  (λ_ (𝟙_ Q)).inv ≫ (p ⊗ₘ q)

variable {d : MonoidalDagger Q}

/-- The adjoint of the inverse left unitor is the left unitor. -/
theorem adjoint_leftUnitor_inv' (X : Q) : d.adjoint (λ_ X).inv = (λ_ X).hom := by
  rw [← d.adjoint_leftUnitor, d.adjoint_adjoint]

/-- The adjoint of a tensor of points is the tensor of the adjoints. -/
theorem adjoint_tensorPt {K₁ K₂ : Q} (p : 𝟙_ Q ⟶ K₁) (q : 𝟙_ Q ⟶ K₂) :
    d.adjoint (tensorPt p q) = (d.adjoint p ⊗ₘ d.adjoint q) ≫ (λ_ (𝟙_ Q)).hom := by
  rw [tensorPt, d.adjoint_comp, SymPlGH.ComplexDagger.DaggerKaroubi.adjoint_tensor, adjoint_leftUnitor_inv']

/-- A tensor of points followed by the adjoint of another is the tensor of the two pairings,
    between unitors. -/
theorem tensorPt_comp_adjoint {K₁ K₂ : Q} (p p' : 𝟙_ Q ⟶ K₁) (q q' : 𝟙_ Q ⟶ K₂) :
    tensorPt p q ≫ d.adjoint (tensorPt p' q') =
      (λ_ (𝟙_ Q)).inv ≫ ((p ≫ d.adjoint p') ⊗ₘ (q ≫ d.adjoint q')) ≫ (λ_ (𝟙_ Q)).hom := by
  rw [adjoint_tensorPt, tensorPt, Category.assoc, tensorHom_comp_tensorHom_assoc]

/-- The adjoint of a tensor of points followed by another tensor of points is the tensor of the two
    pairings. -/
theorem adjoint_tensorPt_comp {K₁ K₂ : Q} (p p' : 𝟙_ Q ⟶ K₁) (q q' : 𝟙_ Q ⟶ K₂) :
    d.adjoint (tensorPt p q) ≫ tensorPt p' q' = (d.adjoint p ≫ p') ⊗ₘ (d.adjoint q ≫ q') := by
  rw [adjoint_tensorPt, tensorPt, Category.assoc, Iso.hom_inv_id_assoc, tensorHom_comp_tensorHom]

/-- A tensor of points followed by a tensor of maps is the tensor of the composite points. -/
@[reassoc]
theorem tensorPt_tensorHom {K₁ K₂ K₁' K₂' : Q} (p : 𝟙_ Q ⟶ K₁) (q : 𝟙_ Q ⟶ K₂) (f : K₁ ⟶ K₁') (g : K₂ ⟶ K₂') :
    tensorPt p q ≫ (f ⊗ₘ g) = tensorPt (p ≫ f) (q ≫ g) := by
  rw [tensorPt, tensorPt, Category.assoc, tensorHom_comp_tensorHom]

/-- A tensor of points followed by `f ▷ K₂` is the tensor of `p ≫ f` and `q`. -/
@[reassoc]
theorem tensorPt_whiskerRight {K₁ K₂ K₁' : Q} (p : 𝟙_ Q ⟶ K₁) (q : 𝟙_ Q ⟶ K₂) (f : K₁ ⟶ K₁') :
    tensorPt p q ≫ (f ▷ K₂) = tensorPt (p ≫ f) q := by
  rw [← tensorHom_id, tensorPt_tensorHom, Category.comp_id]

/-- A tensor of points followed by `K₁ ◁ g` is the tensor of `p` and `q ≫ g`. -/
@[reassoc]
theorem tensorPt_whiskerLeft {K₁ K₂ K₂' : Q} (p : 𝟙_ Q ⟶ K₁) (q : 𝟙_ Q ⟶ K₂) (g : K₂ ⟶ K₂') :
    tensorPt p q ≫ (K₁ ◁ g) = tensorPt p (q ≫ g) := by
  rw [← id_tensorHom, tensorPt_tensorHom, Category.comp_id]

/-- The associator regroups a tensor of three points. -/
@[reassoc]
theorem tensorPt_assoc {K₁ K₂ K₃ : Q} (a : 𝟙_ Q ⟶ K₁) (b : 𝟙_ Q ⟶ K₂) (c : 𝟙_ Q ⟶ K₃) :
    tensorPt (tensorPt a b) c ≫ (α_ K₁ K₂ K₃).hom = tensorPt a (tensorPt b c) := by
  unfold tensorPt
  monoidal

/-- The tensor `a ⊗ (b ⊗ c)` of points, followed by the inverse associator, is the tensor `(a ⊗ b)
    ⊗ c`. -/
@[reassoc]
theorem tensorPt_assoc_inv {K₁ K₂ K₃ : Q} (a : 𝟙_ Q ⟶ K₁) (b : 𝟙_ Q ⟶ K₂) (c : 𝟙_ Q ⟶ K₃) :
    tensorPt a (tensorPt b c) ≫ (α_ K₁ K₂ K₃).inv = tensorPt (tensorPt a b) c := by
  rw [← tensorPt_assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The left unitor deletes a unit factor. -/
theorem tensorPt_leftUnitor {K : Q} (q : 𝟙_ Q ⟶ K) : tensorPt (𝟙 (𝟙_ Q)) q ≫ (λ_ K).hom = q := by
  rw [tensorPt, id_tensorHom, Category.assoc, leftUnitor_naturality, Iso.inv_hom_id_assoc]

/-- The tensor of points is homogeneous in its left factor. -/
theorem tensorPt_smul_left {K₁ K₂ : Q} (c : ℂ) (p : 𝟙_ Q ⟶ K₁) (q : 𝟙_ Q ⟶ K₂) :
    tensorPt (c • p) q = c • tensorPt p q := by
  rw [tensorPt, tensorPt, MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def,
    MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul]

/-- The tensor of points is homogeneous in its right factor. -/
theorem tensorPt_smul_right {K₁ K₂ : Q} (c : ℂ) (p : 𝟙_ Q ⟶ K₁) (q : 𝟙_ Q ⟶ K₂) :
    tensorPt p (c • q) = c • tensorPt p q := by
  rw [tensorPt, tensorPt, MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def,
    MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, Linear.comp_smul]

/-- **A map passed literally by a point exchanges the factors of a tensor point with the point first.** -/
@[reassoc]
theorem tensorPt_pass {K Y : Q} (c : K ⊗ Y ⟶ Y ⊗ K) (p : 𝟙_ Q ⟶ K) (q : 𝟙_ Q ⟶ Y)
    (hp : (p ▷ Y) ≫ c = (λ_ Y).hom ≫ (ρ_ Y).inv ≫ (Y ◁ p)) :
    tensorPt p q ≫ c = tensorPt q p := by
  unfold tensorPt
  rw [tensorHom_def', Category.assoc, Category.assoc, hp, leftUnitor_naturality_assoc, Iso.inv_hom_id_assoc,
    rightUnitor_inv_naturality_assoc, ← MonoidalCategory.tensorHom_def, unitors_inv_equal]

/-- **Tensors of two orthonormal families of points are orthonormal**, numbered by `finProdFinEquiv`. -/
theorem tensorPt_family_orth {K₁ K₂ : Q} {D₁ D₂ : ℕ} (p : Fin D₁ → (𝟙_ Q ⟶ K₁)) (q : Fin D₂ → (𝟙_ Q ⟶ K₂))
    (hp : ∀ i j, p j ≫ d.adjoint (p i) = if i = j then 𝟙 _ else 0)
    (hq : ∀ i j, q j ≫ d.adjoint (q i) = if i = j then 𝟙 _ else 0) (i j : Fin (D₁ * D₂)) :
    tensorPt (p (finProdFinEquiv.symm j).1) (q (finProdFinEquiv.symm j).2) ≫
        d.adjoint (tensorPt (p (finProdFinEquiv.symm i).1) (q (finProdFinEquiv.symm i).2)) =
      if i = j then 𝟙 _ else 0 := by
  have key : ∀ (a b : Prop) [Decidable a] [Decidable b],
      ((if a then 𝟙 (𝟙_ Q) else 0) ⊗ₘ (if b then 𝟙 (𝟙_ Q) else 0)) = if a ∧ b then 𝟙 _ else 0 := by
    intro a b _ _
    by_cases ha : a <;> by_cases hb : b <;> simp [ha, hb]
  have hij : ((finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm j).1 ∧
      (finProdFinEquiv.symm i).2 = (finProdFinEquiv.symm j).2) ↔ i = j := by
    rw [← Prod.ext_iff, finProdFinEquiv.symm.injective.eq_iff]
  rw [tensorPt_comp_adjoint, hp, hq, key]
  by_cases h : i = j
  · rw [ite_eq_left (hij.2 h), ite_eq_left h, Category.id_comp, Iso.inv_hom_id]
  · rw [ite_eq_right (fun h' => h (hij.1 h')), ite_eq_right h, Limits.zero_comp, Limits.comp_zero]

/-- **The sum of the projections onto tensor points is the tensor of the two sums.** -/
theorem tensorPt_family_sum {K₁ K₂ : Q} {D₁ D₂ : ℕ} (p : Fin D₁ → (𝟙_ Q ⟶ K₁)) (q : Fin D₂ → (𝟙_ Q ⟶ K₂)) :
    ∑ i : Fin (D₁ * D₂), d.adjoint (tensorPt (p (finProdFinEquiv.symm i).1) (q (finProdFinEquiv.symm i).2)) ≫
        tensorPt (p (finProdFinEquiv.symm i).1) (q (finProdFinEquiv.symm i).2) =
      (∑ i, d.adjoint (p i) ≫ p i) ⊗ₘ (∑ j, d.adjoint (q j) ≫ q j) := by
  simp only [adjoint_tensorPt_comp]
  rw [Equiv.sum_comp finProdFinEquiv.symm (fun x => (d.adjoint (p x.1) ≫ p x.1) ⊗ₘ
    (d.adjoint (q x.2) ≫ q x.2)), Fintype.sum_prod_type]
  simp only [← tensor_sum, ← sum_tensor]

variable [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)]

/-- **The tensor of complete orthonormal opened points**: the tensors of the points, numbered by
`finProdFinEquiv`, are complete and orthonormal. -/
def tensor {K₁ K₂ : Q} {D₁ D₂ : ℕ} (O₁ : OpenedPoints d K₁ D₁) (O₂ : OpenedPoints d K₂ D₂) :
    OpenedPoints d (K₁ ⊗ K₂) (D₁ * D₂) where
  pt i := tensorPt (O₁.pt (finProdFinEquiv.symm i).1) (O₂.pt (finProdFinEquiv.symm i).2)
  orth := tensorPt_family_orth O₁.pt O₂.pt O₁.orth O₂.orth
  complete := by
    rw [tensorPt_family_sum, O₁.complete, O₂.complete, id_tensorHom_id]

end OpenedPoints

/-! ## The cabled passage -/

/-- **The cabled passage of a tensor past an object**, the second factor first. -/
def cabledPassage {K₁ K₂ Y : Q} (c₁ : K₁ ⊗ Y ⟶ Y ⊗ K₁) (c₂ : K₂ ⊗ Y ⟶ Y ⊗ K₂) : (K₁ ⊗ K₂) ⊗ Y ⟶ Y ⊗ (K₁ ⊗ K₂) :=
  (α_ K₁ K₂ Y).hom ≫ (K₁ ◁ c₂) ≫ (α_ K₁ Y K₂).inv ≫ (c₁ ▷ K₂) ≫ (α_ Y K₁ K₂).hom

/-- **A tensor of points passes the cabled passage literally** when each factor passes its own passage literally. -/
theorem tensorPt_cabled {K₁ K₂ Y : Q} (c₁ : K₁ ⊗ Y ⟶ Y ⊗ K₁) (c₂ : K₂ ⊗ Y ⟶ Y ⊗ K₂) (p : 𝟙_ Q ⟶ K₁)
    (q : 𝟙_ Q ⟶ K₂) (hp : (p ▷ Y) ≫ c₁ = (λ_ Y).hom ≫ (ρ_ Y).inv ≫ (Y ◁ p))
    (hq : (q ▷ Y) ≫ c₂ = (λ_ Y).hom ≫ (ρ_ Y).inv ≫ (Y ◁ q)) :
    (OpenedPoints.tensorPt p q ▷ Y) ≫ cabledPassage c₁ c₂ =
      (λ_ Y).hom ≫ (ρ_ Y).inv ≫ (Y ◁ OpenedPoints.tensorPt p q) := by
  have hq' : (𝟙_ Q ◁ q) ▷ Y ≫ (α_ (𝟙_ Q) K₂ Y).hom ≫ 𝟙_ Q ◁ c₂ =
      (α_ (𝟙_ Q) (𝟙_ Q) Y).hom ≫ 𝟙_ Q ◁ (λ_ Y).hom ≫ 𝟙_ Q ◁ (ρ_ Y).inv ≫ 𝟙_ Q ◁ (Y ◁ q) := by
    rw [associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp, hq]
    simp only [MonoidalCategory.whiskerLeft_comp]
  have hp' : (p ▷ Y) ▷ 𝟙_ Q ≫ c₁ ▷ 𝟙_ Q = (λ_ Y).hom ▷ 𝟙_ Q ≫ (ρ_ Y).inv ▷ 𝟙_ Q ≫ (Y ◁ p) ▷ 𝟙_ Q := by
    rw [← comp_whiskerRight, hp]
    simp only [comp_whiskerRight]
  unfold cabledPassage OpenedPoints.tensorPt
  conv_lhs => rw [tensorHom_def', comp_whiskerRight, comp_whiskerRight]
  conv_rhs => rw [tensorHom_def, MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp]
  simp only [Category.assoc]
  rw [reassoc_of% (associator_naturality_left p K₂ Y), ← whisker_exchange_assoc p c₂, reassoc_of% hq',
    whisker_exchange_assoc p (Y ◁ q), associator_inv_naturality_right_assoc K₁ Y q,
    whisker_exchange_assoc c₁ q, associator_naturality_right Y K₁ q,
    associator_inv_naturality_left_assoc p Y (𝟙_ Q), reassoc_of% hp',
    associator_naturality_middle_assoc Y p (𝟙_ Q)]
  monoidal

/-- **The cabled passage of an object past a tensor**, the first factor first. -/
def cabledPassage₂ {K Y₁ Y₂ : Q} (c₁ : K ⊗ Y₁ ⟶ Y₁ ⊗ K) (c₂ : K ⊗ Y₂ ⟶ Y₂ ⊗ K) :
    K ⊗ (Y₁ ⊗ Y₂) ⟶ (Y₁ ⊗ Y₂) ⊗ K :=
  (α_ K Y₁ Y₂).inv ≫ (c₁ ▷ Y₂) ≫ (α_ Y₁ K Y₂).hom ≫ (Y₁ ◁ c₂) ≫ (α_ Y₁ Y₂ K).inv

/-- **A point passes the cabled passage past a tensor literally** when it passes each factor literally. -/
theorem point_cabled₂ {K Y₁ Y₂ : Q} (c₁ : K ⊗ Y₁ ⟶ Y₁ ⊗ K) (c₂ : K ⊗ Y₂ ⟶ Y₂ ⊗ K) (p : 𝟙_ Q ⟶ K)
    (h₁ : (p ▷ Y₁) ≫ c₁ = (λ_ Y₁).hom ≫ (ρ_ Y₁).inv ≫ (Y₁ ◁ p))
    (h₂ : (p ▷ Y₂) ≫ c₂ = (λ_ Y₂).hom ≫ (ρ_ Y₂).inv ≫ (Y₂ ◁ p)) :
    (p ▷ (Y₁ ⊗ Y₂)) ≫ cabledPassage₂ c₁ c₂ = (λ_ (Y₁ ⊗ Y₂)).hom ≫ (ρ_ (Y₁ ⊗ Y₂)).inv ≫ ((Y₁ ⊗ Y₂) ◁ p) := by
  have h₁' : ((p ▷ Y₁) ▷ Y₂) ≫ (c₁ ▷ Y₂) = ((λ_ Y₁).hom ▷ Y₂) ≫ ((ρ_ Y₁).inv ▷ Y₂) ≫ ((Y₁ ◁ p) ▷ Y₂) := by
    rw [← comp_whiskerRight, h₁]
    simp only [comp_whiskerRight]
  have h₂' : (Y₁ ◁ (p ▷ Y₂)) ≫ (Y₁ ◁ c₂) =
      (Y₁ ◁ (λ_ Y₂).hom) ≫ (Y₁ ◁ (ρ_ Y₂).inv) ≫ (Y₁ ◁ (Y₂ ◁ p)) := by
    rw [← MonoidalCategory.whiskerLeft_comp, h₂]
    simp only [MonoidalCategory.whiskerLeft_comp]
  unfold cabledPassage₂
  rw [associator_inv_naturality_left_assoc, reassoc_of% h₁', associator_naturality_middle_assoc, reassoc_of% h₂',
    associator_inv_naturality_right]
  monoidal

end SymPlGH.Evaluation.Symmetric
