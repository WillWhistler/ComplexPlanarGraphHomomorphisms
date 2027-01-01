module

public import SymPlGH.Evaluation.Ordinary.Palette.StandardCupFibre
public import SymPlGH.Evaluation.Symmetric.CentralPointsTensor

/-!
# The coefficients of a standard cup on a complete family of points

Lemma 17.16.

The component of a cup `ω` at the outer label `l` and the middle label `l` is the matrix, in the orthonormal basis of
the fibre `Hom(l, A ⊗ l)`, of the bending of fibre vectors by the cup (`cupComp_eq_inner_bend`), an antilinear map
(`bendAnti`). An antilinear map whose matrix in one orthonormal basis has orthonormal columns preserves the inner
product up to conjugation (`inner_map_map_of_antiMatrix`), so its matrix in every orthonormal basis is unitary
(`antiMatrix_unitary`).

Let `u` be orthonormal points of the object of `A` whose projections sum to a projection `E` supporting the fibre at
`l`. Then the arrows `λ⁻¹ ≫ (u a ▷ l)` are an orthonormal basis of the fibre (`pointBasis`), and in this basis the
bending has the coefficients of the read cup on the tensors of the points (`inner_pointBasis_bend`). So when the cup is
standard its matrix of coefficients on the points is unitary (`CupStandard.coord_unitary`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory Matrix
open SymPlGH.Decision.Spaces SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Ordinary
open scoped Matrix BigOperators InnerProductSpace

/-! ## Antilinear maps with unitary matrices -/

section Antiunitary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {ι κ : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]

/-- **The matrix of an antilinear map in an orthonormal basis**: the entry `(i, j)` is the coordinate at `B i` of the
image of `B j`. -/
def antiMatrix (B : OrthonormalBasis ι ℂ E) (β : E →ₗ⋆[ℂ] E) : Matrix ι ι ℂ := fun i j => ⟪B i, β (B j)⟫_ℂ

/-- The entries of the matrix of an antilinear map are the inner products `⟪B i, β (B j)⟫`. -/
theorem antiMatrix_apply (B : OrthonormalBasis ι ℂ E) (β : E →ₗ⋆[ℂ] E) (i j : ι) :
    antiMatrix B β i j = ⟪B i, β (B j)⟫_ℂ := rfl

/-- **An antilinear map with a unitary matrix is antiunitary**: if the matrix of `β` in one orthonormal basis has
orthonormal columns, then `⟪β x, β y⟫ = ⟪y, x⟫` for all vectors. -/
theorem inner_map_map_of_antiMatrix (B : OrthonormalBasis ι ℂ E) (β : E →ₗ⋆[ℂ] E)
    (h : (antiMatrix B β)ᴴ * antiMatrix B β = 1) (x y : E) : ⟪β x, β y⟫_ℂ = ⟪y, x⟫_ℂ := by
  have hb : ∀ j j', ⟪β (B j), β (B j')⟫_ℂ = if j = j' then 1 else 0 := by
    intro j j'
    rw [← B.sum_inner_mul_inner, ← Matrix.one_apply, ← h, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.conjTranspose_apply, antiMatrix_apply, antiMatrix_apply, Complex.star_def, inner_conj_symm]
  have ex : ∀ z : E, β z = ∑ i, (starRingEnd ℂ) ⟪B i, z⟫_ℂ • β (B i) := by
    intro z
    conv_lhs => rw [← B.sum_repr' z]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smulₛₗ β _ _
  rw [ex x, ex y, sum_inner, ← B.sum_inner_mul_inner y x]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum, Finset.sum_eq_single i]
  · rw [inner_smul_left, inner_smul_right, hb, ite_eq_left rfl, mul_one, starRingEnd_self_apply, inner_conj_symm,
      mul_comm]
  · intro j _ hj
    rw [inner_smul_left, inner_smul_right, hb, ite_eq_right (Ne.symm hj), mul_zero, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ i) h

end Antiunitary

/-! ## The bending at a label on a complete family of points -/

section Points

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)]
  {d : MonoidalDagger Q} {Lab : Type} (P : PointedLabels d Lab)

private alias adjoint_leftUnitor_inv_pt := SymPlGH.Evaluation.Symmetric.OpenedPoints.adjoint_leftUnitor_inv

/-- **The arrow of a point at a label**: the point `p` of `X`, whiskered by the label after the left unitor. -/
def pointArrow (l : Lab) {X : Q} (p : 𝟙_ Q ⟶ X) : P.obj l ⟶ X ⊗ P.obj l := (λ_ (P.obj l)).inv ≫ (p ▷ P.obj l)

/-- The adjoint of the point arrow of `p` at label `l` is the adjoint of `p` whiskered and followed
    by the left unitor. -/
theorem adjoint_pointArrow (l : Lab) {X : Q} (p : 𝟙_ Q ⟶ X) :
    d.adjoint (pointArrow P l p) = (d.adjoint p ▷ P.obj l) ≫ (λ_ (P.obj l)).hom := by
  rw [pointArrow, d.adjoint_comp, d.adjoint_whiskerRight, adjoint_leftUnitor_inv_pt]

/-- The arrows of two points at a label meet in the scalar of the points. -/
theorem pointArrow_comp_adjoint (l : Lab) {X : Q} (p q : 𝟙_ Q ⟶ X) :
    pointArrow P l q ≫ d.adjoint (pointArrow P l p) =
      (λ_ (P.obj l)).inv ≫ ((q ≫ d.adjoint p) ▷ P.obj l) ≫ (λ_ (P.obj l)).hom := by
  rw [adjoint_pointArrow, pointArrow, Category.assoc, ← comp_whiskerRight_assoc]

/-- A scalar of the unit whiskered by a label is the scalar. -/
theorem unitScalar_whisker (l : Lab) (c : ℂ) :
    (λ_ (P.obj l)).inv ≫ ((c • 𝟙 (𝟙_ Q)) ▷ P.obj l) ≫ (λ_ (P.obj l)).hom = c • 𝟙 (P.obj l) := by
  rw [MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
    Iso.inv_hom_id]

/-- **Bending the arrow of a point and capping by the arrow of another point** is the cap of the cup by the tensor of
the points: a coherence of the unitors and the associator. -/
theorem bend_point_coherence {W : Q} (X : Q) (c : 𝟙_ Q ⟶ W ⊗ W) (p q : W ⟶ 𝟙_ Q) :
    (c ▷ X) ≫ (α_ W W X).hom ≫ (W ◁ ((q ▷ X) ≫ (λ_ X).hom)) ≫ (p ▷ X) =
      (c ≫ (p ⊗ₘ q) ≫ (λ_ (𝟙_ Q)).hom) ▷ X := by
  simp only [whiskerLeft_comp, Category.assoc]
  rw [← associator_naturality_middle_assoc, triangle_assoc, tensorHom_def', unitors_equal, Category.assoc,
    rightUnitor_naturality]
  simp only [comp_whiskerRight]

variable [Fintype Lab] [DecidableEq Lab] {L : Type} {F : Alphabet L} (R : GeneratedReading d F) {A : Word L}
  (ω : F.homSpan .empty (.tensor A A))

/-- **The bending by the cup at a label as an antilinear map** of the fibre `Hom(l, A ⊗ l)`. -/
def bendAnti (l : Lab) : P.Vec l (R.w A ⊗ P.obj l) →ₗ⋆[ℂ] P.Vec l (R.w A ⊗ P.obj l) where
  toFun x := (P.rowState l).vector _ (bendHom P R ω (((P.rowState l).vector _).symm x))
  map_add' x y := by
    simp only [map_add, bendHom, MonoidalPreadditive.whiskerLeft_add, Preadditive.comp_add]
  map_smul' c x := by
    simp only [map_smulₛₗ, bendHom, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul]
    rfl

/-- The antilinear bending map acts on row-state vectors through `bendHom`. -/
theorem bendAnti_apply (l : Lab) (y : P.obj l ⟶ R.w A ⊗ P.obj l) :
    bendAnti P R ω l ((P.rowState l).vector _ y) = (P.rowState l).vector _ (bendHom P R ω y) := rfl

/-- **The component of a cup at equal labels is the matrix of the bending.** -/
theorem cupComp_eq_antiMatrix (l : Lab) :
    cupComp (R.regularFibre P) ω l l = antiMatrix (R.basis P A l l) (bendAnti P R ω l) := by
  ext i j
  rw [cupComp_eq_inner_bend]
  rfl

variable {k : ℕ} (u : Fin k → (𝟙_ Q ⟶ R.w A))

/-- The arrows of orthonormal points at a label are orthonormal. -/
theorem pointArrow_orthonormal (horth : ∀ i j, u j ≫ d.adjoint (u i) = if i = j then 𝟙 _ else 0) (l : Lab) :
    Orthonormal ℂ fun a => (P.rowState l).vector _ (pointArrow P l (u a)) := by
  rw [orthonormal_iff_ite]
  intro a b
  rw [P.inner_eq_coeff, pointArrow_comp_adjoint, horth]
  by_cases h : a = b
  · rw [ite_eq_left h, ite_eq_left h, ← one_smul ℂ (𝟙 (𝟙_ Q)), unitScalar_whisker]
    exact P.coeff_eq l rfl
  · rw [ite_eq_right h, ite_eq_right h, ← zero_smul ℂ (𝟙 (𝟙_ Q)), unitScalar_whisker]
    exact P.coeff_eq l rfl

/-- **An arrow supported by the projection of the points expands along their arrows.** -/
theorem eq_sum_pointArrow {E : R.w A ⟶ R.w A} (hsum : ∑ a, d.adjoint (u a) ≫ u a = E) (l : Lab)
    (f : P.obj l ⟶ R.w A ⊗ P.obj l) (hf : f ≫ (E ▷ P.obj l) = f) :
    f = ∑ a, P.coeff l (f ≫ d.adjoint (pointArrow P l (u a))) • pointArrow P l (u a) := by
  conv_lhs => rw [← hf, ← hsum]
  rw [sum_whiskerRight, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [comp_whiskerRight, ← Category.assoc, P.unit_fibre_diag (f ≫ (d.adjoint (u a) ▷ P.obj l)), Linear.smul_comp,
    adjoint_pointArrow, ← Category.assoc]
  rfl

/-- **The arrows of orthonormal points whose projections support the fibre** are an orthonormal basis of the fibre
`Hom(l, A ⊗ l)`. -/
def pointBasis (horth : ∀ i j, u j ≫ d.adjoint (u i) = if i = j then 𝟙 _ else 0) {E : R.w A ⟶ R.w A}
    (hsum : ∑ a, d.adjoint (u a) ≫ u a = E) (l : Lab)
    (hsupp : ∀ f : P.obj l ⟶ R.w A ⊗ P.obj l, f ≫ (E ▷ P.obj l) = f) :
    OrthonormalBasis (Fin k) ℂ (P.Vec l (R.w A ⊗ P.obj l)) :=
  OrthonormalBasis.mk (pointArrow_orthonormal P R u horth l) (by
    intro x _
    obtain ⟨f, rfl⟩ := ((P.rowState l).vector _).surjective x
    rw [eq_sum_pointArrow P R u hsum l f (hsupp f), map_sum]
    exact Submodule.sum_mem _ fun a _ => by
      rw [map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩))

/-- **The bending in the basis of the points has the coefficients of the read cup on the tensors of the points.** -/
theorem inner_pointArrow_bend (l : Lab) (a b : Fin k) :
    ⟪(P.rowState l).vector _ (pointArrow P l (u a)),
        bendAnti P R ω l ((P.rowState l).vector _ (pointArrow P l (u b)))⟫_ℂ =
      P.coeff l ((λ_ (P.obj l)).inv ≫
        ((readCup R ω ≫ d.adjoint (OpenedPoints.tensorPt (u a) (u b))) ▷ P.obj l) ≫ (λ_ (P.obj l)).hom) := by
  rw [bendAnti_apply, P.inner_eq_coeff, OpenedPoints.adjoint_tensorPt, ← bend_point_coherence]
  congr 1
  simp only [bendHom, adjoint_pointArrow, Category.assoc]

end Points

end SymPlGH.Evaluation.Ordinary.Palette
