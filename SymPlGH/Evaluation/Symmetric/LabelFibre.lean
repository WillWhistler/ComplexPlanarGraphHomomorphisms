module

public import SymPlGH.Evaluation.Symmetric.LabelStates
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

attribute [local simp] Function.swap

/-!
# Reading arrows on the Hom spaces from a label

See Lemma 17.16: `F(X)_(a,b) = Hom(a, X ⊗ b)` and `F(g)` is composition
with `g ⊗ I`. Here the first step: for a label `a` and an object `W`, the Hom space
`Hom(a, W)` with the inner product of `PointedLabels.rowState` has an orthonormal basis
(`onb`), and an arrow `f : W ⟶ W'` is read as the matrix of postcomposition by `f` in these
bases (`readHom`). The reading is functorial, linear and carries the adjoint to the conjugate
transpose.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory
open scoped Matrix

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)]

namespace PointedLabels

variable {d : MonoidalDagger Q} {Lab : Type} (P : PointedLabels d Lab)

/-- The Hom space from a label as an inner product space. -/
abbrev Vec (a : Lab) (W : Q) := (P.rowState a).Vectors W

instance (a : Lab) (W : Q) : FiniteDimensional ℂ (P.Vec a W) :=
  inferInstanceAs (FiniteDimensional ℂ (P.obj a ⟶ W))

/-- Coordinates of `Hom(a, W)`. -/
abbrev Idx (a : Lab) (W : Q) := Fin (Module.finrank ℂ (P.Vec a W))

/-- An orthonormal basis of `Hom(a, W)`. -/
def onb (a : Lab) (W : Q) : OrthonormalBasis (P.Idx a W) ℂ (P.Vec a W) := stdOrthonormalBasis ℂ _

/-- The matrix of postcomposition by `f` on `Hom(a, -)`. -/
def readHom (a : Lab) {W W' : Q} (f : W ⟶ W') : Matrix (P.Idx a W') (P.Idx a W) ℂ :=
  fun i j => inner ℂ (P.onb a W' i) ((P.rowState a).right f (P.onb a W j))

/-- Right action by the identity is the identity. -/
theorem right_id (a : Lab) (W : Q) : (P.rowState a).right (𝟙 W) = LinearMap.id := by
  ext x
  obtain ⟨x', rfl⟩ := ((P.rowState a).vector W).surjective x
  rw [ComplexDagger.RowState.right_vector, Category.comp_id]
  rfl

/-- Right action is functorial. -/
theorem right_comp (a : Lab) {W W' W'' : Q} (f : W ⟶ W') (g : W' ⟶ W'') :
    (P.rowState a).right (f ≫ g) = ((P.rowState a).right g).comp ((P.rowState a).right f) := by
  ext x
  obtain ⟨x', rfl⟩ := ((P.rowState a).vector W).surjective x
  rw [LinearMap.comp_apply, ComplexDagger.RowState.right_vector, ComplexDagger.RowState.right_vector,
    ComplexDagger.RowState.right_vector, Category.assoc]

/-- Right action is additive. -/
theorem right_add (a : Lab) {W W' : Q} (f g : W ⟶ W') :
    (P.rowState a).right (f + g) = (P.rowState a).right f + (P.rowState a).right g := by
  ext x
  obtain ⟨x', rfl⟩ := ((P.rowState a).vector W).surjective x
  rw [LinearMap.add_apply, ComplexDagger.RowState.right_vector, ComplexDagger.RowState.right_vector,
    ComplexDagger.RowState.right_vector, Preadditive.comp_add, map_add]

/-- Right action is homogeneous. -/
theorem right_smul (a : Lab) {W W' : Q} (c : ℂ) (f : W ⟶ W') :
    (P.rowState a).right (c • f) = c • (P.rowState a).right f := by
  ext x
  obtain ⟨x', rfl⟩ := ((P.rowState a).vector W).surjective x
  rw [LinearMap.smul_apply, ComplexDagger.RowState.right_vector, ComplexDagger.RowState.right_vector,
    Linear.comp_smul, map_smul]

/-- The right action of the adjoint is the adjoint of the right action. -/
theorem inner_right_adjoint (a : Lab) {W W' : Q} (f : W ⟶ W') (x : P.Vec a W) (y : P.Vec a W') :
    inner ℂ x ((P.rowState a).right (d.adjoint f) y) = inner ℂ ((P.rowState a).right f x) y := by
  obtain ⟨x', rfl⟩ := ((P.rowState a).vector W).surjective x
  obtain ⟨y', rfl⟩ := ((P.rowState a).vector W').surjective y
  rw [ComplexDagger.RowState.right_vector, ComplexDagger.RowState.right_vector,
    ComplexDagger.RowState.inner_vector, ComplexDagger.RowState.inner_vector, d.adjoint_comp,
    Category.assoc]

/-- The reading is additive. -/
theorem readHom_add (a : Lab) {W W' : Q} (f g : W ⟶ W') :
    P.readHom a (f + g) = P.readHom a f + P.readHom a g := by
  funext i j
  unfold readHom
  rw [P.right_add, LinearMap.add_apply, inner_add_right]
  rfl

/-- The reading is homogeneous. -/
theorem readHom_smul (a : Lab) {W W' : Q} (c : ℂ) (f : W ⟶ W') :
    P.readHom a (c • f) = c • P.readHom a f := by
  funext i j
  unfold readHom
  rw [P.right_smul, LinearMap.smul_apply, inner_smul_right]
  rfl

section Join

open MonoidalCategory

variable [MonoidalPreadditive Q] [MonoidalLinear ℂ Q]

/-- The composition map of the regular fibre (Lemma 17.16): `α ⊗ β ↦ (I_X ⊗ β) α`, reassociated. -/
def joinHom {X Y : Q} {a b c : Lab} (f : P.obj a ⟶ X ⊗ P.obj b) (g : P.obj b ⟶ Y ⊗ P.obj c) :
    P.obj a ⟶ (X ⊗ Y) ⊗ P.obj c :=
  f ≫ (X ◁ g) ≫ (α_ X Y (P.obj c)).inv

/-- The pairing of the joins of `(f', g')` and `(f, g)` is `f'`, then the pairing of `g'` with `g`
    beside `X`, then the adjoint of `f`. -/
theorem join_adjoint_join {X Y : Q} {a b b' c : Lab} (f : P.obj a ⟶ X ⊗ P.obj b)
    (g : P.obj b ⟶ Y ⊗ P.obj c) (f' : P.obj a ⟶ X ⊗ P.obj b') (g' : P.obj b' ⟶ Y ⊗ P.obj c) :
    P.joinHom f' g' ≫ d.adjoint (P.joinHom f g) = f' ≫ (X ◁ (g' ≫ d.adjoint g)) ≫ d.adjoint f := by
  have hα : d.adjoint (α_ X Y (P.obj c)).inv = (α_ X Y (P.obj c)).hom := by
    rw [← d.adjoint_associator, d.adjoint_adjoint]
  simp only [joinHom, d.adjoint_comp, hα, d.adjoint_whiskerLeft, Category.assoc,
    Iso.inv_hom_id_assoc, MonoidalCategory.whiskerLeft_comp_assoc]

/-- Two joins with different middle labels are orthogonal. -/
theorem join_orthogonal {X Y : Q} {a b b' c : Lab} (ne : b' ≠ b) (f : P.obj a ⟶ X ⊗ P.obj b)
    (g : P.obj b ⟶ Y ⊗ P.obj c) (f' : P.obj a ⟶ X ⊗ P.obj b') (g' : P.obj b' ⟶ Y ⊗ P.obj c) :
    P.joinHom f' g' ≫ d.adjoint (P.joinHom f g) = 0 := by
  rw [P.join_adjoint_join, P.off ne (g' ≫ d.adjoint g), MonoidalPreadditive.whiskerLeft_zero,
    Limits.zero_comp, Limits.comp_zero]

/-- Two joins with the same middle label multiply their inner products. -/
theorem join_inner {X Y : Q} {a b c : Lab} (f f' : P.obj a ⟶ X ⊗ P.obj b)
    (g g' : P.obj b ⟶ Y ⊗ P.obj c) :
    P.joinHom f' g' ≫ d.adjoint (P.joinHom f g) =
      (P.coeff b (g' ≫ d.adjoint g) * P.coeff a (f' ≫ d.adjoint f)) • 𝟙 _ := by
  have hg := P.coeff_spec b (g' ≫ d.adjoint g)
  have hf := P.coeff_spec a (f' ≫ d.adjoint f)
  generalize P.coeff b (g' ≫ d.adjoint g) = cg at hg ⊢
  generalize P.coeff a (f' ≫ d.adjoint f) = cf at hf ⊢
  rw [P.join_adjoint_join, hg, MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id,
    Linear.smul_comp, Linear.comp_smul, Category.id_comp, hf, smul_smul]

/-- Every arrow into a tensor word is a sum of joins (Lemma 17.16: semisimplicity and the Yoneda
isomorphism, through a resolution of `Y ⊗ c` by labels). -/
theorem join_span {X Y : Q} {a c : Lab} (h : P.obj a ⟶ (X ⊗ Y) ⊗ P.obj c) :
    ∃ (n : ℕ) (l : Fin n → Lab) (f : ∀ i, P.obj a ⟶ X ⊗ P.obj (l i))
      (g : ∀ i, P.obj (l i) ⟶ Y ⊗ P.obj c), h = ∑ i, P.joinHom (f i) (g i) := by
  obtain ⟨n, l, w, _, total⟩ := P.resolve (Y ⊗ P.obj c)
  refine ⟨n, l, fun i => h ≫ (α_ X Y (P.obj c)).hom ≫ (X ◁ d.adjoint (w i)), w, ?_⟩
  simp only [joinHom, Category.assoc]
  have step : ∀ i, (X ◁ d.adjoint (w i)) ≫ (X ◁ w i) = X ◁ (d.adjoint (w i) ≫ w i) :=
    fun i => (MonoidalCategory.whiskerLeft_comp _ _ _).symm
  simp only [← Category.assoc (X ◁ d.adjoint _), step]
  rw [← Preadditive.comp_sum, ← Preadditive.comp_sum, ← Preadditive.sum_comp,
    ← whiskerLeft_sum, total, MonoidalCategory.whiskerLeft_id, Category.id_comp,
    Iso.hom_inv_id, Category.comp_id]

/-- Joining is additive in the left map. -/
theorem joinHom_add_left {X Y : Q} {a b c : Lab} (f f' : P.obj a ⟶ X ⊗ P.obj b) (g : P.obj b ⟶ Y ⊗ P.obj c) :
    P.joinHom (f + f') g = P.joinHom f g + P.joinHom f' g := by
  simp only [joinHom, Preadditive.add_comp]

/-- Joining is homogeneous in the left map. -/
theorem joinHom_smul_left {X Y : Q} {a b c : Lab} (r : ℂ) (f : P.obj a ⟶ X ⊗ P.obj b) (g : P.obj b ⟶ Y ⊗ P.obj c) :
    P.joinHom (r • f) g = r • P.joinHom f g := by
  simp only [joinHom, Linear.smul_comp]

/-- Joining is additive in the right map. -/
theorem joinHom_add_right {X Y : Q} {a b c : Lab} (f : P.obj a ⟶ X ⊗ P.obj b) (g g' : P.obj b ⟶ Y ⊗ P.obj c) :
    P.joinHom f (g + g') = P.joinHom f g + P.joinHom f g' := by
  simp only [joinHom, MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp, Preadditive.comp_add]

/-- Joining is homogeneous in the right map. -/
theorem joinHom_smul_right {X Y : Q} {a b c : Lab} (r : ℂ) (f : P.obj a ⟶ X ⊗ P.obj b) (g : P.obj b ⟶ Y ⊗ P.obj c) :
    P.joinHom f (r • g) = r • P.joinHom f g := by
  simp only [joinHom, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul]

variable [Fintype Lab] [DecidableEq Lab]

/-- The joins of basis vectors, indexed by the middle label and the two basis indices. -/
def joinVec (X Y : Q) (a c : Lab) (col : Σ b : Lab, P.Idx a (X ⊗ P.obj b) × P.Idx b (Y ⊗ P.obj c)) :
    P.Vec a ((X ⊗ Y) ⊗ P.obj c) :=
  (P.rowState a).vector _ (P.joinHom ((P.rowState a).vector _ |>.symm (P.onb a _ col.2.1))
    ((P.rowState col.1).vector _ |>.symm (P.onb col.1 _ col.2.2)))

/-- The inner product of two row-state vectors is the coefficient of their pairing. -/
theorem inner_eq_coeff (a : Lab) {W : Q} (x y : P.obj a ⟶ W) :
    inner ℂ ((P.rowState a).vector W x) ((P.rowState a).vector W y) = P.coeff a (y ≫ d.adjoint x) :=
  rfl

/-- **The composition map of the regular fibre** (Lemma 17.16) in the orthonormal bases. -/
def joinMat (X Y : Q) (a c : Lab) :
    Matrix (P.Idx a ((X ⊗ Y) ⊗ P.obj c)) (Σ b : Lab, P.Idx a (X ⊗ P.obj b) × P.Idx b (Y ⊗ P.obj c)) ℂ :=
  fun i col => inner ℂ (P.onb a _ i) (P.joinVec X Y a c col)

end Join

end PointedLabels

end SymPlGH.Evaluation.Symmetric
