module

public import SymPlGH.Evaluation.Ordinary.Palette.StandardCups
public import SymPlGH.Evaluation.Symmetric.LabelRegularFibre
public import Mathlib.LinearAlgebra.Matrix.Rank
public import SymPlGH.Evaluation.Symmetric.OpenedCodeFibre
public import Mathlib.Algebra.Module.LocalizedModule.Submodule
public import Mathlib.LinearAlgebra.Dimension.Localization
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra

/-!
# A standard cup decomposition gives a standard cup in the regular fibre

See Section 14.

Let a generated reading in a pointed dagger category read a word `A` and a cup `ω : 1 → A ⊗ A`, and suppose the cup
decomposes in the category: the object of `A` is the orthogonal sum of copies `u a i` of objects `X a` indexed by a
group, the read cup is `∑ C_a(i, k) cup_a (u a i ⊗ u a⁻¹ k)` with isometric cups `cup_a : 1 → X a ⊗ X a⁻¹` and
coisometric matrices `C_a` (`C_aᴴ C_a = 1`), and every `X b ⊗ l` is a label `σ b l` up to a unitary. Then the cup is
standard in the regular fibre (`cupStandard_of_decomposition`).

The proof bends a fibre vector `y` at `(m, l)` by the cup to a vector at `(l, m)` (`bendHom`). The components of the
cup are the coordinates of the bent basis vectors (`cupComp_eq_inner_bend`, the case of a cup on two legs
`cupComp_eq_inner_bend₂`), and bending is antiunitary
(`coeff_bend`): its partial closure is the sum, over the copies, of the scalars of the copies of `X a⁻¹ ⊗ l`
(`pclose_eq`), and these are the summands of the inner product at `m` by the cyclicity of scalars between labels
(`coeff_comp_comm`). So the components have orthonormal columns at every pair of labels, hence are square and
unitary.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory Matrix
open SymPlGH.Decision.Spaces SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Ordinary
open scoped Matrix BigOperators InnerProductSpace

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)]
  {d : MonoidalDagger Q} {Lab : Type} (P : PointedLabels d Lab)

/-- **Scalars between labels are cyclic**: for arrows `g : c → c'` and `h : c' → c` between labels, the scalar of
`g ≫ h` at `c` is the scalar of `h ≫ g` at `c'`. -/
theorem coeff_comp_comm {c c' : Lab} (g : P.obj c ⟶ P.obj c') (h : P.obj c' ⟶ P.obj c) :
    P.coeff c (g ≫ h) = P.coeff c' (h ≫ g) := by
  by_cases hc : c = c'
  · subst hc
    obtain ⟨α, rfl⟩ := P.scalar c g
    obtain ⟨β, rfl⟩ := P.scalar c h
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Linear.smul_comp, Linear.comp_smul,
      Category.id_comp, smul_smul, smul_smul, mul_comm]
  · rw [P.off hc g, Limits.zero_comp, Limits.comp_zero, P.coeff_eq c (zero_smul ℂ (𝟙 _)).symm,
      P.coeff_eq c' (zero_smul ℂ (𝟙 _)).symm]

/-- **A sandwich of a cup and a cap around an endomorphism of `Z ⊗ W`**: the maps on the legs of the cup and the cap
meet as the tensor product of the composite on the first legs and the conjugated endomorphism on the second. -/
theorem sandwich_eq {Z W X₁ X₂ Y₁ Y₂ : Q} (x : 𝟙_ Q ⟶ X₁ ⊗ X₂) (y : Y₁ ⊗ Y₂ ⟶ 𝟙_ Q) (f : X₁ ⟶ Z)
    (g : X₂ ⟶ Z) (f' : Z ⟶ Y₁) (g' : Z ⟶ Y₂) (T : Z ⊗ W ⟶ Z ⊗ W) :
    (λ_ W).inv ≫ ((x ≫ (f ⊗ₘ g)) ▷ W) ≫ (α_ Z Z W).hom ≫ (Z ◁ T) ≫ (α_ Z Z W).inv ≫
        (((f' ⊗ₘ g') ≫ y) ▷ W) ≫ (λ_ W).hom =
      (λ_ W).inv ≫ (x ▷ W) ≫ (α_ X₁ X₂ W).hom ≫ ((f ≫ f') ⊗ₘ ((g ▷ W) ≫ T ≫ (g' ▷ W))) ≫
        (α_ Y₁ Y₂ W).inv ≫ (y ▷ W) ≫ (λ_ W).hom := by
  have h1 : ((f ⊗ₘ g) ▷ W) ≫ (α_ Z Z W).hom = (α_ X₁ X₂ W).hom ≫ (f ⊗ₘ (g ▷ W)) := by
    rw [← tensorHom_id, associator_naturality, tensorHom_id]
  have h2 : (f' ⊗ₘ (g' ▷ W)) ≫ (α_ Y₁ Y₂ W).inv = (α_ Z Z W).inv ≫ ((f' ⊗ₘ g') ▷ W) := by
    rw [← tensorHom_id, ← tensorHom_id, associator_inv_naturality]
  have h3 : (f ⊗ₘ (g ▷ W)) ≫ (Z ◁ T) ≫ (f' ⊗ₘ (g' ▷ W)) = (f ≫ f') ⊗ₘ ((g ▷ W) ≫ T ≫ (g' ▷ W)) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom, Category.comp_id,
      Category.assoc]
  simp only [comp_whiskerRight, Category.assoc]
  rw [reassoc_of% h1, ← reassoc_of% h2, ← h3]
  simp only [Category.assoc]

private alias adjoint_leftUnitor_inv_aux := SymPlGH.Evaluation.Symmetric.OpenedPoints.adjoint_leftUnitor_inv

private theorem adjoint_associator_inv_aux (X Y Z : Q) : d.adjoint (α_ X Y Z).inv = (α_ X Y Z).hom := by
  rw [← d.adjoint_associator, d.adjoint_adjoint]

private theorem adjoint_tensorHom_aux {W X Y Z : Q} (f : W ⟶ X) (g : Y ⟶ Z) :
    d.adjoint (f ⊗ₘ g) = d.adjoint f ⊗ₘ d.adjoint g := by
  rw [tensorHom_def, d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight]
  exact (tensorHom_def' (d.adjoint f) (d.adjoint g)).symm

/-! ## Bending by a cup on two legs -/

section Bend

variable [Fintype Lab] [DecidableEq Lab] {L : Type} {F : Alphabet L} (R : GeneratedReading d F)
  {Ab A : Word L} (ω : F.homSpan .empty (.tensor Ab A))

/-- **The read cup on two legs**, through the unit and tensor comparisons. -/
def readCup₂ : 𝟙_ Q ⟶ R.w Ab ⊗ R.w A := R.e₀.inv ≫ R.G ω ≫ (R.e Ab A).hom

/-- **The bending of a fibre vector by a cup on two legs**: an arrow `m → A ⊗ l` gives an arrow `l → Ab ⊗ m`. -/
def bendHom₂ {l m : Lab} (y : P.obj m ⟶ R.w A ⊗ P.obj l) : P.obj l ⟶ R.w Ab ⊗ P.obj m :=
  (λ_ (P.obj l)).inv ≫ (readCup₂ R ω ▷ P.obj l) ≫ (α_ _ _ _).hom ≫ (R.w Ab ◁ d.adjoint y)

/-- **The components of a cup on two legs are the coordinates of the bent basis vectors**: at the outer label `l` and
the middle label `m`, the entry `(i, j)` of the component is the coordinate at the basis vector `i` of the fibre of
`Ab` at `(l, m)` of the bending of the basis vector `j` of the fibre of `A` at `(m, l)`. -/
theorem cupComp_eq_inner_bend₂ (l m : Lab) (i : (R.regularFibre P).Idx Ab l m) (j : (R.regularFibre P).Idx A m l) :
    cupComp (R.regularFibre P) ω l m i j =
      inner ℂ (R.basis P Ab l m i)
        ((P.rowState l).vector _ (bendHom₂ P R ω (((P.rowState m).vector _).symm (R.basis P A m l j)))) := by
  have hv : R.fibreMap P ω l l *ᵥ Pi.single (R.unitPt P l) 1 =
      GeneratedReading.coord (R.basis P (.tensor Ab A) l l)
        ((P.rowState l).vector _ (((λ_ (P.obj l)).inv ≫ (R.e₀.inv ▷ P.obj l)) ≫ (R.G ω ▷ P.obj l))) := by
    rw [R.fibreMap_mulVec, R.decode_unitPt]
    exact congrArg _ (ComplexDagger.RowState.right_vector _ _ _)
  change ((R.fibreJ P Ab A l l)ᴴ *ᵥ (R.fibreMap P ω l l *ᵥ Pi.single (R.unitPt P l) 1)) ⟨m, (i, j)⟩ = _
  rw [hv]
  simp only [Matrix.mulVec, dotProduct, conjTranspose_apply, GeneratedReading.fibreJ, GeneratedReading.coord,
    Complex.star_def, inner_conj_symm]
  rw [(R.basis P (.tensor Ab A) l l).sum_inner_mul_inner]
  set x := ((P.rowState l).vector _).symm (R.basis P Ab l m i) with hx
  set y := ((P.rowState m).vector _).symm (R.basis P A m l j) with hy
  have ex : R.basis P Ab l m i = (P.rowState l).vector _ x := by rw [hx, LinearEquiv.apply_symm_apply]
  have ey : R.basis P A m l j = (P.rowState m).vector _ y := by rw [hy, LinearEquiv.apply_symm_apply]
  rw [ex, ey, R.joinV_apply, P.inner_eq_coeff, P.inner_eq_coeff]
  congr 1
  have he : d.adjoint (R.e Ab A).inv = (R.e Ab A).hom := by rw [← R.e_unitary, d.adjoint_adjoint]
  simp only [bendHom₂, readCup₂, PointedLabels.joinHom, d.adjoint_comp, d.adjoint_whiskerRight, he,
    adjoint_associator_inv_aux, d.adjoint_whiskerLeft, comp_whiskerRight, Category.assoc]

end Bend

section Reading

variable [Fintype Lab] [DecidableEq Lab] {L : Type} {F : Alphabet L} (R : GeneratedReading d F)
  {A : Word L} (ω : F.homSpan .empty (.tensor A A))

/-- **The read cup** on the object of `A`, through the unit and tensor comparisons. -/
def readCup : 𝟙_ Q ⟶ R.w A ⊗ R.w A := R.e₀.inv ≫ R.G ω ≫ (R.e A A).hom

/-- **The partial closure at a label**: an endomorphism `T` of `A ⊗ l` closed on its left factor by the read cup
and its adjoint. -/
def pclose (l : Lab) (T : R.w A ⊗ P.obj l ⟶ R.w A ⊗ P.obj l) : P.obj l ⟶ P.obj l :=
  (λ_ (P.obj l)).inv ≫ (readCup R ω ▷ P.obj l) ≫ (α_ _ _ _).hom ≫ (R.w A ◁ T) ≫ (α_ _ _ _).inv ≫
    (d.adjoint (readCup R ω) ▷ P.obj l) ≫ (λ_ (P.obj l)).hom

/-- **The bending of a fibre vector by the cup**: an arrow `m → A ⊗ l` gives an arrow `l → A ⊗ m`. -/
def bendHom {l m : Lab} (y : P.obj m ⟶ R.w A ⊗ P.obj l) : P.obj l ⟶ R.w A ⊗ P.obj m :=
  (λ_ (P.obj l)).inv ≫ (readCup R ω ▷ P.obj l) ≫ (α_ _ _ _).hom ≫ (R.w A ◁ d.adjoint y)

/-- A bent arrow against the adjoint of a bent arrow is a partial closure. -/
theorem bend_comp_adjoint {l m : Lab} (y y' : P.obj m ⟶ R.w A ⊗ P.obj l) :
    bendHom P R ω y' ≫ d.adjoint (bendHom P R ω y) = pclose P R ω l (d.adjoint y' ≫ y) := by
  simp only [bendHom, pclose, d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_adjoint, d.adjoint_whiskerRight,
    d.adjoint_associator, adjoint_leftUnitor_inv_aux, Category.assoc, whiskerLeft_comp_assoc]

/-! ## The decomposition of the read cup -/

variable {Λ : Type*} [Group Λ] [Fintype Λ] (X : Λ → Q) {n : Λ → ℕ} (u : ∀ a, Fin (n a) → (X a ⟶ R.w A))
  (σ : Λ → Lab → Lab) (vX : ∀ b l, P.obj (σ b l) ⟶ X b ⊗ P.obj l)

/-- **An endomorphism of a copy of `X b ⊗ l` is a scalar**, read at the label `σ b l` through the unitary `vX`. -/
theorem copy_scalar
    (v_coiso : ∀ b l, d.adjoint (vX b l) ≫ vX b l = 𝟙 _) (b : Λ) (l : Lab)
    (M : X b ⊗ P.obj l ⟶ X b ⊗ P.obj l) :
    M = P.coeff (σ b l) (vX b l ≫ M ≫ d.adjoint (vX b l)) • 𝟙 _ := by
  have e : M = d.adjoint (vX b l) ≫ (vX b l ≫ M ≫ d.adjoint (vX b l)) ≫ vX b l := by
    simp only [Category.assoc, v_coiso, Category.comp_id]
    rw [← Category.assoc, v_coiso, Category.id_comp]
  conv_lhs => rw [e, P.coeff_spec (σ b l) (vX b l ≫ M ≫ d.adjoint (vX b l))]
  rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, v_coiso]

variable (cupX : ∀ a, 𝟙_ Q ⟶ X a ⊗ X a⁻¹) (C : ∀ a, Matrix (Fin (n a)) (Fin (n a⁻¹)) ℂ)

/-- The scalar of the copy `k` of `X a⁻¹ ⊗ l` under an endomorphism `T` of `A ⊗ l`. -/
def copyScalar (l : Lab) (T : R.w A ⊗ P.obj l ⟶ R.w A ⊗ P.obj l) (a : Λ) (k p : Fin (n a⁻¹)) : ℂ :=
  P.coeff (σ a⁻¹ l) (vX a⁻¹ l ≫ (u a⁻¹ k ▷ P.obj l) ≫ T ≫ (d.adjoint (u a⁻¹ p) ▷ P.obj l) ≫
    d.adjoint (vX a⁻¹ l))

/-- **The sandwich at a label** of a map `x : 1 → A ⊗ A` and a map `y : A ⊗ A → 1` around an endomorphism `T` of
`A ⊗ l`. -/
def sandwichAt (l : Lab) (T : R.w A ⊗ P.obj l ⟶ R.w A ⊗ P.obj l) (x : 𝟙_ Q ⟶ R.w A ⊗ R.w A)
    (y : R.w A ⊗ R.w A ⟶ 𝟙_ Q) : P.obj l ⟶ P.obj l :=
  (λ_ (P.obj l)).inv ≫ (x ▷ P.obj l) ≫ (α_ _ _ _).hom ≫ (R.w A ◁ T) ≫ (α_ _ _ _).inv ≫ (y ▷ P.obj l) ≫
    (λ_ (P.obj l)).hom

/-- The sandwich at a label is additive in its left argument. -/
theorem sandwichAt_sum_left (l : Lab) (T : R.w A ⊗ P.obj l ⟶ R.w A ⊗ P.obj l) {κ : Type*} (s : Finset κ)
    (x : κ → (𝟙_ Q ⟶ R.w A ⊗ R.w A)) (y : R.w A ⊗ R.w A ⟶ 𝟙_ Q) :
    sandwichAt P R l T (∑ j ∈ s, x j) y = ∑ j ∈ s, sandwichAt P R l T (x j) y := by
  simp only [sandwichAt, sum_whiskerRight, Preadditive.sum_comp, Preadditive.comp_sum]

/-- The sandwich at a label is homogeneous in its left argument. -/
theorem sandwichAt_smul_left (l : Lab) (T : R.w A ⊗ P.obj l ⟶ R.w A ⊗ P.obj l) (c : ℂ)
    (x : 𝟙_ Q ⟶ R.w A ⊗ R.w A) (y : R.w A ⊗ R.w A ⟶ 𝟙_ Q) :
    sandwichAt P R l T (c • x) y = c • sandwichAt P R l T x y := by
  simp only [sandwichAt, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul]

/-- The sandwich at a label is additive in its right argument. -/
theorem sandwichAt_sum_right (l : Lab) (T : R.w A ⊗ P.obj l ⟶ R.w A ⊗ P.obj l) {κ : Type*} (s : Finset κ)
    (x : 𝟙_ Q ⟶ R.w A ⊗ R.w A) (y : κ → (R.w A ⊗ R.w A ⟶ 𝟙_ Q)) :
    sandwichAt P R l T x (∑ j ∈ s, y j) = ∑ j ∈ s, sandwichAt P R l T x (y j) := by
  simp only [sandwichAt, sum_whiskerRight, Preadditive.sum_comp, Preadditive.comp_sum]

/-- The sandwich at a label is homogeneous in its right argument. -/
theorem sandwichAt_smul_right (l : Lab) (T : R.w A ⊗ P.obj l ⟶ R.w A ⊗ P.obj l) (c : ℂ)
    (x : 𝟙_ Q ⟶ R.w A ⊗ R.w A) (y : R.w A ⊗ R.w A ⟶ 𝟙_ Q) :
    sandwichAt P R l T x (c • y) = c • sandwichAt P R l T x y := by
  simp only [sandwichAt, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul]

include P in
/-- **The partial closure of the decomposed cup**: with an orthogonal decomposition of `A`, isometric cups and
coisometric cup matrices, the partial closure of `T` at `l` is the sum over the labels `a` and the copies `k` of
`X a⁻¹` of the scalar of `T` on the copy `k` of `X a⁻¹ ⊗ l`. -/
theorem pclose_eq (iso_same : ∀ a i j, u a i ≫ d.adjoint (u a j) = if i = j then 𝟙 _ else 0)
    (iso_ne : ∀ a b, a ≠ b → ∀ i j, u a i ≫ d.adjoint (u b j) = 0)
    (cup_iso : ∀ a, cupX a ≫ d.adjoint (cupX a) = 𝟙 _) (hC : ∀ a, (C a)ᴴ * C a = 1)
    (expand : readCup R ω = ∑ a, ∑ i, ∑ k, C a i k • (cupX a ≫ (u a i ⊗ₘ u a⁻¹ k)))
    (v_coiso : ∀ b l, d.adjoint (vX b l) ≫ vX b l = 𝟙 _)
    (l : Lab) (T : R.w A ⊗ P.obj l ⟶ R.w A ⊗ P.obj l) :
    pclose P R ω l T = (∑ a, ∑ k, copyScalar P R X u σ vX l T a k k) • 𝟙 _ := by
  have hadj : d.adjoint (readCup R ω) =
      ∑ b, ∑ j, ∑ p, star (C b j p) • ((d.adjoint (u b j) ⊗ₘ d.adjoint (u b⁻¹ p)) ≫ d.adjoint (cupX b)) := by
    rw [expand]
    simp only [map_sum, map_smulₛₗ, d.adjoint_comp, adjoint_tensorHom_aux]
    rfl
  have hp : pclose P R ω l T = sandwichAt P R l T (readCup R ω) (d.adjoint (readCup R ω)) := rfl
  have hzero : ∀ (a : Λ) (i : Fin (n a)) (k : Fin (n a⁻¹)) (b : Λ) (j : Fin (n b)) (p : Fin (n b⁻¹)),
      u a i ≫ d.adjoint (u b j) = 0 →
      sandwichAt P R l T (cupX a ≫ (u a i ⊗ₘ u a⁻¹ k))
        ((d.adjoint (u b j) ⊗ₘ d.adjoint (u b⁻¹ p)) ≫ d.adjoint (cupX b)) = 0 := by
    intro a i k b j p h
    rw [sandwichAt, sandwich_eq, h, tensorHom_def, MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp,
      Limits.zero_comp, Limits.comp_zero, Limits.comp_zero, Limits.comp_zero]
  have hdiag : ∀ (a : Λ) (i : Fin (n a)) (k p : Fin (n a⁻¹)),
      sandwichAt P R l T (cupX a ≫ (u a i ⊗ₘ u a⁻¹ k))
        ((d.adjoint (u a i) ⊗ₘ d.adjoint (u a⁻¹ p)) ≫ d.adjoint (cupX a)) =
        copyScalar P R X u σ vX l T a k p • 𝟙 _ := by
    intro a i k p
    have h1 : u a i ≫ d.adjoint (u a i) = 𝟙 _ := by simp [iso_same]
    rw [sandwichAt, sandwich_eq, h1,
      copy_scalar P X σ vX v_coiso a⁻¹ l ((u a⁻¹ k ▷ P.obj l) ≫ T ≫ (d.adjoint (u a⁻¹ p) ▷ P.obj l)),
      id_tensorHom, MonoidalLinear.whiskerLeft_smul, whiskerLeft_id, Linear.smul_comp, Linear.comp_smul,
      Linear.comp_smul, Linear.comp_smul, Category.id_comp, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc,
      cup_iso, id_whiskerRight, Category.id_comp, Iso.inv_hom_id]
    simp only [copyScalar, Category.assoc]
  rw [hp, hadj]
  conv_lhs => rw [expand]
  simp only [sandwichAt_sum_left, sandwichAt_smul_left]
  simp only [sandwichAt_sum_right, sandwichAt_smul_right,
    Finset.smul_sum, smul_smul]
  have inner : ∀ (a : Λ) (i : Fin (n a)) (k : Fin (n a⁻¹)),
      ∑ b, ∑ j, ∑ p, (C a i k * star (C b j p)) •
          sandwichAt P R l T (cupX a ≫ (u a i ⊗ₘ u a⁻¹ k))
            ((d.adjoint (u b j) ⊗ₘ d.adjoint (u b⁻¹ p)) ≫ d.adjoint (cupX b)) =
        ∑ p, (C a i k * star (C a i p)) • (copyScalar P R X u σ vX l T a k p • 𝟙 _) := by
    intro a i k
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single i]
      · exact Finset.sum_congr rfl fun p _ => by rw [hdiag a i k p]
      · intro j _ hj
        refine Finset.sum_eq_zero fun p _ => ?_
        rw [hzero a i k a j p (by simp [iso_same, Ne.symm hj]), smul_zero]
      · simp
    · intro b _ hb
      refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun p _ => ?_
      rw [hzero a i k b j p (iso_ne a b (Ne.symm hb) i j), smul_zero]
    · simp
  simp only [inner, smul_smul, ← Finset.sum_smul]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  have hcol : ∀ p k : Fin (n a⁻¹), ∑ i, C a i k * star (C a i p) =
      (1 : Matrix (Fin (n a⁻¹)) (Fin (n a⁻¹)) ℂ) p k := by
    intro p k
    rw [← hC a, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [conjTranspose_apply, mul_comm]
  calc ∑ i, ∑ k, ∑ p, C a i k * star (C a i p) * copyScalar P R X u σ vX l T a k p =
      ∑ k, ∑ p, ∑ i, C a i k * star (C a i p) * copyScalar P R X u σ vX l T a k p := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = ∑ k, ∑ p, (1 : Matrix (Fin (n a⁻¹)) (Fin (n a⁻¹)) ℂ) p k * copyScalar P R X u σ vX l T a k p := by
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun p _ => ?_
        rw [← hcol p k, Finset.sum_mul]
    _ = ∑ k, copyScalar P R X u σ vX l T a k k := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_eq_single k]
        · rw [Matrix.one_apply_eq, one_mul]
        · intro p _ hp
          rw [Matrix.one_apply_ne hp, zero_mul]
        · simp

include P in
/-- **Bending by a decomposed cup is antiunitary**: the scalar of a bent arrow against the adjoint of a bent arrow at
`l` is the scalar of the arrows in the reverse order at `m`. -/
theorem coeff_bend (iso_same : ∀ a i j, u a i ≫ d.adjoint (u a j) = if i = j then 𝟙 _ else 0)
    (iso_ne : ∀ a b, a ≠ b → ∀ i j, u a i ≫ d.adjoint (u b j) = 0)
    (total : ∑ a, ∑ i, d.adjoint (u a i) ≫ u a i = 𝟙 (R.w A))
    (cup_iso : ∀ a, cupX a ≫ d.adjoint (cupX a) = 𝟙 _) (hC : ∀ a, (C a)ᴴ * C a = 1)
    (expand : readCup R ω = ∑ a, ∑ i, ∑ k, C a i k • (cupX a ≫ (u a i ⊗ₘ u a⁻¹ k)))
    (v_coiso : ∀ b l, d.adjoint (vX b l) ≫ vX b l = 𝟙 _) {l m : Lab} (y y' : P.obj m ⟶ R.w A ⊗ P.obj l) :
    P.coeff l (bendHom P R ω y' ≫ d.adjoint (bendHom P R ω y)) = P.coeff m (y ≫ d.adjoint y') := by
  rw [bend_comp_adjoint, pclose_eq P R ω X u σ vX cupX C iso_same iso_ne cup_iso hC expand v_coiso,
    P.coeff_eq l rfl]
  have hterm : ∀ (b : Λ) (k : Fin (n b)),
      P.coeff (σ b l) (vX b l ≫ (u b k ▷ P.obj l) ≫ (d.adjoint y' ≫ y) ≫ (d.adjoint (u b k) ▷ P.obj l) ≫
        d.adjoint (vX b l)) = P.coeff m (y ≫ ((d.adjoint (u b k) ≫ u b k) ▷ P.obj l) ≫ d.adjoint y') := by
    intro b k
    have e := coeff_comp_comm P (vX b l ≫ (u b k ▷ P.obj l) ≫ d.adjoint y')
      (y ≫ (d.adjoint (u b k) ▷ P.obj l) ≫ d.adjoint (vX b l))
    simp only [Category.assoc] at e ⊢
    rw [e, ← Category.assoc (d.adjoint (vX b l)), v_coiso, Category.id_comp, ← comp_whiskerRight_assoc]
  have hsum : ∑ a, ∑ k, copyScalar P R X u σ vX l (d.adjoint y' ≫ y) a k k =
      ∑ b, ∑ k, P.coeff m (y ≫ ((d.adjoint (u b k) ≫ u b k) ▷ P.obj l) ≫ d.adjoint y') := by
    have e := Equiv.sum_comp (Equiv.inv Λ)
      (fun b => ∑ k : Fin (n b), P.coeff m (y ≫ ((d.adjoint (u b k) ≫ u b k) ▷ P.obj l) ≫ d.adjoint y'))
    rw [← e]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => ?_
    exact hterm a⁻¹ k
  rw [hsum]
  have hlin : ∀ f : Λ → (P.obj m ⟶ P.obj m), ∑ b, P.coeff m (f b) = P.coeff m (∑ b, f b) := fun f =>
    (map_sum (P.coeffLinear m) f Finset.univ).symm
  have hlin' : ∀ (b : Λ) (f : Fin (n b) → (P.obj m ⟶ P.obj m)), ∑ k, P.coeff m (f k) = P.coeff m (∑ k, f k) :=
    fun b f => (map_sum (P.coeffLinear m) f Finset.univ).symm
  simp only [hlin', hlin]
  congr 1
  simp only [← Preadditive.sum_comp, ← Preadditive.comp_sum, ← sum_whiskerRight, total, id_whiskerRight,
    Category.id_comp]

/-! ## The components of the cup in the regular fibre -/

/-- **The components of the cup are the coordinates of the bent basis vectors**: at the outer label `l` and the
middle label `m`, the entry `(i, j)` of the component is the coordinate at the basis vector `i` of the fibre of `A` at
`(l, m)` of the bending of the basis vector `j` of the fibre of `A` at `(m, l)`. -/
theorem cupComp_eq_inner_bend (l m : Lab) (i : (R.regularFibre P).Idx A l m) (j : (R.regularFibre P).Idx A m l) :
    cupComp (R.regularFibre P) ω l m i j =
      inner ℂ (R.basis P A l m i)
        ((P.rowState l).vector _ (bendHom P R ω (((P.rowState m).vector _).symm (R.basis P A m l j)))) :=
  cupComp_eq_inner_bend₂ P R ω l m i j

include P in
/-- **A standard cup decomposition gives a standard cup in the regular fibre** Lemma 17.16: if the object of
`A` is the orthogonal sum of copies `u a i` of objects `X a` indexed by a group, the read cup is
`∑ C_a(i, k) cup_a (u a i ⊗ u a⁻¹ k)` with isometric `cup_a : 1 → X a ⊗ X a⁻¹` and `C_aᴴ C_a = 1`, and every
`X b ⊗ l` is the label `σ b l` up to a unitary, then the cup of `A` is standard in the regular fibre of the reading:
its components at every pair of labels are unitary. -/
theorem cupStandard_of_decomposition (iso_same : ∀ a i j, u a i ≫ d.adjoint (u a j) = if i = j then 𝟙 _ else 0)
    (iso_ne : ∀ a b, a ≠ b → ∀ i j, u a i ≫ d.adjoint (u b j) = 0)
    (total : ∑ a, ∑ i, d.adjoint (u a i) ≫ u a i = 𝟙 (R.w A))
    (cup_iso : ∀ a, cupX a ≫ d.adjoint (cupX a) = 𝟙 _) (hC : ∀ a, (C a)ᴴ * C a = 1)
    (expand : readCup R ω = ∑ a, ∑ i, ∑ k, C a i k • (cupX a ≫ (u a i ⊗ₘ u a⁻¹ k)))
    (v_coiso : ∀ b l, d.adjoint (vX b l) ≫ vX b l = 𝟙 _) :
    CupStandard (R.regularFibre P) ω := by
  have col : ∀ l m, (cupComp (R.regularFibre P) ω l m)ᴴ * cupComp (R.regularFibre P) ω l m = 1 := by
    intro l m
    ext j j'
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [conjTranspose_apply, cupComp_eq_inner_bend, Complex.star_def, inner_conj_symm]
    have parseval : ∀ x y : P.Vec l (R.w A ⊗ P.obj m), ∑ i : (R.regularFibre P).Idx A l m,
        inner ℂ x (R.basis P A l m i) * inner ℂ (R.basis P A l m i) y = inner ℂ x y :=
      fun x y => (R.basis P A l m).sum_inner_mul_inner x y
    have orth : inner ℂ (R.basis P A m l j') (R.basis P A m l j) = if j' = j then (1 : ℂ) else 0 :=
      orthonormal_iff_ite.mp (R.basis P A m l).orthonormal j' j
    rw [parseval, P.inner_eq_coeff,
      coeff_bend P R ω X u σ vX cupX C iso_same iso_ne total cup_iso hC expand v_coiso, ← P.inner_eq_coeff,
      LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, orth]
    by_cases h : j = j'
    · simp [h]
    · simp [h, Ne.symm h]
  have card : ∀ l m, Fintype.card (P.Idx m (R.w A ⊗ P.obj l)) ≤ Fintype.card (P.Idx l (R.w A ⊗ P.obj m)) := by
    intro l m
    have h := Matrix.rank_mul_le_right (cupComp (R.regularFibre P) ω l m)ᴴ (cupComp (R.regularFibre P) ω l m)
    rw [col l m, Matrix.rank_one] at h
    exact h.trans (Matrix.rank_le_card_height _)
  intro l m
  exact ⟨(Matrix.mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq (le_antisymm (card l m) (card m l)))).mp
    (col l m), col l m⟩

end Reading

end SymPlGH.Evaluation.Ordinary.Palette
