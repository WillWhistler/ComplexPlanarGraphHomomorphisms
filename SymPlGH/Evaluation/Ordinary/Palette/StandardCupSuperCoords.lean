module

public import SymPlGH.Evaluation.Ordinary.Palette.StandardCupTransfer
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutGradeLaws

/-!
# The coefficients of a standard graded cup on even and odd points

Lemma 17.19 (the counit is a trace by the unitarity of the coordinates of the cup and the standardness of the
cup at the cut), Lemma 17.16.

Let `q a : g → W` be orthonormal points of the object `W` of a word on an object `g` with a unitary square
`σ : g ⊗ g ≅ 1`, and let unitaries `t : m ≅ g ⊗ l`, `t' : l ≅ g ⊗ m` at two labels satisfy
`t' (1_g ⊗ t) = (σ⁻¹ ⊗ 1_l) α` up to the unitor. The arrows `t (q a ⊗ 1_l)` of the points from `m` to `W ⊗ l` and
`t' (q a ⊗ 1_m)` from `l` to `W ⊗ m` are orthonormal (`isoArrow_orthonormal`), and bending the first by the read cup
and capping by the second gives the coefficient `C a b` of the read cup on `σ⁻¹ (q a ⊗ q b)`
(`bendHom₂_isoArrow_comp_adjoint`). When `W` carries a projection `Π` resolved by these points and by orthonormal
points `r : g' → W` of a second object whose arrows between the two labels vanish, and the read cup is graded by `Π`,
the bent arrows expand along the second family (`bendHom₂_isoArrow_mem`). When the cup is standard, bending is
antiunitary (`bendAnti₂_inner`), so `C` is unitary (`coord_unitary_of_superGraded`). The even points of
a super coordinate algebra are the case `g = 1`, `σ = λ`, `l = m`; the odd points the case `g = f`, `σ = ε` with the
moves of the labels by the fermion from the left.

The underlying statement on inner product spaces: the coefficients of an antiunitary map between orthonormal families,
the image of the first lying in the span of the second, form a unitary matrix (`antiunitary_coeff_unitary`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory Matrix
open SymPlGH.Decision.Spaces SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Ordinary
open scoped Matrix BigOperators InnerProductSpace

/-! ## Antiunitary maps between orthonormal families -/

section Antiunitary

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup F]
  [InnerProductSpace ℂ F] {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- **An antilinear map with a unitary matrix in orthonormal bases of its source and target is antiunitary.** -/
theorem inner_map_map_of_antiMatrix₂ (BF : OrthonormalBasis ι ℂ F) (β : E →ₗ⋆[ℂ] F) (BE : OrthonormalBasis κ ℂ E)
    (h : (antiMatrix₂ BF β BE)ᴴ * antiMatrix₂ BF β BE = 1) (x y : E) : ⟪β x, β y⟫_ℂ = ⟪y, x⟫_ℂ := by
  have hb : ∀ j j', ⟪β (BE j), β (BE j')⟫_ℂ = if j = j' then 1 else 0 := by
    intro j j'
    rw [← BF.sum_inner_mul_inner, ← Matrix.one_apply, ← h, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.conjTranspose_apply, antiMatrix₂_apply, antiMatrix₂_apply, Complex.star_def, inner_conj_symm]
  have ex : ∀ z : E, β z = ∑ j, (starRingEnd ℂ) ⟪BE j, z⟫_ℂ • β (BE j) := by
    intro z
    conv_lhs => rw [← BE.sum_repr' z]
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => map_smulₛₗ β _ _
  rw [ex x, ex y, sum_inner, ← BE.sum_inner_mul_inner y x]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum, Finset.sum_eq_single i]
  · rw [inner_smul_left, inner_smul_right, hb, ite_eq_left rfl, mul_one, starRingEnd_self_apply, inner_conj_symm,
      mul_comm]
  · intro j _ hj
    rw [inner_smul_left, inner_smul_right, hb, ite_eq_right (Ne.symm hj), mul_zero, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- The coordinate at a vector of an orthonormal family of a combination of the family. -/
theorem inner_orthonormal_sum {y : ι → F} (hy : Orthonormal ℂ y) (c : ι → ℂ) (a : ι) :
    ⟪y a, ∑ a', c a' • y a'⟫_ℂ = c a := by
  rw [inner_sum]
  simp only [inner_smul_right, orthonormal_iff_ite.mp hy, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

/-- **The coefficients of an antiunitary map between orthonormal families are unitary**: if `β` is antiunitary,
`x` and `y` are orthonormal and every `β (x b)` lies in the span of `y`, then `C a b = ⟪y a, β (x b)⟫` satisfies
`C^* C = 1`. -/
theorem antiunitary_coeff_unitary (β : E →ₗ⋆[ℂ] F) (hβ : ∀ x y, ⟪β x, β y⟫_ℂ = ⟪y, x⟫_ℂ) {x : ι → E}
    {y : ι → F} (hx : Orthonormal ℂ x) (hy : Orthonormal ℂ y) (hspan : ∀ b, ∃ c : ι → ℂ, β (x b) = ∑ a, c a • y a)
    (C : Matrix ι ι ℂ) (hC : ∀ a b, ⟪y a, β (x b)⟫_ℂ = C a b) : Cᴴ * C = 1 := by
  have hc : ∀ b (c : ι → ℂ), β (x b) = ∑ a, c a • y a → ∀ a, C a b = c a := fun b c h a => by
    rw [← hC, h, inner_orthonormal_sum hy]
  ext b b'
  rw [Matrix.mul_apply, Matrix.one_apply]
  obtain ⟨c, hcb⟩ := hspan b
  obtain ⟨c', hcb'⟩ := hspan b'
  have h1 : ⟪β (x b), β (x b')⟫_ℂ = ∑ a, star (C a b) * C a b' := by
    rw [hcb', inner_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [inner_smul_right, ← inner_conj_symm, hC a b, ← hc b' c' hcb' a, mul_comm]
    rfl
  simp only [conjTranspose_apply]
  rw [← h1, hβ, orthonormal_iff_ite.mp hx]
  exact if_congr eq_comm rfl rfl

end Antiunitary

/-! ## Arrows of points through unitaries at two labels -/

section Arrows

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)]
  {d : MonoidalDagger Q} {Lab : Type} [Fintype Lab] [DecidableEq Lab] (P : PointedLabels d Lab)

/-- The adjoint of a tensor of arrows is the tensor of the adjoints. -/
alias adjoint_tensorHom_pt := SymPlGH.Evaluation.Ordinary.Palette.adjoint_tensorHom_cut

/-- **The arrow of a point of `X` on an object `g` between two labels**, through a unitary `t : m ≅ g ⊗ l`. -/
def isoArrow {g X : Q} {l m : Lab} (t : P.obj m ≅ g ⊗ P.obj l) (q : g ⟶ X) : P.obj m ⟶ X ⊗ P.obj l :=
  t.hom ≫ (q ▷ P.obj l)

/-- The adjoint of the arrow built from `t` and `q` is the adjoint of `q` beside the label,
    followed by `t.inv`. -/
theorem adjoint_isoArrow {g X : Q} {l m : Lab} (t : P.obj m ≅ g ⊗ P.obj l) (ht : d.adjoint t.hom = t.inv)
    (q : g ⟶ X) : d.adjoint (isoArrow P t q) = (d.adjoint q ▷ P.obj l) ≫ t.inv := by
  rw [isoArrow, d.adjoint_comp, d.adjoint_whiskerRight, ht]

/-- The iso arrow of `q` followed by the adjoint of the iso arrow of `p` is the pairing of `q` with
    `p`, conjugated by `t`. -/
theorem isoArrow_comp_adjoint {g X : Q} {l m : Lab} (t : P.obj m ≅ g ⊗ P.obj l) (ht : d.adjoint t.hom = t.inv)
    (p q : g ⟶ X) : isoArrow P t q ≫ d.adjoint (isoArrow P t p) = t.hom ≫ ((q ≫ d.adjoint p) ▷ P.obj l) ≫ t.inv := by
  rw [adjoint_isoArrow P t ht, isoArrow, Category.assoc, ← comp_whiskerRight_assoc]

/-- **The arrows of orthonormal points through a unitary are orthonormal.** -/
theorem isoArrow_orthonormal {g X : Q} {l m : Lab} (t : P.obj m ≅ g ⊗ P.obj l) (ht : d.adjoint t.hom = t.inv)
    {k : Type} [DecidableEq k] (q : k → (g ⟶ X))
    (horth : ∀ i i', q i' ≫ d.adjoint (q i) = (if i = i' then (1 : ℂ) else 0) • 𝟙 _) :
    Orthonormal ℂ fun a => (P.rowState m).vector _ (isoArrow P t (q a)) := by
  rw [orthonormal_iff_ite]
  intro a b
  rw [P.inner_eq_coeff, isoArrow_comp_adjoint P t ht, horth, MonoidalLinear.smul_whiskerRight, id_whiskerRight,
    Linear.smul_comp, Linear.comp_smul, Category.id_comp, Iso.hom_inv_id]
  exact P.coeff_eq m rfl

/-- **The coefficient of a cup `η μ^*` on an arrow** whose product is a combination of orthonormal points, the unit
being a combination of the same points: `(η μ^*) x^* = Σ e_i c̄_i` when `x μ = Σ c_i u_i` and `η = Σ e_i u_i`. -/
theorem unit_adjoint_coeff {W : Q} {k : Type} [Fintype k] [DecidableEq k] (u : k → (𝟙_ Q ⟶ W))
    (horth : ∀ i i', u i' ≫ d.adjoint (u i) = (if i = i' then (1 : ℂ) else 0) • 𝟙 _) (e : k → ℂ)
    (η : 𝟙_ Q ⟶ W) (hη : η = ∑ i, e i • u i) (μ : W ⊗ W ⟶ W) (x : 𝟙_ Q ⟶ W ⊗ W) (c : k → ℂ)
    (hx : x ≫ μ = ∑ i, c i • u i) : (η ≫ d.adjoint μ) ≫ d.adjoint x = (∑ i, e i * star (c i)) • 𝟙 _ := by
  have hu : ∀ i, η ≫ d.adjoint (u i) = e i • 𝟙 _ := fun i => by
    rw [hη, Preadditive.sum_comp]
    simp only [Linear.smul_comp, horth, smul_smul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [Ne.symm hj]) (fun h => absurd (Finset.mem_univ i) h)]
    simp
  rw [Category.assoc, ← d.adjoint_comp, hx, map_sum, Preadditive.comp_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smulₛₗ, Linear.comp_smul, hu, smul_smul, mul_comm]
  rfl

/-- An arrow from a label into an object isomorphic to another label vanishes. -/
theorem eq_zero_of_iso_label {a c : Lab} {Y : Q} (s : Y ≅ P.obj c) (hac : a ≠ c) (h : P.obj a ⟶ Y) : h = 0 := by
  have h0 : h ≫ s.hom = 0 := P.off hac _
  rw [← Category.comp_id h, ← s.hom_inv_id, ← Category.assoc, h0, Limits.zero_comp]

variable {W : Q} {g g' : Q} {k k' : Type} [Fintype k] [DecidableEq k] [Fintype k'] (q : k → (g ⟶ W)) (r : k' → (g' ⟶ W))
  (Pr : W ⟶ W) (htot : Pr = ∑ i, d.adjoint (q i) ≫ q i + ∑ j, d.adjoint (r j) ≫ r j)

include htot in
/-- **An arrow supported by a projection resolved by two families of points expands along them.** -/
theorem eq_sum_of_supp {a c : Lab} (z : P.obj a ⟶ W ⊗ P.obj c) (hz : z ≫ (Pr ▷ P.obj c) = z) :
    z = ∑ i, (z ≫ (d.adjoint (q i) ▷ P.obj c)) ≫ (q i ▷ P.obj c) +
      ∑ j, (z ≫ (d.adjoint (r j) ▷ P.obj c)) ≫ (r j ▷ P.obj c) := by
  conv_lhs => rw [← hz, htot]
  rw [MonoidalPreadditive.add_whiskerRight, sum_whiskerRight, sum_whiskerRight, Preadditive.comp_add,
    Preadditive.comp_sum, Preadditive.comp_sum]
  simp only [comp_whiskerRight, Category.assoc]

include htot in
/-- **The arrow of a point of the first family is supported by the projection** when the arrows from its source label
to `g' ⊗ l` vanish. -/
theorem isoArrow_supp {l m : Lab} (t : P.obj m ≅ g ⊗ P.obj l) (horth : ∀ i i', q i' ≫ d.adjoint (q i) =
      (if i = i' then (1 : ℂ) else 0) • 𝟙 _) (h0 : ∀ h : P.obj m ⟶ g' ⊗ P.obj l, h = 0) (b : k) :
    isoArrow P t (q b) ≫ (Pr ▷ P.obj l) = isoArrow P t (q b) := by
  rw [isoArrow, Category.assoc, ← comp_whiskerRight, htot, Preadditive.comp_add, Preadditive.comp_sum,
    Preadditive.comp_sum, MonoidalPreadditive.add_whiskerRight, sum_whiskerRight, sum_whiskerRight,
    Preadditive.comp_add, Preadditive.comp_sum, Preadditive.comp_sum]
  have hr : ∀ j, t.hom ≫ ((q b ≫ d.adjoint (r j) ≫ r j) ▷ P.obj l) = 0 := fun j => by
    rw [← Category.assoc, comp_whiskerRight, ← Category.assoc, h0 (t.hom ≫ _), Limits.zero_comp]
  simp only [hr, Finset.sum_const_zero, add_zero]
  simp only [← Category.assoc, horth, Linear.smul_comp, Category.id_comp, MonoidalLinear.smul_whiskerRight,
    Linear.comp_smul]
  rw [Finset.sum_eq_single b (fun i _ hi => by simp [hi]) (fun h => absurd (Finset.mem_univ b) h)]
  simp

end Arrows

/-! ## Bending the arrows of points -/

section Bend

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)]
  {d : MonoidalDagger Q} {Lab : Type} [Fintype Lab] [DecidableEq Lab] (P : PointedLabels d Lab)
  {L : Type} {F : Alphabet L} (R : GeneratedReading d F) {A : Word L} (ω : F.homSpan .empty (.tensor A A))

/-- **Bending by a standard cup is antiunitary** between the fibres `Hom(m, A ⊗ l)` and `Hom(l, A ⊗ m)`. -/
theorem bendAnti₂_inner (hstd : CupStandard (R.regularFibre P) ω) (l m : Lab) (x y : P.Vec m (R.w A ⊗ P.obj l)) :
    ⟪bendAnti₂ P R ω l m x, bendAnti₂ P R ω l m y⟫_ℂ = ⟪y, x⟫_ℂ :=
  inner_map_map_of_antiMatrix₂ (R.basis P A l m) (bendAnti₂ P R ω l m) (R.basis P A m l)
    ((cupComp_eq_antiMatrix₂ P R ω l m) ▸ (hstd l m).2) x y

/-- **A bent arrow is supported by a projection grading the read cup** when the arrow is. -/
theorem bendHom₂_supp {l m : Lab} {Pr : R.w A ⟶ R.w A} (hadj : d.adjoint Pr = Pr)
    (hgr : readCup R ω ≫ (Pr ▷ R.w A) = readCup R ω ≫ (R.w A ◁ Pr)) (y : P.obj m ⟶ R.w A ⊗ P.obj l)
    (hy : y ≫ (Pr ▷ P.obj l) = y) : bendHom₂ P R ω y ≫ (Pr ▷ P.obj m) = bendHom₂ P R ω y := by
  have hE : (Pr ▷ P.obj l) ≫ d.adjoint y = d.adjoint y := by
    conv_rhs => rw [← hy]
    rw [d.adjoint_comp, d.adjoint_whiskerRight, hadj]
  have hgr' : readCup₂ R ω ≫ (Pr ▷ R.w A) = readCup₂ R ω ≫ (R.w A ◁ Pr) := hgr
  unfold bendHom₂
  simp only [Category.assoc]
  rw [whisker_exchange, ← associator_naturality_left_assoc, ← comp_whiskerRight_assoc, hgr',
    comp_whiskerRight_assoc, associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp, hE]

/-- **Bending the arrow of a point and capping by the arrow of another** is the coefficient of the read cup on the
tensor of the points, when the unitaries at the two labels are coherent with the square `σ`. -/
theorem bendHom₂_isoArrow_comp_adjoint {g : Q} (σ : g ⊗ g ≅ 𝟙_ Q) (hσ : d.adjoint σ.hom = σ.inv) {l m : Lab}
    (t : P.obj m ≅ g ⊗ P.obj l) (ht : d.adjoint t.hom = t.inv) (t' : P.obj l ≅ g ⊗ P.obj m)
    (ht' : d.adjoint t'.hom = t'.inv)
    (hcoh : t'.hom ≫ (g ◁ t.hom) = (λ_ (P.obj l)).inv ≫ (σ.inv ▷ P.obj l) ≫ (α_ g g (P.obj l)).hom)
    (p q : g ⟶ R.w A) (c : ℂ) (hc : readCup R ω ≫ d.adjoint (σ.inv ≫ (p ⊗ₘ q)) = c • 𝟙 _) :
    bendHom₂ P R ω (isoArrow P t q) ≫ d.adjoint (isoArrow P t' p) = c • 𝟙 _ := by
  have hσ' : d.adjoint σ.inv = σ.hom := by rw [← hσ, d.adjoint_adjoint]
  have hpq : readCup₂ R ω ≫ (d.adjoint p ⊗ₘ d.adjoint q) = c • σ.inv := by
    have h := congrArg (· ≫ σ.inv) hc
    simp only [d.adjoint_comp, hσ', adjoint_tensorHom_pt, Category.assoc, Iso.hom_inv_id, Category.comp_id,
      Linear.smul_comp, Category.id_comp] at h
    exact h
  have hcoh' : (λ_ (P.obj l)).inv ≫ (σ.inv ▷ P.obj l) ≫ (α_ g g (P.obj l)).hom ≫ (g ◁ t.inv) ≫ t'.inv =
      𝟙 _ := by
    have e : (λ_ (P.obj l)).inv ≫ (σ.inv ▷ P.obj l) ≫ (α_ g g (P.obj l)).hom ≫ (g ◁ t.inv) ≫ t'.inv =
        (t'.hom ≫ (g ◁ t.hom)) ≫ (g ◁ t.inv) ≫ t'.inv := by
      rw [hcoh]
      simp only [Category.assoc]
    rw [e]
    simp
  have key : (readCup₂ R ω ▷ P.obj l) ≫ (α_ _ _ _).hom ≫ (R.w A ◁ ((d.adjoint q ▷ P.obj l) ≫ t.inv)) ≫
      (d.adjoint p ▷ P.obj m) = ((readCup₂ R ω ≫ (d.adjoint p ⊗ₘ d.adjoint q)) ▷ P.obj l) ≫
        (α_ g g (P.obj l)).hom ≫ (g ◁ t.inv) := by
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, whisker_exchange, whisker_exchange_assoc,
      ← associator_naturality_left_assoc, ← associator_naturality_middle_assoc]
    simp only [MonoidalCategory.tensorHom_def, comp_whiskerRight, Category.assoc]
  simp only [bendHom₂, adjoint_isoArrow P t ht, adjoint_isoArrow P t' ht', Category.assoc]
  rw [reassoc_of% key, hpq, MonoidalLinear.smul_whiskerRight]
  simp only [Linear.smul_comp, Linear.comp_smul, hcoh']

/-- **The bent arrow of a point of the first family expands along the arrows of the points at the swapped labels**,
when the cup is graded by a projection resolved by the two families and the arrows into `g' ⊗` the labels vanish. -/
theorem bendHom₂_isoArrow_mem {g g' : Q} {k k' : Type} [Fintype k] [DecidableEq k] [Fintype k']
    (q : k → (g ⟶ R.w A)) (r : k' → (g' ⟶ R.w A)) (Pr : R.w A ⟶ R.w A)
    (htot : Pr = ∑ i, d.adjoint (q i) ≫ q i + ∑ j, d.adjoint (r j) ≫ r j)
    (horth : ∀ i i', q i' ≫ d.adjoint (q i) = (if i = i' then (1 : ℂ) else 0) • 𝟙 _)
    (hgr : readCup R ω ≫ (Pr ▷ R.w A) = readCup R ω ≫ (R.w A ◁ Pr)) {l m : Lab}
    (t : P.obj m ≅ g ⊗ P.obj l) (t' : P.obj l ≅ g ⊗ P.obj m)
    (h0m : ∀ h : P.obj m ⟶ g' ⊗ P.obj l, h = 0) (h0l : ∀ h : P.obj l ⟶ g' ⊗ P.obj m, h = 0) (b : k) :
    ∃ c : k → ℂ, bendHom₂ P R ω (isoArrow P t (q b)) = ∑ a, c a • isoArrow P t' (q a) := by
  have hadj : d.adjoint Pr = Pr := by
    rw [htot, map_add, map_sum, map_sum]
    simp only [d.adjoint_comp, d.adjoint_adjoint]
  set z := bendHom₂ P R ω (isoArrow P t (q b))
  have hz : z ≫ (Pr ▷ P.obj m) = z :=
    bendHom₂_supp P R ω hadj hgr _ (isoArrow_supp P q r Pr htot t horth h0m b)
  refine ⟨fun a => P.coeff l (z ≫ (d.adjoint (q a) ▷ P.obj m) ≫ t'.inv), ?_⟩
  conv_lhs => rw [eq_sum_of_supp P q r Pr htot z hz]
  have hr : ∀ j, (z ≫ (d.adjoint (r j) ▷ P.obj m)) ≫ (r j ▷ P.obj m) = 0 := fun j => by
    rw [h0l (z ≫ _), Limits.zero_comp]
  simp only [hr, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hs : z ≫ (d.adjoint (q a) ▷ P.obj m) =
      P.coeff l (z ≫ (d.adjoint (q a) ▷ P.obj m) ≫ t'.inv) • t'.hom := by
    conv_lhs => rw [← Category.comp_id (z ≫ _), ← t'.inv_hom_id, ← Category.assoc, Category.assoc z,
      P.coeff_spec l (z ≫ (d.adjoint (q a) ▷ P.obj m) ≫ t'.inv)]
    rw [Linear.smul_comp, Category.id_comp]
  rw [hs, Linear.smul_comp]
  rfl

/-- **The coefficients of a standard graded cup on orthonormal points through coherent unitaries are unitary**
(Lemmas 17.16 and 17.19): if bending by the cup `ω` from `Hom(m, A ⊗ l)` to
`Hom(l, A ⊗ m)` is antiunitary, as it is for a standard cup (`bendAnti₂_inner`), `q` and `r`
are orthonormal points of the object of `A` on objects `g` and `g'` whose projections sum to a projection `Π` grading
the read cup, `σ : g ⊗ g ≅ 1` is unitary, the unitaries `t : m ≅ g ⊗ l`, `t' : l ≅ g ⊗ m` are coherent with `σ`, the
arrows from the labels `m`, `l` into `g' ⊗ l`, `g' ⊗ m` vanish, and the read cup has the coefficient `C a b` on
`σ⁻¹ (q a ⊗ q b)`, then `C` is unitary. -/
theorem coord_unitary_of_superGraded
    {l m : Lab} (hβ : ∀ x y, ⟪bendAnti₂ P R ω l m x, bendAnti₂ P R ω l m y⟫_ℂ = ⟪y, x⟫_ℂ)
    {g g' : Q} {k k' : Type} [Fintype k] [DecidableEq k] [Fintype k']
    (q : k → (g ⟶ R.w A)) (r : k' → (g' ⟶ R.w A)) (Pr : R.w A ⟶ R.w A)
    (htot : Pr = ∑ i, d.adjoint (q i) ≫ q i + ∑ j, d.adjoint (r j) ≫ r j)
    (horth : ∀ i i', q i' ≫ d.adjoint (q i) = (if i = i' then (1 : ℂ) else 0) • 𝟙 _)
    (hgr : readCup R ω ≫ (Pr ▷ R.w A) = readCup R ω ≫ (R.w A ◁ Pr))
    (σ : g ⊗ g ≅ 𝟙_ Q) (hσ : d.adjoint σ.hom = σ.inv)
    (t : P.obj m ≅ g ⊗ P.obj l) (ht : d.adjoint t.hom = t.inv) (t' : P.obj l ≅ g ⊗ P.obj m)
    (ht' : d.adjoint t'.hom = t'.inv)
    (hcoh : t'.hom ≫ (g ◁ t.hom) = (λ_ (P.obj l)).inv ≫ (σ.inv ▷ P.obj l) ≫ (α_ g g (P.obj l)).hom)
    (h0m : ∀ h : P.obj m ⟶ g' ⊗ P.obj l, h = 0) (h0l : ∀ h : P.obj l ⟶ g' ⊗ P.obj m, h = 0)
    (C : Matrix k k ℂ) (hC : ∀ a b, readCup R ω ≫ d.adjoint (σ.inv ≫ (q a ⊗ₘ q b)) = C a b • 𝟙 _) :
    Cᴴ * C = 1 := by
  refine antiunitary_coeff_unitary (bendAnti₂ P R ω l m) hβ
    (isoArrow_orthonormal P t ht q horth) (isoArrow_orthonormal P t' ht' q horth) (fun b => ?_) C (fun a b => ?_)
  · obtain ⟨c, hc⟩ := bendHom₂_isoArrow_mem P R ω q r Pr htot horth hgr t t' h0m h0l b
    refine ⟨c, ?_⟩
    rw [bendAnti₂_apply, hc, map_sum]
    simp only [map_smul]
  · rw [bendAnti₂_apply, P.inner_eq_coeff,
      bendHom₂_isoArrow_comp_adjoint P R ω σ hσ t ht t' ht' hcoh (q a) (q b) (C a b) (hC a b)]
    exact P.coeff_eq l rfl

end Bend

end SymPlGH.Evaluation.Ordinary.Palette
