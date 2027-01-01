module

public import SymPlGH.Evaluation.Ordinary.Palette.CutUnitReadings

/-!
# The weights of the inner labels of a cup average over the labels

Lemma 17.19, Lemma 17.15 (the
closure `tr(P̂_a) = d`).

In the regular fibre of a reading, the weight of an inner label `b` of a cup `ω : 1 → Ā ⊗ A` at an outer label `x`
is the squared norm of the component of the cup through `b` (`cupWeight`); it is the squared norm of the block `b` of
the cup state `λ⁻¹ ≫ (ω ▷ x)` in the orthonormal basis of joins (`cupWeight_eq`). Let `Π_g` be orthogonal
projections on `Ā` summing to the identity, each closing the cup to the scalar `d`
(`ω ≫ (Π_g ⊗ 1) ≫ ω* = d`), and each supported at one inner label `σ g` of `x`. The compressions
`V_g = (Π_g ⊗ 1) V` of the cup state are orthogonal with square `d` and lie in the block `σ g`, so the weights
are `d` times the number of `g` with `σ g = b` (`cupWeight_sum_shift`). When `g ↦ y (σ g)` and `y` have fibres of
equal size over the points, the weighted sum of every function of `y` is `|Γ| d` times its average over the labels
(`sum_comp_eq_card_mul_avg`, `cupWeight_average`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces SymPlGH.ComplexDagger SymPlGH.Evaluation.Symmetric
open scoped Matrix InnerProductSpace

universe u v

/-! ## Counting over the fibres of two maps to the same points -/

/-- A sum over a map whose fibres all have `n` elements is `n` times the sum over the target. -/
theorem sum_comp_of_fibres {Z Y : Type*} [Fintype Z] [Fintype Y] [DecidableEq Y] (φ : Z → Y) (n : ℕ)
    (hφ : ∀ p, (Finset.univ.filter fun z => φ z = p).card = n) (f : Y → ℂ) :
    ∑ z, f (φ z) = (n : ℂ) * ∑ p, f p := by
  rw [← Finset.sum_fiberwise Finset.univ φ (fun z => f (φ z)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_congr rfl (fun z hz => by rw [(Finset.mem_filter.mp hz).2]), Finset.sum_const, hφ p,
    nsmul_eq_mul]

/-- A map whose fibres all have `n` elements has a source of `n` times the size of the target. -/
theorem card_of_fibres {Z Y : Type*} [Fintype Z] [Fintype Y] [DecidableEq Y] (φ : Z → Y) (n : ℕ)
    (hφ : ∀ p, (Finset.univ.filter fun z => φ z = p).card = n) : Fintype.card Z = n * Fintype.card Y := by
  have h := Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ) (f := φ)
    (fun z _ => Finset.mem_univ (φ z))
  rw [Finset.card_univ] at h
  rw [h]
  simp only [hφ, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

/-- **Sums over two maps with fibres of constant size**: if every fibre of `τ` has `nΓ` elements and every fibre
of `y` has `nJ > 0` elements, the sum of `f ∘ τ` is the size of the source of `τ` times the average of `f ∘ y`. -/
theorem sum_comp_eq_card_mul_avg {Γ J Y : Type*} [Fintype Γ] [Fintype J] [Fintype Y] [DecidableEq Y] [Nonempty Y]
    (τ : Γ → Y) (y : J → Y) (nΓ nJ : ℕ) (hτ : ∀ p, (Finset.univ.filter fun g => τ g = p).card = nΓ)
    (hy : ∀ p, (Finset.univ.filter fun x => y x = p).card = nJ) (hJ : 0 < nJ) (f : Y → ℂ) :
    ∑ g, f (τ g) = (Fintype.card Γ : ℂ) * ((Fintype.card J : ℂ)⁻¹ * ∑ x, f (y x)) := by
  rw [sum_comp_of_fibres τ nΓ hτ, sum_comp_of_fibres y nJ hy, card_of_fibres τ nΓ hτ, card_of_fibres y nJ hy]
  have hY : (Fintype.card Y : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hn : (nJ : ℂ) ≠ 0 := by exact_mod_cast hJ.ne'
  push_cast
  field_simp

/-! ## The weights in the regular fibre -/

section Generic

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)]
  {d : MonoidalDagger Q} {Lab : Type} [Fintype Lab] [DecidableEq Lab] (P : PointedLabels d Lab)
  {L : Type} {F : Alphabet L} (R : GeneratedReading d F)

/-- **The weight of an inner label of a cup** at an outer label: the squared norm of the component of the cup through
the inner label, in the coordinates of the regular fibre. -/
def cupWeight {Ab A : Word L} (ω : F.homSpan .empty (.tensor Ab A)) (x b : Lab) : ℂ :=
  ∑ p : P.Idx x (R.w Ab ⊗ P.obj b) × P.Idx b (R.w A ⊗ P.obj x),
    star (((R.fibreJ P Ab A x x)ᴴ *ᵥ (R.fibreMap P ω x x *ᵥ Pi.single (R.unitPt P x) 1)) ⟨b, p⟩) *
      ((R.fibreJ P Ab A x x)ᴴ *ᵥ (R.fibreMap P ω x x *ᵥ Pi.single (R.unitPt P x) 1)) ⟨b, p⟩

/-- **The cup state** at a label: `λ⁻¹ ≫ (ω ▷ x)`. -/
def cupState {Ab A : Word L} (ω : F.homSpan .empty (.tensor Ab A)) (x : Lab) :
    P.Vec x (R.w (.tensor Ab A) ⊗ P.obj x) :=
  (P.rowState x).vector _ ((λ_ (P.obj x)).inv ≫ ((R.e₀.inv ≫ R.G ω) ▷ P.obj x))

/-- The fibre of a cup at the unit point is the coordinate vector of the cup state. -/
theorem fibreMap_unitPt {Ab A : Word L} (ω : F.homSpan .empty (.tensor Ab A)) (x : Lab) :
    R.fibreMap P ω x x *ᵥ Pi.single (R.unitPt P x) 1 =
      GeneratedReading.coord (R.basis P (.tensor Ab A) x x) (cupState P R ω x) := by
  rw [R.fibreMap_mulVec, R.decode_unitPt, GeneratedReading.unitVecW, ComplexDagger.RowState.right_vector,
    Category.assoc, ← comp_whiskerRight]
  rfl

/-- **The adjoint of the tensor structure reads the coordinates in the basis of joins.** -/
theorem fibreJ_conj_coord (X Y : Word L) (a c : Lab) (V : P.Vec a (R.w (.tensor X Y) ⊗ P.obj c)) :
    (R.fibreJ P X Y a c)ᴴ *ᵥ GeneratedReading.coord (R.basis P (.tensor X Y) a c) V =
      fun α => inner ℂ (R.joinONB P X Y a c α) V := by
  funext α
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, GeneratedReading.fibreJ,
    GeneratedReading.coord, GeneratedReading.joinONB, OrthonormalBasis.coe_mk]
  rw [← (R.basis P (.tensor X Y) a c).sum_inner_mul_inner (R.joinFamily P X Y a c α) V]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, inner_conj_symm]
  rfl

/-- **The weight of an inner label is the squared norm of the block of the cup state** in the basis of joins. -/
theorem cupWeight_eq {Ab A : Word L} (ω : F.homSpan .empty (.tensor Ab A)) (x b : Lab) :
    cupWeight P R ω x b = ∑ p : P.Idx x (R.w Ab ⊗ P.obj b) × P.Idx b (R.w A ⊗ P.obj x),
      star (inner ℂ (R.joinONB P Ab A x x ⟨b, p⟩) (cupState P R ω x)) *
        inner ℂ (R.joinONB P Ab A x x ⟨b, p⟩) (cupState P R ω x) := by
  unfold cupWeight
  rw [fibreMap_unitPt, fibreJ_conj_coord]

/-- **An arrow on the first factor passes through the join.** -/
theorem right_joinV {X Y : Word L} {a b c : Lab} (pr : R.w X ⟶ R.w X) (u : P.Vec a (R.w X ⊗ P.obj b))
    (v : P.Vec b (R.w Y ⊗ P.obj c)) :
    (P.rowState a).right (((R.e X Y).hom ≫ (pr ▷ R.w Y) ≫ (R.e X Y).inv) ▷ P.obj c) (R.joinV P X Y a b c u v) =
      R.joinV P X Y a b c ((P.rowState a).right (pr ▷ P.obj b) u) v := by
  obtain ⟨u', rfl⟩ := ((P.rowState a).vector _).surjective u
  obtain ⟨v', rfl⟩ := ((P.rowState b).vector _).surjective v
  rw [R.joinV_apply, ComplexDagger.RowState.right_vector, ComplexDagger.RowState.right_vector, R.joinV_apply]
  congr 1
  unfold PointedLabels.joinHom
  simp only [comp_whiskerRight, Category.assoc]
  rw [← comp_whiskerRight_assoc (R.e X Y).inv, Iso.inv_hom_id, id_whiskerRight, Category.id_comp,
    ← associator_inv_naturality_left_assoc, ← whisker_exchange_assoc]

/-- **The weights of the inner labels of a cup, by orthogonal projections on the first factor of closure `d`,
each supported at inner labels where a function takes one value** (Lemmas 17.15 and 17.19): the weighted sum
of the function is `d` times its sum over the projections at the values `f (σ g)`. -/
theorem cupWeight_sum_shift_of_val {Ab A : Word L} (ω : F.homSpan .empty (.tensor Ab A)) {Γ : Type*} [Fintype Γ]
    [DecidableEq Γ] (pr : Γ → (R.w Ab ⟶ R.w Ab)) (hidem : ∀ g h, pr g ≫ pr h = if g = h then pr g else 0)
    (hadj : ∀ g, d.adjoint (pr g) = pr g) (htot : ∑ g, pr g = 𝟙 _) (x : Lab) (σ : Γ → Lab) (f : Lab → ℂ)
    (hsupp : ∀ g (b : Lab), f b ≠ f (σ g) → ∀ u : P.obj x ⟶ R.w Ab ⊗ P.obj b, u ≫ (pr g ▷ P.obj b) = 0)
    (dval : ℂ) (hclos : ∀ g, (R.e₀.inv ≫ R.G ω) ≫ ((R.e Ab A).hom ≫ (pr g ▷ R.w A) ≫ (R.e Ab A).inv) ≫
      d.adjoint (R.e₀.inv ≫ R.G ω) = dval • 𝟙 _) :
    ∑ b, cupWeight P R ω x b * f b = dval * ∑ g, f (σ g) := by
  obtain ⟨T, hT⟩ : ∃ T : Γ → (R.w (.tensor Ab A) ⟶ R.w (.tensor Ab A)),
      T = fun g => (R.e Ab A).hom ≫ (pr g ▷ R.w A) ≫ (R.e Ab A).inv := ⟨_, rfl⟩
  have he : d.adjoint (R.e Ab A).inv = (R.e Ab A).hom := by rw [← R.e_unitary, d.adjoint_adjoint]
  have hTadj : ∀ g, d.adjoint (T g) = T g := by
    intro g
    rw [hT]
    simp only [d.adjoint_comp, d.adjoint_whiskerRight, hadj, he, R.e_unitary, Category.assoc]
  have hTT : ∀ g h, T h ≫ T g = if h = g then T g else 0 := by
    intro g h
    rw [hT]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← comp_whiskerRight_assoc, hidem]
    split_ifs with hgh
    · subst hgh
      rfl
    · rw [MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp, Limits.comp_zero]
  have hTsum : ∑ g, T g = 𝟙 _ := by
    rw [hT]
    simp only [← Preadditive.comp_sum, ← Preadditive.sum_comp, ← CategoryTheory.sum_whiskerRight, htot,
      id_whiskerRight, Category.id_comp, Iso.hom_inv_id]
  have hTclos : ∀ g, (R.e₀.inv ≫ R.G ω) ≫ T g ≫ d.adjoint (R.e₀.inv ≫ R.G ω) = dval • 𝟙 _ := by
    intro g
    rw [hT]
    exact hclos g
  set V := cupState P R ω x with hV
  set j := R.joinONB P Ab A x x with hj
  obtain ⟨Vg, hVg⟩ : ∃ Vg : Γ → P.Vec x (R.w (.tensor Ab A) ⊗ P.obj x),
      Vg = fun g => (P.rowState x).right (T g ▷ P.obj x) V := ⟨_, rfl⟩
  let φ : (R.w (.tensor Ab A) ⊗ P.obj x ⟶ R.w (.tensor Ab A) ⊗ P.obj x) →+
      Module.End ℂ (P.Vec x (R.w (.tensor Ab A) ⊗ P.obj x)) :=
    AddMonoidHom.mk' (fun f => (P.rowState x).right f) (fun f g => P.right_add x f g)
  have hright0 : (P.rowState x).right (0 : R.w (.tensor Ab A) ⊗ P.obj x ⟶ R.w (.tensor Ab A) ⊗ P.obj x) = 0 :=
    map_zero φ
  have hsumV : ∑ g, Vg g = V := by
    have hmap : ∑ g, (P.rowState x).right (T g ▷ P.obj x) = (P.rowState x).right (𝟙 _) := by
      change ∑ g, φ (T g ▷ P.obj x) = φ (𝟙 _)
      rw [← map_sum, ← CategoryTheory.sum_whiskerRight, hTsum, id_whiskerRight]
    have := congrArg (fun m : Module.End ℂ _ => m V) hmap
    rw [hVg]
    simpa only [LinearMap.sum_apply, P.right_id, LinearMap.id_apply] using this
  have hclosV : ∀ g, inner ℂ V (Vg g) = dval := by
    intro g
    rw [hVg]
    change inner ℂ V ((P.rowState x).right (T g ▷ P.obj x) V) = dval
    rw [hV, cupState, ComplexDagger.RowState.right_vector, ComplexDagger.RowState.inner_vector]
    change P.coeff x _ = dval
    apply P.coeff_eq
    have hl : d.adjoint (λ_ (P.obj x)).inv = (λ_ (P.obj x)).hom := by
      rw [← d.adjoint_leftUnitor, d.adjoint_adjoint]
    rw [d.adjoint_comp, d.adjoint_whiskerRight, hl]
    simp only [Category.assoc]
    rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc,
      show ((R.e₀.inv ≫ R.G ω) ≫ T g) ≫ d.adjoint (R.e₀.inv ≫ R.G ω) = dval • 𝟙 _ from by
        rw [Category.assoc]; exact hTclos g, MonoidalLinear.smul_whiskerRight,
      id_whiskerRight, Linear.smul_comp, Linear.comp_smul, Category.id_comp, Iso.inv_hom_id]
  have hcomp : ∀ g h, (P.rowState x).right (T g ▷ P.obj x) ((P.rowState x).right (T h ▷ P.obj x) V) =
      (P.rowState x).right ((T h ≫ T g) ▷ P.obj x) V := by
    intro g h
    rw [comp_whiskerRight, P.right_comp, LinearMap.comp_apply]
  have hinner : ∀ g h, inner ℂ (Vg g) (Vg h) = if g = h then dval else 0 := by
    intro g h
    have e1 : inner ℂ (Vg g) (Vg h) = inner ℂ V ((P.rowState x).right ((T h ≫ T g) ▷ P.obj x) V) := by
      rw [hVg]
      change inner ℂ ((P.rowState x).right (T g ▷ P.obj x) V) ((P.rowState x).right (T h ▷ P.obj x) V) = _
      rw [← P.inner_right_adjoint, d.adjoint_whiskerRight, hTadj, hcomp]
    rw [e1, hTT]
    split_ifs with h1 h2 h2
    · subst h1
      have := hclosV h
      rw [hVg] at this
      exact this
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · rw [MonoidalPreadditive.zero_whiskerRight, hright0, LinearMap.zero_apply, inner_zero_right]
  have hzero : ∀ g (α : Σ b : Lab, P.Idx x (R.w Ab ⊗ P.obj b) × P.Idx b (R.w A ⊗ P.obj x)),
      f α.1 ≠ f (σ g) → inner ℂ (j α) (Vg g) = 0 := by
    intro g α hα
    have e1 : inner ℂ (j α) (Vg g) = inner ℂ ((P.rowState x).right (T g ▷ P.obj x) (j α)) V := by
      rw [hVg]
      change inner ℂ (j α) ((P.rowState x).right (T g ▷ P.obj x) V) = _
      rw [← hTadj g, ← d.adjoint_whiskerRight, P.inner_right_adjoint, d.adjoint_whiskerRight, hTadj]
    rw [e1, hj, GeneratedReading.joinONB, OrthonormalBasis.coe_mk]
    change inner ℂ ((P.rowState x).right (T g ▷ P.obj x)
      (R.joinV P Ab A x α.1 x (R.basis P Ab x α.1 α.2.1) (R.basis P A α.1 x α.2.2))) V = 0
    rw [hT]
    rw [right_joinV]
    obtain ⟨u', hu'⟩ := ((P.rowState x).vector _).surjective (R.basis P Ab x α.1 α.2.1)
    rw [← hu', ComplexDagger.RowState.right_vector, hsupp g α.1 hα u', map_zero, LinearMap.map_zero₂,
      inner_zero_left]
  calc ∑ b, cupWeight P R ω x b * f b
      = ∑ α : (Σ b : Lab, P.Idx x (R.w Ab ⊗ P.obj b) × P.Idx b (R.w A ⊗ P.obj x)),
          star (inner ℂ (j α) V) * inner ℂ (j α) V * f α.1 := by
        rw [Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [cupWeight_eq, Finset.sum_mul]
    _ = ∑ h, ∑ g, ∑ α : (Σ b : Lab, P.Idx x (R.w Ab ⊗ P.obj b) × P.Idx b (R.w A ⊗ P.obj x)),
          star (inner ℂ (j α) (Vg g)) * inner ℂ (j α) (Vg h) * f α.1 := by
        conv_lhs => rw [← hsumV]
        simp only [inner_sum, star_sum, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Finset.sum_comm]
    _ = ∑ h, ∑ g, f (σ g) * inner ℂ (Vg g) (Vg h) := by
        refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun g _ => ?_
        rw [← j.sum_inner_mul_inner (Vg g) (Vg h), Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        by_cases hα : f α.1 = f (σ g)
        · rw [hα, Complex.star_def, inner_conj_symm]
          ring
        · have h0 := hzero g α hα
          have h0' : inner ℂ (Vg g) (j α) = 0 := by rw [← inner_conj_symm, h0, map_zero]
          rw [h0, h0', star_zero]
          ring
    _ = dval * ∑ g, f (σ g) := by
        simp only [hinner, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.mul_sum]
        refine Finset.sum_congr rfl fun g _ => ?_
        ring

/-- **The weights of the inner labels of a cup average every function of the points** (Lemma 17.19):
with orthogonal projections on the first factor of closure `d`, each supported at the inner labels with the point
`y (σ g)`, and maps `y` to points such that `g ↦ y (σ g)` and `y` have fibres of constant size, the weighted sum of
every function of `y` is `|Γ| d` times its average over the labels. -/
theorem cupWeight_average_of_val {Ab A : Word L} (ω : F.homSpan .empty (.tensor Ab A)) {Γ : Type*} [Fintype Γ]
    [DecidableEq Γ] (pr : Γ → (R.w Ab ⟶ R.w Ab)) (hidem : ∀ g h, pr g ≫ pr h = if g = h then pr g else 0)
    (hadj : ∀ g, d.adjoint (pr g) = pr g) (htot : ∑ g, pr g = 𝟙 _) (x : Lab) (σ : Γ → Lab)
    {Y : Type*} [Fintype Y] [DecidableEq Y] [Nonempty Y] (y : Lab → Y)
    (hsupp : ∀ g (b : Lab), y b ≠ y (σ g) → ∀ u : P.obj x ⟶ R.w Ab ⊗ P.obj b, u ≫ (pr g ▷ P.obj b) = 0)
    (dval : ℂ) (hclos : ∀ g, (R.e₀.inv ≫ R.G ω) ≫ ((R.e Ab A).hom ≫ (pr g ▷ R.w A) ≫ (R.e Ab A).inv) ≫
      d.adjoint (R.e₀.inv ≫ R.G ω) = dval • 𝟙 _)
    (nΓ nJ : ℕ) (hτ : ∀ p, (Finset.univ.filter fun g => y (σ g) = p).card = nΓ)
    (hy : ∀ p, (Finset.univ.filter fun b => y b = p).card = nJ) (hJ : 0 < nJ) (f : Y → ℂ) :
    ∑ b, cupWeight P R ω x b * f (y b) =
      ((Fintype.card Γ : ℂ) * dval) * ((Fintype.card Lab : ℂ)⁻¹ * ∑ b, f (y b)) := by
  rw [cupWeight_sum_shift_of_val P R ω pr hidem hadj htot x σ (fun b => f (y b))
      (fun g b hb => hsupp g b fun e => hb (by rw [e])) dval hclos,
    sum_comp_eq_card_mul_avg (fun g => y (σ g)) y nΓ nJ hτ hy hJ f]
  ring

omit [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)] in
/-- **The closure of a read cup is the closure of its cup state** `e₀⁻¹ ≫ G ω ≫ e`. -/
theorem readClosure_eq {Ab A : Word L} (ω : F.homSpan .empty (.tensor Ab A)) (pr : R.w Ab ⟶ R.w Ab) :
    (R.e₀.inv ≫ R.G ω) ≫ ((R.e Ab A).hom ≫ (pr ▷ R.w A) ≫ (R.e Ab A).inv) ≫ d.adjoint (R.e₀.inv ≫ R.G ω) =
      (R.e₀.inv ≫ R.G ω ≫ (R.e Ab A).hom) ≫ (pr ▷ R.w A) ≫ d.adjoint (R.e₀.inv ≫ R.G ω ≫ (R.e Ab A).hom) := by
  rw [show R.e₀.inv ≫ R.G ω ≫ (R.e Ab A).hom = (R.e₀.inv ≫ R.G ω) ≫ (R.e Ab A).hom from
      (Category.assoc _ _ _).symm, d.adjoint_comp ((R.e₀.inv ≫ R.G ω)) (R.e Ab A).hom, R.e_unitary]
  simp only [Category.assoc]

omit [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)] in
/-- **A cup identified with another by unitaries on its two factors**: unitaries `u`, `v` from the factors of the cup
state of `ω₂` in a second reading to those of `ω` carry the one cup state to the other. -/
def CupIdentified {L₂ : Type} {F₂ : Alphabet L₂} (R₂ : GeneratedReading d F₂) {Ab A : Word L} {Ab₂ A₂ : Word L₂}
    (ω : F.homSpan .empty (.tensor Ab A)) (ω₂ : F₂.homSpan .empty (.tensor Ab₂ A₂)) (u : R₂.w Ab₂ ⟶ R.w Ab)
    (v : R₂.w A₂ ⟶ R.w A) : Prop :=
  u ≫ d.adjoint u = 𝟙 _ ∧ d.adjoint u ≫ u = 𝟙 _ ∧ v ≫ d.adjoint v = 𝟙 _ ∧ d.adjoint v ≫ v = 𝟙 _ ∧
    (R₂.e₀.inv ≫ R₂.G ω₂ ≫ (R₂.e Ab₂ A₂).hom) ≫ (u ⊗ₘ v) = R.e₀.inv ≫ R.G ω ≫ (R.e Ab A).hom

omit [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)] in
/-- A reading identifies every cup with itself by the identities. -/
theorem cupIdentified_refl {Ab A : Word L} (ω : F.homSpan .empty (.tensor Ab A)) :
    CupIdentified R R ω ω (𝟙 _) (𝟙 _) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [d.adjoint_id, tensorHom_id, id_whiskerRight, Category.comp_id]

/-- **The weights of a cup identified unitarily with another cup average as the other's** (Lemma 17.19): if
unitaries `u`, `v` identify the factors of the cup state of `ω₂` in a second reading with those of `ω`, carrying the
one cup state to the other, the projections `u Π_g u*` of the second reading inherit from the projections `Π_g` of the
first their idempotence, adjoints, sum, label supports and closures, so the weights of `ω₂` average as in
`cupWeight_average_of_val`. -/
theorem cupWeight_average_of_unitary_of_val {L₂ : Type} {F₂ : Alphabet L₂} (R₂ : GeneratedReading d F₂)
    {Ab A : Word L} {Ab₂ A₂ : Word L₂} (ω : F.homSpan .empty (.tensor Ab A))
    (ω₂ : F₂.homSpan .empty (.tensor Ab₂ A₂)) (u : R₂.w Ab₂ ⟶ R.w Ab) (v : R₂.w A₂ ⟶ R.w A)
    (hid : CupIdentified R R₂ ω ω₂ u v)
    {Γ : Type*} [Fintype Γ] [DecidableEq Γ] (pr : Γ → (R.w Ab ⟶ R.w Ab))
    (hidem : ∀ g h, pr g ≫ pr h = if g = h then pr g else 0)
    (hadj : ∀ g, d.adjoint (pr g) = pr g) (htot : ∑ g, pr g = 𝟙 _) (x : Lab) (σ : Γ → Lab)
    {Y : Type*} [Fintype Y] [DecidableEq Y] [Nonempty Y] (y : Lab → Y)
    (hsupp : ∀ g (b : Lab), y b ≠ y (σ g) → ∀ w : P.obj x ⟶ R.w Ab ⊗ P.obj b, w ≫ (pr g ▷ P.obj b) = 0)
    (dval : ℂ) (hclos : ∀ g, (R.e₀.inv ≫ R.G ω) ≫ ((R.e Ab A).hom ≫ (pr g ▷ R.w A) ≫ (R.e Ab A).inv) ≫
      d.adjoint (R.e₀.inv ≫ R.G ω) = dval • 𝟙 _)
    (nΓ nJ : ℕ) (hτ : ∀ p, (Finset.univ.filter fun g => y (σ g) = p).card = nΓ)
    (hy : ∀ p, (Finset.univ.filter fun b => y b = p).card = nJ) (hJ : 0 < nJ) (f : Y → ℂ) :
    ∑ b, cupWeight P R₂ ω₂ x b * f (y b) =
      ((Fintype.card Γ : ℂ) * dval) * ((Fintype.card Lab : ℂ)⁻¹ * ∑ b, f (y b)) := by
  obtain ⟨hu, hu', hv, hv', hcup⟩ := hid
  have hur : ∀ {Z : Q} (k : R.w Ab ⟶ Z), d.adjoint u ≫ u ≫ k = k := fun k => by
    rw [← Category.assoc, hu', Category.id_comp]
  refine cupWeight_average_of_val P R₂ ω₂ (fun g => u ≫ pr g ≫ d.adjoint u) (fun g h => ?_) (fun g => ?_) ?_ x σ
    y (fun g b hb w => ?_) dval (fun g => ?_) nΓ nJ hτ hy hJ f
  · have e : (u ≫ pr g ≫ d.adjoint u) ≫ (u ≫ pr h ≫ d.adjoint u) = u ≫ (pr g ≫ pr h) ≫ d.adjoint u := by
      simp only [Category.assoc, hur]
    rw [e, hidem g h]
    split_ifs
    · rfl
    · rw [Limits.zero_comp, Limits.comp_zero]
  · rw [d.adjoint_comp, d.adjoint_comp, d.adjoint_adjoint, hadj, Category.assoc]
  · rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, htot, Category.id_comp, hu]
  · have e : w ≫ ((u ≫ pr g ≫ d.adjoint u) ▷ P.obj b) =
        ((w ≫ (u ▷ P.obj b)) ≫ (pr g ▷ P.obj b)) ≫ (d.adjoint u ▷ P.obj b) := by
      simp only [comp_whiskerRight, Category.assoc]
    rw [e, hsupp g b hb, Limits.zero_comp]
  · have hc : R₂.e₀.inv ≫ R₂.G ω₂ ≫ (R₂.e Ab₂ A₂).hom =
        (R.e₀.inv ≫ R.G ω ≫ (R.e Ab A).hom) ≫ (d.adjoint u ⊗ₘ d.adjoint v) := by
      rw [← hcup, Category.assoc, tensorHom_comp_tensorHom, hu, hv, tensorHom_id, id_whiskerRight,
        Category.comp_id]
    have hmid : (d.adjoint u ⊗ₘ d.adjoint v) ≫ ((u ≫ pr g ≫ d.adjoint u) ▷ R₂.w A₂) ≫ (u ⊗ₘ v) =
        pr g ▷ R.w A := by
      rw [← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
      simp only [Category.assoc, hur, hu', hv', Category.id_comp, Category.comp_id]
      exact tensorHom_id _ _
    rw [readClosure_eq R₂ ω₂, hc, d.adjoint_comp, DaggerKaroubi.adjoint_tensor d, d.adjoint_adjoint,
      d.adjoint_adjoint]
    calc ((R.e₀.inv ≫ R.G ω ≫ (R.e Ab A).hom) ≫ (d.adjoint u ⊗ₘ d.adjoint v)) ≫
          ((u ≫ pr g ≫ d.adjoint u) ▷ R₂.w A₂) ≫ (u ⊗ₘ v) ≫ d.adjoint (R.e₀.inv ≫ R.G ω ≫ (R.e Ab A).hom)
        = (R.e₀.inv ≫ R.G ω ≫ (R.e Ab A).hom) ≫ ((d.adjoint u ⊗ₘ d.adjoint v) ≫
          ((u ≫ pr g ≫ d.adjoint u) ▷ R₂.w A₂) ≫ (u ⊗ₘ v)) ≫
            d.adjoint (R.e₀.inv ≫ R.G ω ≫ (R.e Ab A).hom) := by simp only [Category.assoc]
      _ = dval • 𝟙 _ := by rw [hmid]; exact (readClosure_eq R ω (pr g)).symm.trans (hclos g)

/-- **The weights of a cup identified unitarily with another cup average as the other's** (Lemma 17.19): if
unitaries `u`, `v` identify the factors of the cup state of `ω₂` in a second reading with those of `ω`, carrying the
one cup state to the other, the projections `u Π_g u*` of the second reading inherit from the projections `Π_g` of the
first their idempotence, adjoints, sum, label supports and closures, so the weights of `ω₂` average as in
`cupWeight_average`. -/
theorem cupWeight_average_of_unitary {L₂ : Type} {F₂ : Alphabet L₂} (R₂ : GeneratedReading d F₂)
    {Ab A : Word L} {Ab₂ A₂ : Word L₂} (ω : F.homSpan .empty (.tensor Ab A))
    (ω₂ : F₂.homSpan .empty (.tensor Ab₂ A₂)) (u : R₂.w Ab₂ ⟶ R.w Ab) (v : R₂.w A₂ ⟶ R.w A)
    (hid : CupIdentified R R₂ ω ω₂ u v)
    {Γ : Type*} [Fintype Γ] [DecidableEq Γ] (pr : Γ → (R.w Ab ⟶ R.w Ab))
    (hidem : ∀ g h, pr g ≫ pr h = if g = h then pr g else 0)
    (hadj : ∀ g, d.adjoint (pr g) = pr g) (htot : ∑ g, pr g = 𝟙 _) (x : Lab) (σ : Γ → Lab)
    (hsupp : ∀ g (b : Lab), b ≠ σ g → ∀ w : P.obj x ⟶ R.w Ab ⊗ P.obj b, w ≫ (pr g ▷ P.obj b) = 0)
    (dval : ℂ) (hclos : ∀ g, (R.e₀.inv ≫ R.G ω) ≫ ((R.e Ab A).hom ≫ (pr g ▷ R.w A) ≫ (R.e Ab A).inv) ≫
      d.adjoint (R.e₀.inv ≫ R.G ω) = dval • 𝟙 _) {Y : Type*} [Fintype Y] [DecidableEq Y] [Nonempty Y]
    (y : Lab → Y) (nΓ nJ : ℕ) (hτ : ∀ p, (Finset.univ.filter fun g => y (σ g) = p).card = nΓ)
    (hy : ∀ p, (Finset.univ.filter fun b => y b = p).card = nJ) (hJ : 0 < nJ) (f : Y → ℂ) :
    ∑ b, cupWeight P R₂ ω₂ x b * f (y b) =
      ((Fintype.card Γ : ℂ) * dval) * ((Fintype.card Lab : ℂ)⁻¹ * ∑ b, f (y b)) :=
  cupWeight_average_of_unitary_of_val P R R₂ ω ω₂ u v hid pr hidem hadj htot x σ y
    (fun g b hb => hsupp g b fun e => hb (congrArg y e)) dval hclos nΓ nJ hτ hy hJ f

end Generic

end SymPlGH.Evaluation.Ordinary.Palette
