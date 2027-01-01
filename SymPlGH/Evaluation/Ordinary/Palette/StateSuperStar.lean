module

public import SymPlGH.Evaluation.Ordinary.Palette.StateSuperCorners
public import SymPlGH.Decision.Spaces.Graded.Presented
public import SymPlGH.Evaluation.Ordinary.Palette.StateNeutralUnits
public import SymPlGH.Evaluation.Ordinary.Palette.Notation

/-!
# The involution of the strand at super points

Lemma 17.19 (the unitary coordinates of the cup), Theorem 17.23 (their adjoints use the two respective bends of
the adjoint state), Lemma 17.16 (an isomorphism of superalgebras with involution).

The right involution of a state, its adjoint bent through the right of the cup (`starStateR`), keeps the neutral
grade (`starStateR_comp_grade`), and its components on the even points are the cup coordinates
`C(a, i) = Σ_k e_k M̄(a, i, k)` (`starStateR_point_comp_adjoint`). So when the star of the coordinate algebra is
`s̄/s` times the cup coordinates, the right involution of the point of a coordinate vector is the point of its star
(`starStateR_superEvenPt`), and the right multiplication by the point of a self-adjoint even vector is self-adjoint
(`rmulA_adjoint_superEvenPt`): the hypothesis `hfadj` of `stateCorner_pairSpan_le_one`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Symmetric
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)
open SymPlGH.Algebra.SuperStar
open SymPlGH.Algebra.Super (sgn)
open scoped Matrix

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M₀ : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M₀ x y)} {P : PaletteData L}
  {W : Type} {words : W → List (LineLetter L.period)}

open scoped Notation.αA

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  {R : GeneratedReading d (statePalette P words)}

/-- **The adjoint of the right involution against an arrow** is the arrow followed by the right multiplication and
the counit. -/
theorem adjoint_starStateR_comp (z : 𝟙_ Q ⟶ R.w αA) {S : Q} (x : S ⟶ R.w αA) :
    d.adjoint (starStateR P words R z ≫ d.adjoint x) =
      x ≫ rmulA P words R z ≫ d.adjoint (unitReadA P words R) := by
  unfold starStateR rmulA
  simp only [d.adjoint_comp, d.adjoint_adjoint, d.adjoint_whiskerLeft, d.adjoint_rightUnitor, Category.assoc]

/-- The right star state is additive. -/
theorem starStateR_add (z z' : 𝟙_ Q ⟶ R.w αA) :
    starStateR P words R (z + z') = starStateR P words R z + starStateR P words R z' := by
  unfold starStateR
  rw [map_add, MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp, Preadditive.comp_add,
    Preadditive.comp_add]

/-- The right star state is additive over finite sums. -/
theorem starStateR_sum {κ : Type} (s : Finset κ) (z : κ → (𝟙_ Q ⟶ R.w αA)) :
    starStateR P words R (∑ i ∈ s, z i) = ∑ i ∈ s, starStateR P words R (z i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    unfold starStateR
    simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, starStateR_add, ih]

section Grade

variable {D : ℕ} {gr : Fin D → (R.w αA ⟶ R.w αA)}
  (horthG : ∀ t s, t ≠ s → gr t ≫ gr s = 0) (hadj : ∀ t, d.adjoint (gr t) = gr t) (htotG : ∑ t, gr t = 𝟙 _)
  {mulIdx : Fin D → Fin D → Fin D} (hmul : GradedMulR P words R gr mulIdx)
  {t₀ : Fin D} (hr : ∀ k, mulIdx k t₀ = k) (hunit : unitReadA P words R ≫ gr t₀ = unitReadA P words R)

include horthG hadj hmul hr hunit in
/-- The right star state of a state of grade `t₀` vanishes against other grades. -/
theorem starStateR_comp_grade_ne {z : 𝟙_ Q ⟶ R.w αA} (hz : z ≫ gr t₀ = z) {h : Fin D} (hh : h ≠ t₀) :
    starStateR P words R z ≫ gr h = 0 := by
  have hz' : d.adjoint z = gr t₀ ≫ d.adjoint z := by
    conv_lhs => rw [← hz]
    rw [d.adjoint_comp, hadj]
  have key : d.adjoint (mulReadA P words R) ≫ (gr h ⊗ₘ gr t₀) =
      gr h ≫ d.adjoint (mulReadA P words R) ≫ (gr h ⊗ₘ gr t₀) := by
    have e := hmul h t₀
    rw [hr] at e
    have e' := congrArg d.adjoint e
    simp only [d.adjoint_comp, SymPlGH.Decision.Spaces.Graded.adjoint_tensorHom, hadj, Category.assoc] at e'
    exact e'.symm
  have h0 : unitReadA P words R ≫ gr h = 0 := by
    rw [← hunit, Category.assoc, horthG t₀ h (Ne.symm hh), Limits.comp_zero]
  unfold starStateR
  simp only [Category.assoc]
  rw [← rightUnitor_naturality, whisker_exchange_assoc, hz', MonoidalCategory.whiskerLeft_comp, Category.assoc,
    ← MonoidalCategory.tensorHom_def_assoc, reassoc_of% key, reassoc_of% h0, Limits.zero_comp]

include horthG hadj htotG hmul hr hunit in
/-- **The right involution keeps the neutral grade.** -/
theorem starStateR_comp_grade {z : 𝟙_ Q ⟶ R.w αA} (hz : z ≫ gr t₀ = z) :
    starStateR P words R z ≫ gr t₀ = starStateR P words R z := by
  conv_rhs => rw [← Category.comp_id (starStateR P words R z), ← htotG, Preadditive.comp_sum]
  rw [Finset.sum_eq_single t₀ (fun h _ hh => starStateR_comp_grade_ne horthG hadj hmul hr hunit hz hh)
    (fun h => absurd (Finset.mem_univ _) h)]

end Grade

section Points

variable {fo : Q} {m m' : ℕ} {U : Fin m → (𝟙_ Q ⟶ R.w αA)} {V : Fin m' → (fo ⟶ R.w αA)}
  {Pr : R.w αA ⟶ R.w αA} (htot : Pr = ∑ i, d.adjoint (U i) ≫ U i + ∑ j, d.adjoint (V j) ≫ V j)
  (h₁f : ∀ g : 𝟙_ Q ⟶ fo, g = 0)
  (horthU : ∀ i i', U i' ≫ d.adjoint (U i) = (if i = i' then (1 : ℂ) else 0) • 𝟙 _)
  {M : Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → ℂ} {e : Fin m ⊕ Fin m' → ℂ}
  (hee : ∀ i j, (λ_ (𝟙_ Q)).inv ≫ (U i ⊗ₘ U j) ≫ mulReadA P words R = ∑ k, M (.inl i) (.inl j) (.inl k) • U k)
  (hη : unitReadA P words R = ∑ k, e (.inl k) • U k)

include htot h₁f in
/-- **A neutral state is the combination of the even points by its components.** -/
theorem state_eq_sum_points {t : 𝟙_ Q ⟶ R.w αA} (ht : t ≫ Pr = t) :
    t = ∑ a, (t ≫ d.adjoint (U a)) ≫ U a := by
  conv_lhs => rw [← ht, htot]
  rw [Preadditive.comp_add, Preadditive.comp_sum, Preadditive.comp_sum]
  have h0 : ∑ j, t ≫ d.adjoint (V j) ≫ V j = 0 :=
    Finset.sum_eq_zero fun j _ => by rw [← Category.assoc, h₁f (t ≫ _), Limits.zero_comp]
  rw [h0, add_zero]
  exact Finset.sum_congr rfl fun a _ => (Category.assoc _ _ _).symm

include horthU in
/-- A basis point followed by the adjoint of a combination of basis points is the conjugate
    coefficient times the identity. -/
theorem point_comp_adjoint_unit (k : Fin m) :
    U k ≫ d.adjoint (∑ j, e (.inl j) • U j) = star (e (.inl k)) • 𝟙 _ := by
  rw [map_sum, Preadditive.comp_sum]
  simp only [LinearMap.map_smulₛₗ, Linear.comp_smul, horthU, smul_smul]
  rw [Finset.sum_eq_single k (fun j _ hj => by simp [hj]) (fun h => absurd (Finset.mem_univ k) h)]
  simp

include horthU hee hη in
/-- **The components of the right involution of an even point are the cup coordinates.** -/
theorem starStateR_point_comp_adjoint (i a : Fin m) :
    starStateR P words R (U i) ≫ d.adjoint (U a) =
      (∑ k, e (.inl k) * star (M (.inl a) (.inl i) (.inl k))) • 𝟙 _ := by
  have h := adjoint_starStateR_comp (P := P) (words := words) (R := R) (U i) (U a)
  rw [reassoc_of% (point_comp_rmulA (P := P) (words := words) (R := R) (U i) (U a)), ← unitors_inv_equal,
    reassoc_of% (hee a i), hη, Preadditive.sum_comp] at h
  simp only [Linear.smul_comp, point_comp_adjoint_unit horthU, hη, smul_smul, ← Finset.sum_smul] at h
  have h2 := congrArg d.adjoint h
  rw [d.adjoint_adjoint, LinearMap.map_smulₛₗ, d.adjoint_id] at h2
  rw [h2]
  congr 1
  simp only [starRingEnd_apply, star_sum, star_mul', star_star]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

variable {A : FinSuperStarAlgebra} (eqv : Fin m ⊕ Fin m' ≃ Fin A.N) (s : ℂ)
  (hγ : ∀ x k, (A.γ *ᵥ x) (eqv k) = sgn (Sum.elim (fun _ => 0) (fun _ => 1) k) * x (eqv k))
  (hst : ∀ x a, A.sstar x (eqv a) =
    (star s * s⁻¹) * ∑ b, (∑ k, e (.inl k) * star (M a b (.inl k))) * star (x (eqv b)))
  {D : ℕ} {gr : Fin D → (R.w αA ⟶ R.w αA)}
  (horthG : ∀ t s, t ≠ s → gr t ≫ gr s = 0) (hadj : ∀ t, d.adjoint (gr t) = gr t) (htotG : ∑ t, gr t = 𝟙 _)
  {mulIdx : Fin D → Fin D → Fin D} (hmul : GradedMulR P words R gr mulIdx)
  {t₀ : Fin D} (hr : ∀ k, mulIdx k t₀ = k) (hunit : unitReadA P words R ≫ gr t₀ = unitReadA P words R)
  (hgt : gr t₀ = Pr) (hU : ∀ i, U i ≫ Pr = U i)

include hU in
/-- Even super points are fixed by the projection. -/
theorem superEvenPt_comp_proj (x : Fin A.N → ℂ) : superEvenPt U eqv s x ≫ Pr = superEvenPt U eqv s x := by
  unfold superEvenPt
  rw [Linear.smul_comp, Preadditive.sum_comp]
  simp only [Linear.smul_comp, hU]

include horthU in
/-- An even super point followed by the adjoint of a basis point is its scaled coordinate times the
    identity. -/
theorem superEvenPt_comp_adjoint (x : Fin A.N → ℂ) (a : Fin m) :
    superEvenPt U eqv s x ≫ d.adjoint (U a) = (s * x (eqv (.inl a))) • 𝟙 _ := by
  unfold superEvenPt
  rw [Linear.smul_comp, Preadditive.sum_comp]
  simp only [Linear.smul_comp, horthU, smul_smul]
  rw [Finset.sum_eq_single a (fun i _ hi => by simp [Ne.symm hi]) (fun h => absurd (Finset.mem_univ a) h)]
  simp [smul_smul]

include htot h₁f horthU hee hη hγ hst horthG hadj htotG hmul hr hunit hgt hU in
/-- **The right involution of the point of an even coordinate vector is the point of its star** (Guards step 103;
Lemma 17.16). -/
theorem starStateR_superEvenPt (hs : s ≠ 0) {y : Fin A.N → ℂ} (hy : A.γ *ᵥ y = y) :
    starStateR P words R (superEvenPt U eqv s y) = superEvenPt U eqv s (A.sstar y) := by
  have hz : superEvenPt U eqv s y ≫ gr t₀ = superEvenPt U eqv s y := by
    rw [hgt, superEvenPt_comp_proj eqv s hU]
  have h1 : starStateR P words R (superEvenPt U eqv s y) ≫ Pr = starStateR P words R (superEvenPt U eqv s y) := by
    rw [← hgt]
    exact starStateR_comp_grade horthG hadj htotG hmul hr hunit hz
  refine (state_eq_sum_points htot h₁f h1).trans (Eq.trans ?_
    (state_eq_sum_points htot h₁f (superEvenPt_comp_proj eqv s hU (A.sstar y))).symm)
  refine Finset.sum_congr rfl fun a _ => ?_
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  rw [superEvenPt_comp_adjoint horthU eqv s, hst]
  unfold superEvenPt
  rw [starStateR_smul, starStateR_sum]
  simp only [starStateR_smul, Linear.smul_comp, Preadditive.sum_comp,
    starStateR_point_comp_adjoint horthU hee hη, smul_smul, ← Finset.sum_smul]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
  rw [Fintype.sum_sum_type]
  simp only [odd_coord_eq_zero eqv hγ hy, star_zero, mul_zero, Finset.sum_const_zero, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  field_simp
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

include htot h₁f horthU hee hη hγ hst horthG hadj htotG hmul hr hunit hgt hU in
/-- **The right multiplication by the point of a self-adjoint even coordinate vector is self-adjoint**: the
hypothesis `hfadj` of `stateCorner_pairSpan_le_one` at the points of the diagonal units. -/
theorem rmulA_adjoint_superEvenPt (hs : s ≠ 0) {y : Fin A.N → ℂ} (hy : A.γ *ᵥ y = y) (hsa : A.sstar y = y) :
    d.adjoint (rmulA P words R (superEvenPt U eqv s y)) = rmulA P words R (superEvenPt U eqv s y) := by
  rw [rmulA_adjoint, starStateR_superEvenPt htot h₁f horthU hee hη eqv s hγ hst horthG hadj htotG hmul hr hunit
    hgt hU hs hy, hsa]

end Points

end SymPlGH.Evaluation.Ordinary.Palette
