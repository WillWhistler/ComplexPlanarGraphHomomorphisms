module

public import SymPlGH.Evaluation.Ordinary.Palette.StateSuperStar
public import SymPlGH.Algebra.SuperStar.StarMatrixUnits
public import SymPlGH.Algebra.SuperStar.SuperCentre
public import SymPlGH.Evaluation.Ordinary.Palette.Notation

/-!
# Even matrix units of the strand at super points

See Section 17.

Let the neutral projection `Pr` of the strand be resolved by even points `U i` and odd points `V j`, with the read
product and unit having the coordinates `M` and `e` on the even points, and let the super coordinate algebra `A` have
the product `s M`, the unit `s⁻¹ e` and the star `s̄/s` times the cup coordinates. Then:

* the left involution keeps the neutral grade (`starState_comp_grade`), and its components on the even points are the
  cup coordinates with the two factors exchanged (`starState_point_comp_adjoint`);
* the cup coordinates are symmetric, by the trace law of `A` (`cupCoord_symm_of_trace`), so the left involution of
  the point of an even coordinate vector is the point of its star (`starState_superEvenPt`), as is the right one;
* the points `s Σ_i c_i U i` of even matrix units `c` of the blocks of `A` are matrix units of the neutral algebra as
  states of the strand (`stateMatrixUnits_superEvenPt`): the product, both involutions and the unit of the states are
  those of the coordinates.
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

/-- **The adjoint of the left involution against an arrow** is the arrow followed by the left multiplication and
the counit. -/
theorem adjoint_starState_comp (z : 𝟙_ Q ⟶ R.w αA) {S : Q} (x : S ⟶ R.w αA) :
    d.adjoint (starState P words R z ≫ d.adjoint x) =
      x ≫ lmulA P words R z ≫ d.adjoint (unitReadA P words R) := by
  unfold starState lmulA
  simp only [d.adjoint_comp, d.adjoint_adjoint, d.adjoint_whiskerRight, d.adjoint_leftUnitor, Category.assoc]

/-- The star state is additive. -/
theorem starState_add (z z' : 𝟙_ Q ⟶ R.w αA) :
    starState P words R (z + z') = starState P words R z + starState P words R z' := by
  unfold starState
  rw [map_add, MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp, Preadditive.comp_add,
    Preadditive.comp_add]

/-- The star state is additive over finite sums. -/
theorem starState_sum {κ : Type} (s : Finset κ) (z : κ → (𝟙_ Q ⟶ R.w αA)) :
    starState P words R (∑ i ∈ s, z i) = ∑ i ∈ s, starState P words R (z i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    unfold starState
    simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, starState_add, ih]

section Grade

variable {D : ℕ} {gr : Fin D → (R.w αA ⟶ R.w αA)}
  (horthG : ∀ t s, t ≠ s → gr t ≫ gr s = 0) (hadj : ∀ t, d.adjoint (gr t) = gr t) (htotG : ∑ t, gr t = 𝟙 _)
  {mulIdx : Fin D → Fin D → Fin D} (hmul : GradedMulR P words R gr mulIdx)
  {t₀ : Fin D} (hl : ∀ k, mulIdx t₀ k = k) (hunit : unitReadA P words R ≫ gr t₀ = unitReadA P words R)

include horthG hadj hmul hl hunit in
/-- The star state of a state of grade `t₀` vanishes against other grades. -/
theorem starState_comp_grade_ne {z : 𝟙_ Q ⟶ R.w αA} (hz : z ≫ gr t₀ = z) {h : Fin D} (hh : h ≠ t₀) :
    starState P words R z ≫ gr h = 0 := by
  have hz' : d.adjoint z = gr t₀ ≫ d.adjoint z := by
    conv_lhs => rw [← hz]
    rw [d.adjoint_comp, hadj]
  have key : d.adjoint (mulReadA P words R) ≫ (gr t₀ ⊗ₘ gr h) =
      gr h ≫ d.adjoint (mulReadA P words R) ≫ (gr t₀ ⊗ₘ gr h) := by
    have e := hmul t₀ h
    rw [hl] at e
    have e' := congrArg d.adjoint e
    simp only [d.adjoint_comp, SymPlGH.Decision.Spaces.Graded.adjoint_tensorHom, hadj, Category.assoc] at e'
    exact e'.symm
  have h0 : unitReadA P words R ≫ gr h = 0 := by
    rw [← hunit, Category.assoc, horthG t₀ h (Ne.symm hh), Limits.comp_zero]
  unfold starState
  simp only [Category.assoc]
  rw [← leftUnitor_naturality, ← whisker_exchange_assoc, hz', comp_whiskerRight, Category.assoc,
    ← MonoidalCategory.tensorHom_def'_assoc, reassoc_of% key, reassoc_of% h0, Limits.zero_comp]

include horthG hadj htotG hmul hl hunit in
/-- **The left involution keeps the neutral grade.** -/
theorem starState_comp_grade {z : 𝟙_ Q ⟶ R.w αA} (hz : z ≫ gr t₀ = z) :
    starState P words R z ≫ gr t₀ = starState P words R z := by
  conv_rhs => rw [← Category.comp_id (starState P words R z), ← htotG, Preadditive.comp_sum]
  rw [Finset.sum_eq_single t₀ (fun h _ hh => starState_comp_grade_ne horthG hadj hmul hl hunit hz hh)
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

include horthU hee hη in
/-- **The components of the left involution of an even point are the cup coordinates** with the two factors
exchanged. -/
theorem starState_point_comp_adjoint (i a : Fin m) :
    starState P words R (U i) ≫ d.adjoint (U a) =
      (∑ k, e (.inl k) * star (M (.inl i) (.inl a) (.inl k))) • 𝟙 _ := by
  have h := adjoint_starState_comp (P := P) (words := words) (R := R) (U i) (U a)
  rw [reassoc_of% (point_comp_lmulA (P := P) (words := words) (R := R) (U i) (U a)),
    reassoc_of% (hee i a), hη, Preadditive.sum_comp] at h
  simp only [Linear.smul_comp, point_comp_adjoint_unit horthU, hη, smul_smul, ← Finset.sum_smul] at h
  have h2 := congrArg d.adjoint h
  rw [d.adjoint_adjoint, LinearMap.map_smulₛₗ, d.adjoint_id] at h2
  rw [h2]
  congr 1
  simp only [starRingEnd_apply, star_sum, star_mul', star_star]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

variable {A : FinSuperStarAlgebra} (eqv : Fin m ⊕ Fin m' ≃ Fin A.N) (s : ℂ)
  (hmulA : ∀ x y k, A.mul x y (eqv k) = ∑ a, ∑ b, s * M a b k * x (eqv a) * y (eqv b))
  (hγ : ∀ x k, (A.γ *ᵥ x) (eqv k) = sgn (Sum.elim (fun _ => 0) (fun _ => 1) k) * x (eqv k))
  (hu : ∀ k, A.u (eqv (.inl k)) = s⁻¹ * e (.inl k))

include hmulA in
/-- The product of the basis vectors at `eqv a` and `eqv b` has entry `s * M a b k` at `eqv k`. -/
theorem mul_single_single_apply (a b k : Fin m ⊕ Fin m') :
    A.mul (Pi.single (eqv a) 1) (Pi.single (eqv b) 1) (eqv k) = s * M a b k := by
  rw [hmulA]
  rw [Finset.sum_eq_single a (fun a' _ ha' => Finset.sum_eq_zero fun b' _ => by
    rw [Pi.single_eq_of_ne (eqv.injective.ne ha')]; ring) (fun h => absurd (Finset.mem_univ a) h)]
  rw [Finset.sum_eq_single b (fun b' _ hb' => by
    rw [Pi.single_eq_of_ne (eqv.injective.ne hb')]; ring) (fun h => absurd (Finset.mem_univ b) h)]
  simp

include hmulA hγ hu in
/-- **The cup coordinates are symmetric** (the trace law of the coordinate algebra): `Σ_k e_k M̄(a, b, k)` does not
depend on the order of `a` and `b`. -/
theorem cupCoord_symm_of_trace (hs : s ≠ 0) (a b : Fin m ⊕ Fin m') :
    ∑ k, e (.inl k) * star (M a b (.inl k)) = ∑ k, e (.inl k) * star (M b a (.inl k)) := by
  have hodd : ∀ j, A.u (eqv (.inr j)) = 0 := fun j => odd_coord_eq_zero eqv hγ A.γ_u j
  have hτ : ∀ a b : Fin m ⊕ Fin m', star A.u ⬝ᵥ A.mul (Pi.single (eqv a) 1) (Pi.single (eqv b) 1) =
      star s⁻¹ * s * ∑ k, star (e (.inl k)) * M a b (.inl k) := fun a b => by
    rw [dotProduct, ← eqv.sum_comp, Fintype.sum_sum_type]
    simp only [Pi.star_apply, hodd, star_zero, zero_mul, Finset.sum_const_zero, add_zero, hu,
      mul_single_single_apply eqv s hmulA, star_mul', Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have ht := A.trace (Pi.single (eqv a) 1) (Pi.single (eqv b) 1)
  change star A.u ⬝ᵥ A.mul (Pi.single (eqv a) 1) (Pi.single (eqv b) 1) =
    star A.u ⬝ᵥ A.mul (Pi.single (eqv b) 1) (Pi.single (eqv a) 1) at ht
  rw [hτ, hτ] at ht
  have hne : star s⁻¹ * s ≠ 0 := mul_ne_zero (star_ne_zero.mpr (inv_ne_zero hs)) hs
  have h' := congrArg star (mul_left_cancel₀ hne ht)
  simp only [star_sum, star_mul', star_star] at h'
  simpa only [mul_comm (star (M _ _ _))] using h'

variable (hst : ∀ x a, A.sstar x (eqv a) =
    (star s * s⁻¹) * ∑ b, (∑ k, e (.inl k) * star (M a b (.inl k))) * star (x (eqv b)))
  {D : ℕ} {gr : Fin D → (R.w αA ⟶ R.w αA)}
  (horthG : ∀ t s, t ≠ s → gr t ≫ gr s = 0) (hadj : ∀ t, d.adjoint (gr t) = gr t) (htotG : ∑ t, gr t = 𝟙 _)
  {mulIdx : Fin D → Fin D → Fin D} (hmul : GradedMulR P words R gr mulIdx)
  {t₀ : Fin D} (hl : ∀ k, mulIdx t₀ k = k) (hr : ∀ k, mulIdx k t₀ = k)
  (hunit : unitReadA P words R ≫ gr t₀ = unitReadA P words R)
  (hgt : gr t₀ = Pr) (hU : ∀ i, U i ≫ Pr = U i)

include htot h₁f horthU hee hη hmulA hγ hu hst horthG hadj htotG hmul hl hunit hgt hU in
/-- **The left involution of the point of an even coordinate vector is the point of its star** (Lemma 17.16). -/
theorem starState_superEvenPt (hs : s ≠ 0) {y : Fin A.N → ℂ} (hy : A.γ *ᵥ y = y) :
    starState P words R (superEvenPt U eqv s y) = superEvenPt U eqv s (A.sstar y) := by
  have hz : superEvenPt U eqv s y ≫ gr t₀ = superEvenPt U eqv s y := by
    rw [hgt, superEvenPt_comp_proj eqv s hU]
  have h1 : starState P words R (superEvenPt U eqv s y) ≫ Pr = starState P words R (superEvenPt U eqv s y) := by
    rw [← hgt]
    exact starState_comp_grade horthG hadj htotG hmul hl hunit hz
  refine (state_eq_sum_points htot h₁f h1).trans (Eq.trans ?_
    (state_eq_sum_points htot h₁f (superEvenPt_comp_proj eqv s hU (A.sstar y))).symm)
  refine Finset.sum_congr rfl fun a _ => ?_
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  rw [superEvenPt_comp_adjoint horthU eqv s, hst]
  unfold superEvenPt
  rw [starState_smul, starState_sum]
  simp only [starState_smul, Linear.smul_comp, Preadditive.sum_comp,
    starState_point_comp_adjoint horthU hee hη, smul_smul, ← Finset.sum_smul]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
  rw [Fintype.sum_sum_type]
  simp only [odd_coord_eq_zero eqv hγ hy, star_zero, mul_zero, Finset.sum_const_zero, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [cupCoord_symm_of_trace eqv s hmulA hγ hu hs (.inl a) (.inl i)]
  field_simp
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

omit [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] in
/-- The even super point of zero is zero. -/
theorem superEvenPt_zero : superEvenPt U eqv s (0 : Fin A.N → ℂ) = 0 := by
  unfold superEvenPt
  simp

include hη hu in
/-- **The point of the unit of the coordinate algebra is the read unit.** -/
theorem superEvenPt_unit (hs : s ≠ 0) : superEvenPt U eqv s A.u = unitReadA P words R := by
  unfold superEvenPt
  rw [hη, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hu, smul_smul, ← mul_assoc, mul_inv_cancel₀ hs, one_mul]

include htot h₁f horthU hee hη hmulA hγ hu hst horthG hadj htotG hmul hl hr hunit hgt hU in
/-- **Even matrix units of the coordinate algebra give matrix units of the neutral algebra as states of the strand**
at super points (Lemma 17.27, type Q): `s Σ_i c_i U i` for even matrix units `c` of the blocks of `A`. -/
theorem stateMatrixUnits_superEvenPt (hs : s ≠ 0) {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}
    {c : Blk → Fin B → Fin B → Fin A.N → ℂ}
    (hc : ∀ l p q l' p' q', A.mul (c l p q) (c l' p' q') = if l = l' ∧ q = p' then c l p q' else 0)
    (hcs : ∀ l p q, A.sstar (c l p q) = c l q p) (hcu : ∑ l, ∑ p, c l p p = A.u)
    (hev : ∀ l p q, A.γ *ᵥ c l p q = c l p q) :
    StateMatrixUnits P words R (fun l p q => superEvenPt U eqv s (c l p q)) where
  mul l p q l' p' q' := by
    rw [prodStates_eq_comp_rmulA, superEvenPt_comp_rmulA hee eqv s hmulA hγ (hev l p q) (hev l' p' q'), hc]
    split_ifs
    · rfl
    · exact superEvenPt_zero eqv s
  star l p q := by
    rw [starState_superEvenPt htot h₁f horthU hee hη eqv s hmulA hγ hu hst horthG hadj htotG hmul hl hunit hgt hU
      hs (hev l p q), hcs]
  starR l p q := by
    rw [starStateR_superEvenPt htot h₁f horthU hee hη eqv s hγ hst horthG hadj htotG hmul hr hunit hgt hU hs
      (hev l p q), hcs]
  sum := by
    have hsum : ∀ (κ : Type) (t : Finset κ) (x : κ → Fin A.N → ℂ),
        ∑ i ∈ t, superEvenPt U eqv s (x i) = superEvenPt U eqv s (∑ i ∈ t, x i) := fun κ t x => by
      unfold superEvenPt
      simp only [Finset.sum_apply, Finset.sum_smul, ← Finset.smul_sum]
      rw [Finset.sum_comm]
    simp only [hsum]
    rw [hcu, superEvenPt_unit hη eqv s hu hs]

end Points

end SymPlGH.Evaluation.Ordinary.Palette
