module

public import SymPlGH.Paper.OddMomentStandardBalance
public import SymPlGH.Paper.OddMomentEnvelopeSetting
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Lagrange

/-!
# Spherical conjugate pairs exist in the formal setting of Section 43

Every conjugate pair `(X̄, s, r)` of an object `X` of the formal setting of Lemma 43.6 can be made spherical by
an invertible `A ∈ End(X)`: the twisted pair `s' = (A 1) s`, `r' = (1 (A⁻¹)^*) r` is again a conjugate pair, with
left functional `W ↦ λ(A W A^*)` and right functional `W ↦ ρ((A⁻¹)^* W A⁻¹)`.

The endomorphisms of `X` are the matrices of a corner `p · homE · p`. Write `λ(W) = tr(L W)` and
`ρ(W) = tr(R W)` with densities `L`, `R` in the corner; both are positive and have support `p`. With
`K = L^{1/2} R L^{1/2}` the choice `A = K^{1/4} L^{-1/2}` gives `A L A^* = (A⁻¹)^* R A⁻¹ = K^{1/2}`, the geometric
mean normalisation, so the twisted pair is spherical (`exists_spherical`). The square roots and inverses on the
support stay in the corner since they are polynomials without constant term in the matrices of the corner.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymPlGH.Paper.OddMoment

open CategoryTheory MonoidalCategory
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Tensor.Symmetry

universe u v

section Twist

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {X : C}

namespace Sph

/-- **The twisted pair** by an invertible `A` with inverse `B`: `s' = (A 1) s` and `r' = (1 B^*) r`. -/
def twist (P : ConjugatePair d X) (A B : X ⟶ X) (hAB : A ≫ B = 𝟙 X) (hBA : B ≫ A = 𝟙 X) :
    ConjugatePair d X where
  dual := P.dual
  s := P.s ≫ A ▷ P.dual
  r := P.r ≫ P.dual ◁ d.adjoint B
  zig := by
    rw [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_adjoint]
    have h := P.zig
    simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, ← whiskerLeft_comp, hAB]
    simpa using h
  zag := by
    rw [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_adjoint]
    have h := P.zag
    simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
    rw [associator_naturality_left_assoc, ← whisker_exchange_assoc A (P.dual ◁ B), ← associator_naturality_right_assoc,
      ← whisker_exchange_assoc P.s B, ← whisker_exchange A (d.adjoint P.r), reassoc_of% h]
    simp [reassoc_of% hBA]

theorem lfun_twist (P : ConjugatePair d X) (A B : X ⟶ X) (hAB : A ≫ B = 𝟙 X) (hBA : B ≫ A = 𝟙 X)
    (W : X ⟶ X) : lfun (twist P A B hAB hBA) W = lfun P (A ≫ W ≫ d.adjoint A) := by
  change (P.s ≫ A ▷ P.dual) ≫ W ▷ P.dual ≫ d.adjoint (P.s ≫ A ▷ P.dual) = _
  simp only [lfun, d.adjoint_comp, d.adjoint_whiskerRight, comp_whiskerRight, Category.assoc]

theorem rfun_twist (P : ConjugatePair d X) (A B : X ⟶ X) (hAB : A ≫ B = 𝟙 X) (hBA : B ≫ A = 𝟙 X)
    (W : X ⟶ X) : rfun (twist P A B hAB hBA) W = rfun P (d.adjoint B ≫ W ≫ B) := by
  change (P.r ≫ P.dual ◁ d.adjoint B) ≫ P.dual ◁ W ≫ d.adjoint (P.r ≫ P.dual ◁ d.adjoint B) = _
  simp only [rfun, d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_adjoint, whiskerLeft_comp,
    Category.assoc]

theorem rfun_self (P : ConjugatePair d X) (W : X ⟶ X) :
    rfun P (W ≫ d.adjoint W) = (P.r ≫ P.dual ◁ W) ≫ d.adjoint (P.r ≫ P.dual ◁ W) := by
  simp only [rfun, whiskerLeft_comp, d.adjoint_comp, d.adjoint_whiskerLeft, Category.assoc]

theorem lfun_adj (P : ConjugatePair d X) (W : X ⟶ X) : lfun P (d.adjoint W) = d.adjoint (lfun P W) := by
  simp only [lfun, d.adjoint_comp, d.adjoint_whiskerRight, d.adjoint_adjoint, Category.assoc]

theorem rfun_adj (P : ConjugatePair d X) (W : X ⟶ X) : rfun P (d.adjoint W) = d.adjoint (rfun P W) := by
  simp only [rfun, d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_adjoint, Category.assoc]

/-- The right functional as a linear map. -/
def rfunL (P : ConjugatePair d X) : (X ⟶ X) →ₗ[ℂ] (𝟙_ C ⟶ 𝟙_ C) where
  toFun := rfun P
  map_add' f g := by
    simp only [rfun, MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp, Preadditive.comp_add]
  map_smul' c f := by
    simp only [rfun, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, RingHom.id_apply]

end Sph

end Twist

namespace Root

section Corner

open scoped MatrixOrder ComplexOrder

variable {n : Type} [Fintype n] [DecidableEq n]

theorem cont (a : Matrix n n ℂ) (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ a) :=
  (Matrix.finite_real_spectrum (A := a)).continuousOn f

/-- Products of functions of a matrix with nonnegative spectrum. -/
theorem cfc_mul_pos {a : Matrix n n ℂ} (hs : ∀ x ∈ spectrum ℝ a, 0 ≤ x) (f g h : ℝ → ℝ)
    (hfg : ∀ x : ℝ, 0 ≤ x → f x * g x = h x) : cfc f a * cfc g a = cfc h a := by
  rw [← cfc_mul f g a (cont a f) (cont a g)]
  exact cfc_congr fun x hx => hfg x (hs x hx)

theorem cfc_mul_id {a : Matrix n n ℂ} (ha : IsSelfAdjoint a) (hs : ∀ x ∈ spectrum ℝ a, 0 ≤ x)
    (f h : ℝ → ℝ) (hfg : ∀ x : ℝ, 0 ≤ x → f x * x = h x) : cfc f a * a = cfc h a := by
  have e := cfc_mul_pos hs f (fun x => x) h hfg
  rwa [cfc_id' ℝ a ha] at e

theorem cfc_id_mul {a : Matrix n n ℂ} (ha : IsSelfAdjoint a) (hs : ∀ x ∈ spectrum ℝ a, 0 ≤ x)
    (f h : ℝ → ℝ) (hfg : ∀ x : ℝ, 0 ≤ x → x * f x = h x) : a * cfc f a = cfc h a := by
  have e := cfc_mul_pos hs (fun x => x) f h hfg
  rwa [cfc_id' ℝ a ha] at e

/-- **The functional calculus stays in a corner**: in a space of matrices closed under products, a function
vanishing at `0` of a self-adjoint member is a member. -/
theorem cfc_mem (S : Submodule ℂ (Matrix n n ℂ)) (hmul : ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S)
    {a : Matrix n n ℂ} (ha : a ∈ S) (f : ℝ → ℝ) (hf : f 0 = 0) : cfc f a ∈ S := by
  by_cases hsa : IsSelfAdjoint a
  · have hfin : (insert (0 : ℝ) (spectrum ℝ a)).Finite := (Matrix.finite_real_spectrum (A := a)).insert 0
    set s := hfin.toFinset
    set q : Polynomial ℝ := Lagrange.interpolate s id f
    have hq : ∀ x ∈ s, q.eval x = f x := fun x hx =>
      Lagrange.eval_interpolate_at_node (v := id) f (Set.injOn_id _) hx
    have h0 : q.coeff 0 = 0 := by
      rw [Polynomial.coeff_zero_eq_eval_zero, hq 0 (by simp [s]), hf]
    have e : cfc f a = Polynomial.aeval a q := by
      rw [← cfc_polynomial q a]
      exact cfc_congr fun x hx => (hq x (by simp [s, hx])).symm
    have hpow : ∀ k : ℕ, a ^ (k + 1) ∈ S := by
      intro k
      induction k with
      | zero => simpa using ha
      | succ k ih => rw [pow_succ]; exact hmul _ ih _ ha
    rw [e, Polynomial.aeval_eq_sum_range]
    refine S.sum_mem fun k _ => ?_
    rcases k with _ | k
    · rw [h0, zero_smul]; exact S.zero_mem
    · exact S.smul_of_tower_mem _ (hpow k)
  · rw [cfc_apply_of_not_predicate a hsa]; exact S.zero_mem

end Corner

section Family

open Idempotents SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair
open scoped Matrix MatrixOrder ComplexOrder

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

variable {L : Type} {F : Alphabet L}

/-- The matrix of a map of the formal setting. -/
abbrev mat {X Y : Fam F} (f : X ⟶ Y) : Matrix Y.obj.X.Idx X.obj.X.Idx ℂ := Env.read f.hom.f

theorem mat_comp {X Y Z : Fam F} (f : X ⟶ Y) (g : Y ⟶ Z) : mat (f ≫ g) = mat g * mat f := rfl
theorem mat_adj {X Y : Fam F} (f : X ⟶ Y) : mat ((famDagger F).adjoint f) = (mat f)ᴴ := rfl
theorem mat_add {X Y : Fam F} (f g : X ⟶ Y) : mat (f + g) = mat f + mat g := rfl
theorem mat_smul {X Y : Fam F} (c : ℂ) (f : X ⟶ Y) : mat (c • f) = c • mat f := rfl
theorem mat_id (X : Fam F) : mat (𝟙 X) = Env.read X.obj.p := rfl

theorem mat_injective {X Y : Fam F} : Function.Injective (mat (X := X) (Y := Y)) := fun f g h =>
  DaggerKaroubi.underlying_injective (Env.monoidalDagger F).toComplexDagger (Env.read_injective h)


/-- The matrices of the endomorphisms of `X`, a corner of the matrices. -/
def corner (X : Fam F) : Submodule ℂ (Matrix X.obj.X.Idx X.obj.X.Idx ℂ) :=
  LinearMap.range ({ toFun := mat, map_add' := mat_add, map_smul' := mat_smul } :
    (X ⟶ X) →ₗ[ℂ] Matrix X.obj.X.Idx X.obj.X.Idx ℂ)

theorem mem_corner {X : Fam F} {x : Matrix X.obj.X.Idx X.obj.X.Idx ℂ} : x ∈ corner X ↔ ∃ f : X ⟶ X, mat f = x :=
  Iff.rfl

theorem mat_mem (X : Fam F) (f : X ⟶ X) : mat f ∈ corner X := mem_corner.2 ⟨f, rfl⟩

theorem corner_mul {X : Fam F} {x y : Matrix X.obj.X.Idx X.obj.X.Idx ℂ} (hx : x ∈ corner X) (hy : y ∈ corner X) :
    x * y ∈ corner X := by
  obtain ⟨f, rfl⟩ := mem_corner.1 hx; obtain ⟨g, rfl⟩ := mem_corner.1 hy
  exact mem_corner.2 ⟨g ≫ f, rfl⟩

theorem corner_star {X : Fam F} {x : Matrix X.obj.X.Idx X.obj.X.Idx ℂ} (hx : x ∈ corner X) : xᴴ ∈ corner X := by
  obtain ⟨f, rfl⟩ := mem_corner.1 hx
  exact mem_corner.2 ⟨(famDagger F).adjoint f, rfl⟩

theorem p_mul {X : Fam F} {x : Matrix X.obj.X.Idx X.obj.X.Idx ℂ} (hx : x ∈ corner X) : mat (𝟙 X) * x = x := by
  obtain ⟨f, rfl⟩ := mem_corner.1 hx
  rw [← mat_comp, Category.comp_id]

theorem mul_p {X : Fam F} {x : Matrix X.obj.X.Idx X.obj.X.Idx ℂ} (hx : x ∈ corner X) : x * mat (𝟙 X) = x := by
  obtain ⟨f, rfl⟩ := mem_corner.1 hx
  rw [← mat_comp, Category.id_comp]

theorem p_sa (X : Fam F) : IsSelfAdjoint (mat (𝟙 X)) := by
  change (mat (𝟙 X))ᴴ = mat (𝟙 X)
  rw [← mat_adj, (famDagger F).adjoint_id]

theorem cfc_corner {X : Fam F} {a : Matrix X.obj.X.Idx X.obj.X.Idx ℂ} (ha : a ∈ corner X) (f : ℝ → ℝ)
    (hf : f 0 = 0) : cfc f a ∈ corner X :=
  cfc_mem (corner X) (fun _ hx _ hy => corner_mul hx hy) ha f hf

/-- **Densities**: every functional on the endomorphisms is `W ↦ tr(L W)` for an endomorphism `L`. -/
theorem density (X : Fam F) (φ : (X ⟶ X) →ₗ[ℂ] ℂ) : ∃ Lc : X ⟶ X, ∀ W, φ W = (mat Lc * mat W).trace := by
  have := fam_finiteDimensional F X X
  let T : (X ⟶ X) →ₗ[ℂ] Module.Dual ℂ (X ⟶ X) := LinearMap.mk₂ ℂ (fun Lc W => (mat Lc * mat W).trace)
    (fun a b c => by rw [mat_add, Matrix.add_mul, Matrix.trace_add])
    (fun z a c => by rw [mat_smul, Matrix.smul_mul, Matrix.trace_smul])
    (fun a b c => by rw [mat_add, Matrix.mul_add, Matrix.trace_add])
    (fun z a c => by rw [mat_smul, Matrix.mul_smul, Matrix.trace_smul])
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro Lc h
    have h' := LinearMap.congr_fun h ((famDagger F).adjoint Lc)
    change (mat Lc * (mat Lc)ᴴ).trace = 0 at h'
    apply mat_injective
    rw [Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp h']
    rfl
  have hsurj : Function.Surjective T :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm).1 hinj
  obtain ⟨Lc, hL⟩ := hsurj φ
  exact ⟨Lc, fun W => (LinearMap.congr_fun hL W).symm⟩

/-- **The density of a faithful positive functional** is self-adjoint with nonnegative spectrum and support `p`. -/
theorem density_pos (X : Fam F) (φ : (X ⟶ X) →ₗ[ℂ] ℂ)
    (herm : ∀ W, φ ((famDagger F).adjoint W) = star (φ W))
    (faith : ∀ V : X ⟶ X, (φ (V ≫ (famDagger F).adjoint V)).re ≤ 0 → V = 0) :
    ∃ Lm ∈ corner X, IsSelfAdjoint Lm ∧ (∀ x ∈ spectrum ℝ Lm, 0 ≤ x) ∧
      cfc (fun x : ℝ => x * x⁻¹) Lm = mat (𝟙 X) ∧ ∀ W, φ W = (Lm * mat W).trace := by
  obtain ⟨Lc, hL⟩ := density X φ
  set Lm := mat Lc
  have hLS : Lm ∈ corner X := mat_mem X Lc
  -- self-adjoint
  have hsa : IsSelfAdjoint Lm := by
    have hD : ∀ W : X ⟶ X, ((Lm - Lmᴴ) * mat W).trace = 0 := by
      intro W
      have e1 : (Lmᴴ * mat W).trace = star (φ ((famDagger F).adjoint W)) := by
        rw [hL, mat_adj, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.trace_mul_comm]
      rw [Matrix.sub_mul, Matrix.trace_sub, e1, herm, star_star, hL, sub_self]
    obtain ⟨Dc, hDc⟩ := mem_corner.1 <| corner_star (Submodule.sub_mem _ hLS (corner_star hLS))
    have h0 := hD Dc
    rw [hDc, Matrix.trace_mul_conjTranspose_self_eq_zero_iff] at h0
    exact (sub_eq_zero.mp h0).symm
  -- nonnegative spectrum
  have hspec : ∀ x ∈ spectrum ℝ Lm, 0 ≤ x := by
    set N := cfc (fun x : ℝ => max (-x) 0) Lm
    obtain ⟨Nc, hNc⟩ := mem_corner.1 <| cfc_corner hLS (fun x : ℝ => max (-x) 0) (by simp)
    have hNsa : Nᴴ = N := cfc_predicate (fun x : ℝ => max (-x) 0) Lm
    have e : Lm * (Nᴴ * N) = -cfc (fun x : ℝ => max (-x) 0 ^ 3) Lm := by
      have e0 : Lm * (Nᴴ * N) = cfc (fun x : ℝ => x) Lm * (cfc (fun x : ℝ => max (-x) 0) Lm *
          cfc (fun x : ℝ => max (-x) 0) Lm) := by rw [hNsa, cfc_id' ℝ Lm hsa]
      rw [e0, ← cfc_mul _ _ Lm (cont _ _) (cont _ _), ← cfc_mul _ _ Lm (cont _ _) (cont _ _), ← cfc_neg]
      refine cfc_congr fun x _ => ?_
      rcases le_total 0 x with h | h
      · simp [max_eq_right (neg_nonpos.mpr h)]
      · rw [max_eq_left (neg_nonneg.mpr h)]; ring
    have hpos : 0 ≤ (cfc (fun x : ℝ => max (-x) 0 ^ 3) Lm).trace :=
      (Matrix.nonneg_iff_posSemidef.mp (cfc_nonneg fun x _ => by positivity)).trace_nonneg
    have hre : (φ (Nc ≫ (famDagger F).adjoint Nc)).re ≤ 0 := by
      rw [hL, mat_comp, mat_adj, hNc, e, Matrix.trace_neg, Complex.neg_re]
      linarith [(Complex.nonneg_iff.mp hpos).1]
    have hN0 : N = 0 := by show cfc (fun x : ℝ => max (-x) 0) Lm = 0; rw [← hNc, faith Nc hre]; rfl
    intro x hx
    have := eqOn_of_cfc_eq_cfc (hN0.trans (cfc_zero ℝ Lm).symm) (cont _ _) (cont _ _) hsa hx
    simp only [Pi.zero_apply] at this
    linarith [le_max_left (-x) 0]
  -- support
  have hsupp : cfc (fun x : ℝ => x * x⁻¹) Lm = mat (𝟙 X) := by
    set e := mat (𝟙 X) - cfc (fun x : ℝ => x * x⁻¹) Lm
    have heS : e ∈ corner X := Submodule.sub_mem _ (mat_mem X (𝟙 X)) (cfc_corner hLS _ (by simp))
    obtain ⟨Ec, hEc⟩ := mem_corner.1 heS
    have hesa : eᴴ = e := by
      change star e = e
      rw [star_sub, (p_sa X).star_eq, (cfc_predicate (fun x : ℝ => x * x⁻¹) Lm).star_eq]
    have hLe : e * Lm = 0 := by
      rw [Matrix.sub_mul, p_mul hLS, cfc_mul_id hsa hspec _ (fun x : ℝ => x) (fun x _ => by
        by_cases hx : x = 0
        · simp [hx]
        · field_simp), cfc_id' ℝ Lm hsa, sub_self]
    have hre : (φ (Ec ≫ (famDagger F).adjoint Ec)).re ≤ 0 := by
      rw [hL, mat_comp, mat_adj, hEc, hesa, Matrix.trace_mul_comm, mul_assoc, hLe, mul_zero, Matrix.trace_zero,
        Complex.zero_re]
    have h0 : e = 0 := by rw [← hEc, faith Ec hre]; rfl
    exact (sub_eq_zero.mp h0).symm
  exact ⟨Lm, hLS, hsa, hspec, hsupp, hL⟩

/-- A scalar of the formal setting is determined by the trace. -/
theorem scalar_ext {x y : 𝟙_ (Fam F) ⟶ 𝟙_ (Fam F)}
    (h : (famRows F (𝟙_ (Fam F))).functional x = (famRows F (𝟙_ (Fam F))).functional y) : x = y := by
  set τ := famRows F (𝟙_ (Fam F))
  obtain ⟨c, rfl⟩ := (fam_unit_scalarSimple F).scalar x
  obtain ⟨c', rfl⟩ := (fam_unit_scalarSimple F).scalar y
  have h1 : τ.functional (𝟙 (𝟙_ (Fam F))) ≠ 0 := by
    intro h0
    apply (fam_unit_scalarSimple F).id_ne_zero
    apply τ.faithful
    rw [(famDagger F).adjoint_id, Category.comp_id, h0]
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h
  rw [mul_right_cancel₀ h1 h]

theorem sqrt_inv_mul {x : ℝ} (hx : 0 ≤ x) : (Real.sqrt x)⁻¹ * Real.sqrt x = x * x⁻¹ := by
  rcases hx.eq_or_lt with h | h
  · simp [← h]
  · rw [inv_mul_cancel₀ (Real.sqrt_pos.mpr h).ne', mul_inv_cancel₀ h.ne']

end Family

end Root

section Family

open Idempotents SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair
open scoped Matrix MatrixOrder ComplexOrder

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

open Root

/-- **Spherical conjugate pairs exist** for every object of the formal setting of Lemma 43.6 that has a
conjugate pair: the geometric mean normalisation of the pair is spherical. -/
theorem exists_spherical {L : Type} (F : Alphabet L) (X : Fam F) (P : ConjugatePair (famDagger F) X) :
    ∃ Q : ConjugatePair (famDagger F) X, Sph.Spherical Q := by
  have : ∀ A B : Fam F, FiniteDimensional ℂ (A ⟶ B) := fam_finiteDimensional F
  set τ := famRows F (𝟙_ (Fam F))
  set pm := mat (𝟙 X)
  -- the two functionals
  obtain ⟨Lm, hLS, hLsa, hLs, hLsupp, hL⟩ := density_pos X (τ.functional ∘ₗ Sph.lfunL P)
    (fun W => by
      change τ.functional (Sph.lfun P _) = star (τ.functional (Sph.lfun P W))
      rw [Sph.lfun_adj, τ.hermitian])
    (fun V hV => Sph.eq_zero_of_s P (Sph.state_zero τ _ (by
      change (τ.functional (Sph.lfun P _)).re ≤ 0 at hV
      rwa [Sph.lfun_self] at hV)))
  obtain ⟨Rm, hRS, hRsa, hRs, hRsupp, hR⟩ := density_pos X (τ.functional ∘ₗ Sph.rfunL P)
    (fun W => by
      change τ.functional (Sph.rfun P _) = star (τ.functional (Sph.rfun P W))
      rw [Sph.rfun_adj, τ.hermitian])
    (fun V hV => Sph.eq_zero_of_r P (Sph.state_zero τ _ (by
      change (τ.functional (Sph.rfun P _)).re ≤ 0 at hV
      rwa [Sph.rfun_self] at hV)))
  -- the square roots of `L`
  set ℓ := cfc Real.sqrt Lm
  set ℓi := cfc (fun x : ℝ => (Real.sqrt x)⁻¹) Lm
  set Ri := cfc (fun x : ℝ => x⁻¹) Rm
  have hℓS : ℓ ∈ corner X := cfc_corner hLS _ (by simp)
  have hℓiS : ℓi ∈ corner X := cfc_corner hLS _ (by simp)
  have hRiS : Ri ∈ corner X := cfc_corner hRS _ (by simp)
  have hℓsa : IsSelfAdjoint ℓ := cfc_predicate _ Lm
  have hℓisa : IsSelfAdjoint ℓi := cfc_predicate _ Lm
  have hℓℓi : ℓ * ℓi = pm := by
    rw [cfc_mul_pos hLs _ _ (fun x : ℝ => x * x⁻¹) (fun x hx => by rw [mul_comm]; exact sqrt_inv_mul hx), hLsupp]
  have hℓiℓ : ℓi * ℓ = pm := by
    rw [cfc_mul_pos hLs _ _ (fun x : ℝ => x * x⁻¹) (fun x hx => sqrt_inv_mul hx), hLsupp]
  have hℓiLℓi : ℓi * Lm * ℓi = pm := by
    rw [cfc_mul_id hLsa hLs _ (fun x : ℝ => (Real.sqrt x)⁻¹ * x) (fun _ _ => rfl),
      cfc_mul_pos hLs _ _ (fun x : ℝ => x * x⁻¹) (fun x hx => by
        rcases hx.eq_or_lt with h | h
        · simp [← h]
        · have := Real.mul_self_sqrt hx
          field_simp
          linarith), hLsupp]
  have hRRi : Rm * Ri = pm := by
    rw [cfc_id_mul hRsa hRs _ (fun x : ℝ => x * x⁻¹) (fun _ _ => rfl), hRsupp]
  -- `K = L^{1/2} R L^{1/2}`
  have hKS : ℓ * Rm * ℓ ∈ corner X := corner_mul (corner_mul hℓS hRS) hℓS
  have hKnn : 0 ≤ ℓ * Rm * ℓ := by
    have hR0 : 0 ≤ Rm := by
      have h := cfc_nonneg (a := Rm) (f := fun x : ℝ => x) fun x hx => hRs x hx
      rwa [cfc_id' ℝ Rm hRsa] at h
    have h := star_left_conjugate_nonneg hR0 ℓ
    rwa [hℓsa.star_eq] at h
  have hKsa : IsSelfAdjoint (ℓ * Rm * ℓ) := IsSelfAdjoint.of_nonneg hKnn
  have hKs : ∀ x ∈ spectrum ℝ (ℓ * Rm * ℓ), 0 ≤ x := fun x hx => spectrum_nonneg_of_nonneg hKnn hx
  have hKinv : ℓ * Rm * ℓ * (ℓi * Ri * ℓi) = pm := by
    rw [show ℓ * Rm * ℓ * (ℓi * Ri * ℓi) = ℓ * (Rm * ((ℓ * ℓi) * (Ri * ℓi))) by simp only [mul_assoc], hℓℓi,
      p_mul (corner_mul hRiS hℓiS), ← mul_assoc Rm, hRRi, p_mul hℓiS, hℓℓi]
  have hKsupp : cfc (fun x : ℝ => x * x⁻¹) (ℓ * Rm * ℓ) = pm := by
    have heK : cfc (fun x : ℝ => x * x⁻¹) (ℓ * Rm * ℓ) * (ℓ * Rm * ℓ) = ℓ * Rm * ℓ := by
      rw [cfc_mul_id hKsa hKs _ (fun x : ℝ => x) (fun x _ => by
        by_cases hx : x = 0
        · simp [hx]
        · field_simp), cfc_id' ℝ _ hKsa]
    calc cfc (fun x : ℝ => x * x⁻¹) (ℓ * Rm * ℓ) = cfc (fun x : ℝ => x * x⁻¹) (ℓ * Rm * ℓ) * pm :=
          (mul_p (cfc_corner hKS _ (by simp))).symm
      _ = cfc (fun x : ℝ => x * x⁻¹) (ℓ * Rm * ℓ) * (ℓ * Rm * ℓ) * (ℓi * Ri * ℓi) := by
        rw [mul_assoc _ (ℓ * Rm * ℓ), hKinv]
      _ = pm := by rw [heK, hKinv]
  -- `M = K^{1/4}`
  set M := cfc (fun x : ℝ => Real.sqrt (Real.sqrt x)) (ℓ * Rm * ℓ)
  set Mi := cfc (fun x : ℝ => (Real.sqrt (Real.sqrt x))⁻¹) (ℓ * Rm * ℓ)
  have hMS : M ∈ corner X := cfc_corner hKS _ (by simp)
  have hMiS : Mi ∈ corner X := cfc_corner hKS _ (by simp)
  have hMsa : IsSelfAdjoint M := cfc_predicate _ _
  have hMisa : IsSelfAdjoint Mi := cfc_predicate _ _
  have q1 : ∀ x : ℝ, 0 ≤ x → Real.sqrt (Real.sqrt x) * (Real.sqrt (Real.sqrt x))⁻¹ = x * x⁻¹ := by
    intro x hx
    rcases hx.eq_or_lt with h | h
    · simp [← h]
    · rw [mul_inv_cancel₀ (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr h)).ne', mul_inv_cancel₀ h.ne']
  have hMMi : M * Mi = pm := by rw [cfc_mul_pos hKs _ _ _ q1, hKsupp]
  have hMiM : Mi * M = pm := by
    rw [cfc_mul_pos hKs _ _ (fun x : ℝ => x * x⁻¹) (fun x hx => by rw [mul_comm]; exact q1 x hx), hKsupp]
  have hMM : M * M = cfc Real.sqrt (ℓ * Rm * ℓ) :=
    cfc_mul_pos hKs _ _ _ fun x _ => Real.mul_self_sqrt (Real.sqrt_nonneg x)
  have hMiKMi : Mi * (ℓ * Rm * ℓ) * Mi = cfc Real.sqrt (ℓ * Rm * ℓ) := by
    rw [cfc_mul_id hKsa hKs _ (fun x : ℝ => (Real.sqrt (Real.sqrt x))⁻¹ * x) (fun _ _ => rfl)]
    refine cfc_mul_pos hKs _ _ _ fun x hx => ?_
    rcases hx.eq_or_lt with h | h
    · simp [← h]
    · have ht : 0 < Real.sqrt (Real.sqrt x) := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr h)
      have h1 : Real.sqrt (Real.sqrt x) * Real.sqrt (Real.sqrt x) = Real.sqrt x :=
        Real.mul_self_sqrt (Real.sqrt_nonneg x)
      have h2 : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx
      calc (Real.sqrt (Real.sqrt x))⁻¹ * x * (Real.sqrt (Real.sqrt x))⁻¹ =
            (Real.sqrt (Real.sqrt x))⁻¹ * ((Real.sqrt (Real.sqrt x) * Real.sqrt (Real.sqrt x)) *
              (Real.sqrt (Real.sqrt x) * Real.sqrt (Real.sqrt x))) * (Real.sqrt (Real.sqrt x))⁻¹ := by
            rw [h1, h2]
        _ = Real.sqrt (Real.sqrt x) * Real.sqrt (Real.sqrt x) := by field_simp
        _ = Real.sqrt x := h1
  -- the twist `A = K^{1/4} L^{-1/2}` with inverse `B = L^{1/2} K^{-1/4}`
  obtain ⟨Ac, hAc⟩ := mem_corner.1 (corner_mul hMS hℓiS)
  obtain ⟨Bc, hBc⟩ := mem_corner.1 (corner_mul hℓS hMiS)
  have hAB : Ac ≫ Bc = 𝟙 X := mat_injective (by
    rw [mat_comp, hAc, hBc, show ℓ * Mi * (M * ℓi) = ℓ * ((Mi * M) * ℓi) by simp only [mul_assoc], hMiM,
      p_mul hℓiS, hℓℓi])
  have hBA : Bc ≫ Ac = 𝟙 X := mat_injective (by
    rw [mat_comp, hAc, hBc, show M * ℓi * (ℓ * Mi) = M * ((ℓi * ℓ) * Mi) by simp only [mul_assoc], hℓiℓ,
      p_mul hMiS, hMMi])
  refine ⟨Sph.twist P Ac Bc hAB hBA, fun W => ?_⟩
  rw [Sph.lfun_twist, Sph.rfun_twist]
  refine scalar_ext ((hL _).trans (Eq.trans ?_ (hR _).symm))
  rw [mat_comp, mat_comp, mat_adj, mat_comp, mat_comp, mat_adj, hAc, hBc, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, show ℓiᴴ = ℓi from hℓisa, show Mᴴ = M from hMsa, show ℓᴴ = ℓ from hℓsa,
    show Miᴴ = Mi from hMisa]
  set Wm := mat W
  rw [show Lm * (ℓi * M * Wm * (M * ℓi)) = (Lm * ℓi * M * Wm * M) * ℓi by simp only [mul_assoc],
    Matrix.trace_mul_comm (Lm * ℓi * M * Wm * M) ℓi, show ℓi * (Lm * ℓi * M * Wm * M) = (ℓi * Lm * ℓi * M * Wm) * M by simp only [mul_assoc],
    Matrix.trace_mul_comm (ℓi * Lm * ℓi * M * Wm) M, hℓiLℓi, show M * (pm * M * Wm) = (M * (pm * M)) * Wm by simp only [mul_assoc],
    p_mul hMS, hMM]
  rw [show Rm * (ℓ * Mi * Wm * (Mi * ℓ)) = (Rm * ℓ * Mi * Wm * Mi) * ℓ by simp only [mul_assoc],
    Matrix.trace_mul_comm (Rm * ℓ * Mi * Wm * Mi) ℓ, show ℓ * (Rm * ℓ * Mi * Wm * Mi) = (ℓ * Rm * ℓ * Mi * Wm) * Mi by simp only [mul_assoc],
    Matrix.trace_mul_comm (ℓ * Rm * ℓ * Mi * Wm) Mi, show Mi * (ℓ * Rm * ℓ * Mi * Wm) = (Mi * (ℓ * Rm * ℓ) * Mi) * Wm by
      simp only [mul_assoc], hMiKMi]

end Family

end SymPlGH.Paper.OddMoment
