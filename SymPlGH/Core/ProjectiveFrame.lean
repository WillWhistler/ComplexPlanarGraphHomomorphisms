module

public import Mathlib

/-!
# Projective frames of multiplicative operator sets

The span of one vector is its projective ray, with the zero vector represented
by the bottom submodule. Finiteness of the rays of a submonoid forces each
invertible member to have a positive power proportional to the identity.
The result uses only multiplicative closure; no linear combination is treated
as an actual operator.
-/

@[expose] public section

namespace SymPlGH

universe u v w

variable (F : Type u) [Field F]

/-- A ray, with `⊥` as the zero marker. -/
def projectiveRay {V : Type v} [AddCommGroup V] [Module F V]
    (x : V) : Submodule F V := F ∙ x

/-- The projective ray of zero is the zero subspace. -/
@[simp] theorem projectiveRay_zero {V : Type v} [AddCommGroup V]
    [Module F V] : projectiveRay F (0 : V) = ⊥ := by
  simp [projectiveRay]

/-- The projective ray of a vector is zero exactly when the vector is zero. -/
theorem projectiveRay_eq_bot_iff {V : Type v} [AddCommGroup V]
    [Module F V] (x : V) :
    projectiveRay F x = ⊥ ↔ x = 0 := by
  exact Submodule.span_singleton_eq_bot

/-- Two vectors have the same projective ray exactly when one is a unit multiple of the other. -/
theorem projectiveRay_eq_iff {V : Type v} [AddCommGroup V]
    [Module F V] (x y : V) :
    projectiveRay F x = projectiveRay F y ↔
      ∃ c : Fˣ, c • x = y := by
  exact Submodule.span_singleton_eq_span_singleton

/-- Multiplication by a nonzero scalar preserves the ray, including the
zero vector. -/
theorem projectiveRay_smul_nonzero {V : Type v}
    [AddCommGroup V] [Module F V]
    (scalar : F) (hscalar : scalar ≠ 0) (vector : V) :
    projectiveRay F (scalar • vector) = projectiveRay F vector := by
  apply (projectiveRay_eq_iff F (scalar • vector) vector).2
  refine ⟨Units.mk0 scalar⁻¹ (inv_ne_zero hscalar), ?_⟩
  simp [Units.smul_def, smul_smul, hscalar]

/-- Scalar multiples of one vector have at most two projective rays:
its nonzero ray and the zero marker. -/
theorem finite_projectiveRay_scalarLine {V : Type v}
    [AddCommGroup V] [Module F V] (vector : V) :
    (projectiveRay F ''
      Set.range (fun scalar : F => scalar • vector)).Finite := by
  apply (Set.toFinite
    ({⊥, projectiveRay F vector} : Set (Submodule F V))).subset
  intro ray hray
  obtain ⟨_, ⟨scalar, rfl⟩, rfl⟩ := hray
  by_cases hscalar : scalar = 0
  · simp [hscalar]
  · simp [projectiveRay_smul_nonzero F scalar hscalar vector]

/-- Every linear map sends a ray to the ray of the image, including zero. -/
theorem projectiveRay_map {V : Type v} {W : Type w}
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    (linear : V →ₗ[F] W) (x : V) :
    (projectiveRay F x).map linear = projectiveRay F (linear x) := by
  simp [projectiveRay, Submodule.map_span]

/-- A fixed linear projection of finitely many rays has finitely many rays.
The zero image is represented by the bottom submodule. -/
theorem finite_projectiveRay_image {V : Type v} {W : Type w}
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    (linear : V →ₗ[F] W) (S : Set V)
    (hfinite : (projectiveRay F '' S).Finite) :
    (projectiveRay F '' (linear '' S)).Finite := by
  have himage : projectiveRay F '' (linear '' S) =
      (fun ray => ray.map linear) '' (projectiveRay F '' S) := by
    rw [Set.image_image, Set.image_image]
    congr 1
    funext x
    exact (projectiveRay_map F linear x).symm
  rw [himage]
  exact hfinite.image _

/-- An injective linear map also reflects finiteness of rays. This
uses injectivity of the induced map on one-dimensional submodules,
including the zero ray. -/
theorem finite_projectiveRay_of_injective_linear_image
    {V : Type v} {W : Type w}
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    (linear : V →ₗ[F] W) (hinjective : Function.Injective linear)
    (S : Set V)
    (hfinite : (projectiveRay F '' (linear '' S)).Finite) :
    (projectiveRay F '' S).Finite := by
  have himage :
      (fun ray : Submodule F V => ray.map linear) ''
          (projectiveRay F '' S) =
        projectiveRay F '' (linear '' S) := by
    rw [Set.image_image, Set.image_image]
    congr 1
    funext x
    exact projectiveRay_map F linear x
  apply Set.Finite.of_finite_image
    (f := fun ray : Submodule F V => ray.map linear)
    (by rw [himage]; exact hfinite)
  intro first _ second _ hequal
  exact (Submodule.map_injective_of_injective hinjective) hequal

end SymPlGH

namespace Submonoid

universe u v

variable (F : Type u) [Field F]
variable {A : Type v} [Ring A] [Algebra F A]

/-- Rays of the *members* of a multiplicatively closed operator set. -/
def projectiveFrame (S : Submonoid A) : Set (Submodule F A) :=
  SymPlGH.projectiveRay F '' (S : Set A)

/-- A finite projective frame forces two distinct powers of any member
to lie on the same ray. Invertibility is not needed here. -/
theorem exists_projective_power_collision (S : Submonoid A)
    (hfinite : (S.projectiveFrame F).Finite)
    {x : A} (hx : x ∈ S) :
    ∃ i j : ℕ, i < j ∧
      SymPlGH.projectiveRay F (x ^ i) =
        SymPlGH.projectiveRay F (x ^ j) := by
  let f : ℕ → {r : Submodule F A // r ∈ S.projectiveFrame F} :=
    fun n => ⟨SymPlGH.projectiveRay F (x ^ n),
      ⟨x ^ n, S.pow_mem hx n, rfl⟩⟩
  letI : Finite {r : Submodule F A // r ∈ S.projectiveFrame F} :=
    hfinite.to_subtype
  obtain ⟨m, n, hmn, heq⟩ := Finite.exists_ne_map_eq_of_infinite f
  rcases lt_or_gt_of_ne hmn with h | h
  · exact ⟨m, n, h, congrArg Subtype.val heq⟩
  · exact ⟨n, m, h, congrArg Subtype.val heq.symm⟩

/-- Pigeonhole on projective powers, followed by cancellation of an
invertible operator. The scalar is a field unit even if the ambient ring
is the zero ring. -/
theorem exists_projective_torsion (S : Submonoid A)
    (hfinite : (S.projectiveFrame F).Finite)
    {x : A} (hx : x ∈ S) (hu : IsUnit x) :
    ∃ n : ℕ, 0 < n ∧ ∃ c : Fˣ, x ^ n = (c : F) • (1 : A) := by
  obtain ⟨m, n, hmn, hray⟩ :=
    S.exists_projective_power_collision F hfinite hx
  have hstep {i j : ℕ} (hij : i < j)
      (hray : SymPlGH.projectiveRay F (x ^ i) =
        SymPlGH.projectiveRay F (x ^ j)) :
      ∃ k : ℕ, 0 < k ∧ ∃ c : Fˣ,
        x ^ k = (c : F) • (1 : A) := by
    obtain ⟨c, hc⟩ :=
      (SymPlGH.projectiveRay_eq_iff F (x ^ i) (x ^ j)).mp hray
    have hc' : (c : F) • x ^ i = x ^ j := by
      simpa only [Units.smul_def] using hc
    have hscalar : x ^ i * ((c : F) • (1 : A)) = (c : F) • x ^ i := by
      simpa only [Algebra.smul_def, mul_one] using
        (Algebra.commutes (c : F) (x ^ i)).symm
    have hpow : x ^ j = x ^ i * x ^ (j - i) := by
      have hj : j = i + (j - i) := by omega
      calc
        x ^ j = x ^ (i + (j - i)) := congrArg (x ^ ·) hj
        _ = x ^ i * x ^ (j - i) := pow_add x i (j - i)
    have hmul : x ^ i * ((c : F) • (1 : A)) =
        x ^ i * x ^ (j - i) := by
      rw [hscalar, hc', hpow]
    have hcancel : (c : F) • (1 : A) = x ^ (j - i) :=
      (hu.pow i).mul_left_cancel hmul
    exact ⟨j - i, by omega, c, hcancel.symm⟩
  exact hstep hmn hray

end Submonoid
