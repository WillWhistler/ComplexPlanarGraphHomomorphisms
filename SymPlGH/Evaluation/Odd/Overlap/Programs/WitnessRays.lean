module

public import SymPlGH.Evaluation.Frames.Projections
public import SymPlGH.Core.ProjectiveFrame

/-!
# Rays of powers of a table

See Section 15.

`finitePowerRays_of_family`: a table whose positive powers are, up to nonzero scalars, members of a
set of functions with finitely many rays has finitely many rays of powers of its diagonal operator;
`rays_comp_finite`: precomposition keeps finitely many rays.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Resolved

open Matrix
open scoped BigOperators

/-! ### Rays of powers -/

/-- Finiteness of the rays of a set of functions passes to their precompositions. -/
theorem rays_comp_finite {E : Type} [Field E] {A B : Type} (φ : B → A) (F : Set (A → E))
    (h : (SymPlGH.projectiveRay E '' F).Finite) :
    (SymPlGH.projectiveRay E '' ((fun f => f ∘ φ) '' F)).Finite := by
  let lin : (A → E) →ₗ[E] (B → E) := LinearMap.funLeft E E φ
  refine (h.image (Submodule.map lin)).subset ?_
  rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩
  refine ⟨SymPlGH.projectiveRay E f, ⟨f, hf, rfl⟩, ?_⟩
  simp only [SymPlGH.projectiveRay, Submodule.map_span, Set.image_singleton]
  rfl

/-- Equal projective rays stay equal after embedding the field in the complex numbers. -/
theorem ray_emb_congr {E : Type} [Field E] (emb : E →+* ℂ) {Z : Type} {g g' : Z → E}
    (h : SymPlGH.projectiveRay E g = SymPlGH.projectiveRay E g') :
    SymPlGH.projectiveRay ℂ (fun z => emb (g z)) = SymPlGH.projectiveRay ℂ (fun z => emb (g' z)) := by
  obtain ⟨u, hu⟩ := (SymPlGH.projectiveRay_eq_iff E g g').mp h
  apply (SymPlGH.projectiveRay_eq_iff ℂ _ _).mpr
  refine ⟨Units.map emb.toMonoidHom u, ?_⟩
  funext z
  rw [← hu]
  simp [Units.smul_def]

/-- **Finitely many rays of powers.** -/
theorem finitePowerRays_of_family {E : Type} [Field E] (emb : E →+* ℂ) {Z : Type} [Fintype Z]
    [DecidableEq Z] (G : Z → E) (F : Set (Z → E)) (hF : (SymPlGH.projectiveRay E '' F).Finite)
    (hpow : ∀ k : ℕ, ∃ c : E, c ≠ 0 ∧ (fun z => c * G z ^ (k + 1)) ∈ F) :
    Frames.FinitePowerRays (diagonal fun z => emb (G z)) := by
  classical
  let Φ : Submodule E (Z → E) → Submodule ℂ (Matrix Z Z ℂ) := fun R =>
    if h : ∃ g, SymPlGH.projectiveRay E g = R then
      Submodule.map (Matrix.diagonalLinearMap Z ℂ ℂ) (SymPlGH.projectiveRay ℂ fun z => emb (h.choose z))
    else ⊥
  have hΦ : ∀ g : Z → E, Φ (SymPlGH.projectiveRay E g) =
      Submodule.map (Matrix.diagonalLinearMap Z ℂ ℂ) (SymPlGH.projectiveRay ℂ fun z => emb (g z)) := by
    intro g
    have hex : ∃ g', SymPlGH.projectiveRay E g' = SymPlGH.projectiveRay E g := ⟨g, rfl⟩
    simp only [Φ, hex, ↓reduceDIte]
    rw [ray_emb_congr emb hex.choose_spec]
  unfold Frames.FinitePowerRays
  refine ((hF.image Φ)).subset ?_
  rintro _ ⟨k, rfl⟩
  obtain ⟨c, hc, hmem⟩ := hpow k
  refine ⟨SymPlGH.projectiveRay E (fun z => c * G z ^ (k + 1)), ⟨_, hmem, rfl⟩, ?_⟩
  rw [hΦ]
  have e1 : (fun z => emb (c * G z ^ (k + 1))) = emb c • fun z => emb (G z) ^ (k + 1) := by
    funext z; simp
  rw [e1, SymPlGH.projectiveRay_smul_nonzero ℂ _ ((map_ne_zero emb).mpr hc)]
  simp only [SymPlGH.projectiveRay, Submodule.map_span, Set.image_singleton]
  congr 1
  rw [Matrix.diagonal_pow]
  rfl

end Resolved

end SymPlGH.Evaluation.Odd.Overlap
