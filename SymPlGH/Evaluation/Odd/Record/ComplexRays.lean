module

public import SymPlGH.Core.ProjectiveFrame

/-!
# Proportionality read through an embedding into ℂ

Theorem 13.30 (the coefficients are read at a character). Two functions with values
in a field `𝕂`, embedded in `ℂ`, that are the readings of proportional vectors under a homogeneous reading map
are proportional (`RecordCodeLegs.projectiveRay_eq_of_complex`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

namespace RecordCodeLegs

variable {q : ℕ}

/-- Two functions read in `ℂ` by proportional vectors are proportional. -/
theorem projectiveRay_eq_of_complex {𝕂 : Type} [Field 𝕂] (ι : 𝕂 →+* ℂ) {V : Type} [AddCommGroup V] [Module ℂ V] [Module.IsTorsionFree ℂ V]
    {n : ℕ} (Φ : V → (Fin n → Fin q) → ℂ) (hΦ : ∀ (u : ℂ) (M : V), Φ (u • M) = u • Φ M)
    {F F' : (Fin n → Fin q) → 𝕂} {M M' : V}
    (hF : (fun t => ι (F t)) = Φ M) (hF' : (fun t => ι (F' t)) = Φ M')
    (hM : projectiveRay ℂ M = projectiveRay ℂ M') :
    projectiveRay 𝕂 F = projectiveRay 𝕂 F' := by
  obtain ⟨u, hu⟩ := (Submodule.span_singleton_eq_span_singleton).mp hM
  have key : ∀ t, ι (F' t) = (u : ℂ) * ι (F t) := by
    intro t
    have := congrFun hF' t
    rw [← hu, Units.smul_def, hΦ, ← hF] at this
    exact this
  by_cases h0 : F = 0
  · have h0' : F' = 0 := by
      funext t
      apply ι.injective
      rw [key t, h0]
      simp
    rw [h0, h0']
  · obtain ⟨t0, ht0⟩ : ∃ t, F t ≠ 0 := by
      by_contra hc
      push Not at hc
      exact h0 (funext hc)
    set k := F' t0 / F t0 with hk
    have hek : ι k = u := by
      rw [hk, map_div₀, key t0, mul_div_assoc, div_self, mul_one]
      exact fun e => ht0 (ι.injective (e.trans (map_zero _).symm))
    have hF'k : F' = k • F := by
      funext t
      apply ι.injective
      rw [key t, Pi.smul_apply, smul_eq_mul, map_mul, hek]
    have hk0 : k ≠ 0 := by
      intro e
      have : (u : ℂ) = 0 := by rw [← hek, e, map_zero]
      exact u.ne_zero this
    rw [hF'k]
    exact (Submodule.span_singleton_smul_eq (IsUnit.mk0 k hk0) F).symm

end RecordCodeLegs

end SymPlGH.Evaluation.Odd.Record
