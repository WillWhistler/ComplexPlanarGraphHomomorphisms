module

public import SymPlGH.Paper.OrderEightFamily.Invariance

/-!
# Group type under a scalar and a renumbering of the colours

Group type (as defined in `Defs`) is unchanged by a nonzero scalar and by a renumbering of the
colours: the scalar enters the constant `c`, and the renumbering is composed with the map to the
twin classes and with the phases, which leaves every moment unchanged.
-/

@[expose] public section

namespace SymPlGH.Paper.OrderEightFamily

open SymPlGH.Paper.QuadraticPhase

theorem IsOfGroupType.smul {C : Type} [Fintype C] {M : Matrix C C ℂ} (h : IsOfGroupType M)
    (s : ℂ) : IsOfGroupType (s • M) := by
  obtain ⟨Γ, i1, i2, a, φ, N, β, c, ha, hN, hφ, hβ, hs, hh, hq, hM⟩ := h
  exact ⟨Γ, i1, i2, a, φ, N, β, s * c, ha, hN, hφ, hβ, hs, hh, hq,
    fun y z => by simp only [Matrix.smul_apply, smul_eq_mul, hM]; ring⟩

open scoped Classical in
theorem twinMoment_comp {Γ C D : Type} [Fintype C] [Fintype D] (σ : D ≃ C) (a : C → Γ)
    (φ : C → ℂ) (d : ℕ) : twinMoment (a ∘ σ) (φ ∘ σ) d = twinMoment a φ d := by
  funext γ
  simp only [twinMoment, Function.comp_apply]
  exact Finset.sum_equiv σ (by simp) (fun _ _ => rfl)

theorem IsOfGroupType.submatrix {C D : Type} [Fintype C] [Fintype D] {M : Matrix C C ℂ}
    (h : IsOfGroupType M) (σ : D ≃ C) : IsOfGroupType (M.submatrix σ σ) := by
  obtain ⟨Γ, i1, i2, a, φ, N, β, c, ha, hN, hφ, hβ, hs, hh, hq, hM⟩ := h
  refine ⟨Γ, i1, i2, a ∘ σ, φ ∘ σ, N, β, c, ha.comp σ.surjective, hN, fun y => hφ _, hβ, hs, hh,
    fun d => ?_, fun y z => by simp [hM]⟩
  rw [twinMoment_comp]; exact hq d

open scoped ComplexConjugate

theorem isQuadraticPhase_conj {A : Type} [AddCommGroup A] {K : AddSubgroup A} {a₀ : A} {z : A → ℂ}
    (h : IsQuadraticPhase K a₀ z) : IsQuadraticPhase K a₀ fun a => conj (z a) := by
  refine ⟨fun u hu => by rw [Complex.norm_conj]; exact h.norm_one u hu, fun c hc u hu v hv => ?_⟩
  have := h.base c hc u hu v hv
  simp only [secondDiff] at this ⊢
  simp only [← map_mul, ← map_div₀, this]

theorem isQuadraticMark_conj {A : Type} [AddCommGroup A] {m : A → ℂ} (h : IsQuadraticMark m) :
    IsQuadraticMark fun a => conj (m a) := by
  rcases h with h | ⟨K, a₀, c, z, hc, hz, hon, hoff⟩
  · left; funext a; simp [h]
  · right
    refine ⟨K, a₀, conj c, fun a => conj (z a), by simpa using hc, isQuadraticPhase_conj hz,
      fun u hu => by simp only [hon u hu, map_mul], fun a ha => by simp only [hoff a ha, map_zero]⟩

open scoped Classical in
theorem twinMoment_conj {Γ C : Type} [Fintype C] (a : C → Γ) (φ : C → ℂ) (d : ℕ) :
    twinMoment a (fun y => conj (φ y)) d = fun γ => conj (twinMoment a φ d γ) := by
  funext γ
  simp [twinMoment, map_sum, map_pow]

/-- Group type is unchanged by complex conjugation. -/
theorem IsOfGroupType.conj {C : Type} [Fintype C] {M : Matrix C C ℂ} (h : IsOfGroupType M) :
    IsOfGroupType (M.map (starRingEnd ℂ)) := by
  obtain ⟨Γ, i1, i2, a, φ, N, β, c, ha, hN, hφ, hβ, hs, hh, hq, hM⟩ := h
  refine ⟨Γ, i1, i2, a, fun y => conj (φ y), N, fun u v => conj (β u v), conj c, ha, hN,
    fun y => by rw [← map_pow, hφ, map_one], ?_, fun u v => by simp only [hs u v], ?_, fun d => ?_,
    fun y z => by simp [hM]⟩
  · exact ⟨fun u v => by rw [Complex.norm_conj]; exact hβ.norm_one u v,
      fun u u' v => by rw [hβ.add_left, map_mul], fun u v v' => by rw [hβ.add_right, map_mul]⟩
  · intro u v
    have := congrArg conj (hh u v)
    simp only [map_sum, map_mul, Complex.conj_conj] at this
    simp only [Complex.conj_conj, this]; split_ifs <;> simp
  · rw [twinMoment_conj]; exact isQuadraticMark_conj (hq d)

/-- Group type is unchanged by the equivalence. -/
theorem EquivalentHere.isOfGroupType {C D : Type} [Fintype C] [Fintype D] {M : Matrix C C ℂ}
    {N : Matrix D D ℂ} (h : EquivalentHere M N) (hN : IsOfGroupType N) : IsOfGroupType M := by
  obtain ⟨σ, s, c, hs, hM⟩ := h
  have hM' : M = s • ((if c then N.map (starRingEnd ℂ) else N).submatrix σ σ) := by
    ext x y; rw [hM]; cases c <;> simp [twist]
  rw [hM']
  refine IsOfGroupType.smul (IsOfGroupType.submatrix ?_ σ) s
  cases c
  · exact hN
  · exact hN.conj

end SymPlGH.Paper.OrderEightFamily
