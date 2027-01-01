module

public import SymPlGH.Paper.Section42ExactWitness

/-!
# The certified space between the powers and their complex conjugates

The span of the powers at the complex conjugate of an embedding contains the entrywise complex conjugates of the powers
at the embedding (`star_mem_powerSpan`). A space that lies in the span of the powers and contains the span of the
powers at the conjugate embedding is therefore the span of the powers (`eq_powerSpan_of_conj_le`): its dimension is at
least that of the span of the powers, entrywise conjugation being injective and conjugate-linear.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Decision.Even.Cert

open SymPlGH.Decision.Replica SymPlGH.Decision.Arithmetic SymPlGH.TwoSorted

variable {q entryPeriod : ℕ} {Pr : Presentation q q} {Rp : ResiduePalette Pr} {Dp : FramedProductData Pr Rp}
  {Cy : FramedCyclicPresentation Dp entryPeriod}

/-- **The conjugate of a power is a power at the conjugate embedding.** -/
theorem star_mem_powerSpan (hcop : ∀ i, (sortedLam i).Coprime Cy.tagPeriod) (e : Cy.field.K →+* ℂ)
    {T : Matrix (Fin 4 → Fin q) (Fin 4 → Fin q) ℂ} (hT : T ∈ powerSpan Cy e) :
    T.map star ∈ powerSpan Cy ((starRingEnd ℂ).comp e) := by
  induction hT using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f, hf, g, κ, hκ, hg, hx⟩ := hx
    refine Submodule.subset_span ⟨f, hf, fun z => cycConj Cy.tagPeriod (g z), star κ, star_ne_zero.2 hκ,
      fun z => ?_, ?_⟩
    · show (starRingEnd ℂ) (e (f z)) = star κ * ((cycConj Cy.tagPeriod (g z) : cycField Cy.tagPeriod) : ℂ)
      rw [hg z, map_mul, coe_cycConj Cy.tag_period_positive]
      rfl
    · funext w
      have h1 := congrFun hx w
      have h2 := congrArg star h1
      rw [star_mixedReplica Cy.tag_period_positive hcop] at h2
      exact h2
  | zero => simpa using Submodule.zero_mem _
  | add x y _ _ hx hy =>
    have e1 : (x + y).map star = x.map star + y.map star := by
      ext i j; simp
    rw [e1]
    exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    have e1 : (a • x).map star = star a • x.map star := by
      ext i j; simp [mul_comm]
    rw [e1]
    exact Submodule.smul_mem _ _ hx

/-- **A space between the powers at the conjugate embedding and the powers is the span of the powers.** -/
theorem eq_powerSpan_of_conj_le (hcop : ∀ i, (sortedLam i).Coprime Cy.tagPeriod) (e : Cy.field.K →+* ℂ)
    {V : Submodule ℂ (Matrix (Fin 4 → Fin q) (Fin 4 → Fin q) ℂ)} (hle : V ≤ powerSpan Cy e)
    (hge : powerSpan Cy ((starRingEnd ℂ).comp e) ≤ V) : V = powerSpan Cy e := by
  refine Submodule.eq_of_le_of_finrank_le hle ?_
  let j : powerSpan Cy e →+ V :=
    { toFun := fun T => ⟨T.1.map star, hge (star_mem_powerSpan hcop e T.2)⟩
      map_zero' := by ext; simp
      map_add' := fun x y => by ext; simp }
  have hj : Function.Injective j := by
    intro x y hxy
    have h := congrArg (fun T : V => (T : Matrix (Fin 4 → Fin q) (Fin 4 → Fin q) ℂ).map star) hxy
    apply Subtype.ext
    have hs : ∀ T : Matrix (Fin 4 → Fin q) (Fin 4 → Fin q) ℂ, (T.map star).map star = T := fun T => by
      ext i k; simp
    have h' : ((x : Matrix (Fin 4 → Fin q) (Fin 4 → Fin q) ℂ).map star).map star =
        ((y : Matrix (Fin 4 → Fin q) (Fin 4 → Fin q) ℂ).map star).map star := h
    rwa [hs, hs] at h'
  have hrank := rank_le_of_injective_injectiveₛ (starRingEnd ℂ) j (RingHom.injective _) hj
    (fun r T => by ext; simp [j, mul_comm])
  exact Module.finrank_le_finrank_of_rank_le_rank (by simpa using hrank) (Module.rank_lt_aleph0 ℂ V)
end SymPlGH.Decision.Even.Cert
