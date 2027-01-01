module

public import SymPlGH.Paper.Section14StepsChannelPhase
public import SymPlGH.Paper.Section14StepsRepresentation

/-!
# Channels: the conjugation `Φ(X) = W Ψ(X) W^*` with `W 𝟙 = 𝟙` (Section 14.6, Step 4)

* `exists_conj_fixOne` (the step `A conjugation' of the proof of Lemma 14.17): for a unital, trace-preserving
  map `Φ` in Kraus form that fixes `𝟙𝟙^*` and for which the powers of `Ψ = Φ^*Φ` lie on finitely many lines,
  there is a unitary `W` with `W 𝟙 = 𝟙` and `Φ(X) = W Ψ(X) W^*` for every matrix `X`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsChannel

open Matrix

variable {ι L : Type} [Fintype ι] [DecidableEq ι] [Fintype L] [DecidableEq L] (G : L → Matrix ι ι ℂ)

/-- **The conjugation of a channel**: `Φ(X) = W Ψ(X) W^*` with a unitary `W`, `W 𝟙 = 𝟙`. -/
theorem exists_conj_fixOne (tp : ∑ l, (G l)ᴴ * G l = 1) (unital : ∑ l, G l * (G l)ᴴ = 1)
    (finite : SymPlGH.Evaluation.Frames.FinitePowerRays (sopPsi G)) (hJ : kraus G ones = ones) :
    ∃ W : Matrix ι ι ℂ, W * Wᴴ = 1 ∧ W *ᵥ (fun _ => (1 : ℂ)) = (fun _ => 1) ∧
      ∀ X, kraus G X = W * psi G X * Wᴴ := by
  obtain ⟨W₀, hU, hW₀⟩ := SymPlGH.Paper.StepsRepresentation.unitary_implementation (rangeAlg G tp unital)
    (rangeHom G tp unital) (rangeHom_injective G tp unital) (rangeHom_trace G tp unital)
  have mem : ones ∈ rangeAlg G tp unital := psi_ones G tp unital finite hJ
  have hJ' : W₀ * ones * W₀ᴴ = ones := by
    have := hW₀ ⟨ones, mem⟩
    rw [← this]
    exact hJ
  obtain ⟨W, hWU, hW1, hWX⟩ := exists_unitary_fixOne hU hJ'
  refine ⟨W, hWU, hW1, kraus_eq_conj G tp unital finite fun X => ?_⟩
  rw [hW₀ X, hWX]

end SymPlGH.Paper.StepsChannel
