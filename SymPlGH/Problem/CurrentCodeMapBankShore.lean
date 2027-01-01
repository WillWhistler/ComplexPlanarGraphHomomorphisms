module

public import SymPlGH.Problem.CurrentCodeMapBank

/-!
# Port currents off the shore and rational scalars of supported maps

A placed operator records a current at every port, but the entry and exit conditions of its marked
operator read each current only on the shore of its port (`ResiduePalette.CurrentNeutral`). So a
supported map keeps its place when the currents change off their shores
(`currentCodeMapBank_congrShore`); in particular a port of a placed unary field of grade zero carries
current zero on its shore and may be read at current zero. A supported map scaled by the inverse of a
nonzero natural number is supported (`currentCodeMapBank_invNatSmul`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.ResiduePalette

open SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix

variable {l r a b : ℕ} {P : Presentation l r} (R : ResiduePalette P)
  {I J : Type} [Fintype I] [Fintype J]

/-- A supported map scaled by the inverse of a nonzero natural number keeps its place. -/
theorem currentCodeMapBank_invNatSmul {u : Fin a → Bool} {v : Fin b → Bool}
    {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent}
    {A : Matrix (Fin a → Fin l ⊕ Fin r) I ℂ} {B : Matrix (Fin b → Fin l ⊕ Fin r) J ℂ}
    {M : Matrix J I ℂ} (h : M ∈ R.currentCodeMapBank u v p q A B) {n : ℕ} (hn : n ≠ 0) :
    ((n : ℂ)⁻¹ • M) ∈ R.currentCodeMapBank u v p q A B := by
  obtain ⟨G, s, hs, read⟩ := h
  have hn' : (n : P.field.K) ≠ 0 := by
    intro h0
    have e := congrArg P.field.complexEmbedding h0
    rw [map_natCast, map_zero] at e
    exact hn (by exact_mod_cast e)
  refine ⟨G, s * n, mul_ne_zero hs hn', ?_⟩
  rw [read, map_mul, map_natCast, Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_assoc,
    mul_inv_cancel₀ (by exact_mod_cast hn : (n : ℂ) ≠ 0), mul_one]

end SymPlGH.TwoSorted.ResiduePalette
