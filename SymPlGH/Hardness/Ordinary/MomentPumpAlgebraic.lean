module

public import SymPlGH.Hardness.Ordinary.MomentNetworks

/-!
# The Ising parameters of the selected pump are algebraic

Theorem 34.5 and Lemma 37.2: the active block of
the selected pump is `T_i = ⊗_c W(ρ_{i,c})`. The selected pump is a
nonzero complex multiple of the class matrix of an actual binary, whose
entries lie in the number field of the presentation, so
`ρ_{i,c} = X(u, v)/X(u, u)` at `u = (i, p, 0, a)`, `v = (i, p, e_c, a)` is a
quotient of two algebraic numbers (`Moments.ρ_isAlgebraic`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Moments

open SymPlGH.Hardness.Ordinary SymPlGH.Hardness.Ordinary.Chart
open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open scoped BigOperators ComplexConjugate

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}

/-- The complex embedding of every element of the field of a presentation is algebraic. -/
theorem isAlgebraic_embedding (P : Presentation q) (x : P.field.K) :
    IsAlgebraic ℚ (P.field.complexEmbedding x) := by
  have : FiniteDimensional ℚ P.field.K := LinearEquiv.finiteDimensional P.field.coordinates.symm
  exact (Algebra.IsAlgebraic.isAlgebraic x).algHom P.field.complexEmbedding.toRatAlgHom

/-- The Ising entry between `0` and `e_c` is `ρ_c`. -/
theorem ising_zero_unitVec {e : ℕ} (ρ : Fin e → ℝ) (c : Fin e) : ising ρ 0 (unitVec c) = ρ c := by
  unfold ising unitVec
  rw [Finset.prod_eq_single c]
  · simp
  · intro d _ hd; simp [hd]
  · simp

/-- The Ising matrix has unit diagonal. -/
theorem ising_self {e : ℕ} (ρ : Fin e → ℝ) (x : Cube e) : ising ρ x x = 1 := by
  simp [ising]

/-- **The Ising parameters of the selected pump are algebraic.** -/
theorem ρ_isAlgebraic (hX : IsExtremalPump P L X) (C : SeparatedChart P L X) (i : Fin C.h)
    (c : Fin C.e) : IsAlgebraic ℚ ((C.ρ i c : ℝ) : ℂ) := by
  obtain ⟨⟨-, T, -, κ, hκ, hT⟩, -, -⟩ := hX
  have hs : 0 < C.s := C.s_pos
  have hh : 0 < C.h := by have := C.two_le_h; omega
  set p₀ : Fin C.s := ⟨0, hs⟩
  set a₀ : Fin C.h := ⟨0, hh⟩
  set u := colour C i p₀ 0 a₀
  set v := colour C i p₀ (unitVec c) a₀
  have hX' : ∀ w w', P.field.complexEmbedding (res P L T w w') = κ * (X w w' : ℂ) := by
    intro w w'
    have := congrFun (congrFun hT w) w'
    simpa using this
  have huu : (X u u : ℂ) = C.scale := by
    rw [pump_colour]; simp [ising_self]
  have huv : (X u v : ℂ) = C.scale * C.ρ i c := by
    rw [pump_colour]; simp [ising_zero_unitVec]
  have hsc : (C.scale : ℂ) ≠ 0 := by exact_mod_cast C.scale_pos.ne'
  have hρ : ((C.ρ i c : ℝ) : ℂ) = P.field.complexEmbedding (res P L T u v) /
      P.field.complexEmbedding (res P L T u u) := by
    rw [hX', hX', huu, huv]
    field_simp
  rw [hρ]
  have h1 := isAlgebraic_embedding P (res P L T u v)
  have h2 := isAlgebraic_embedding P (res P L T u u)
  exact (mem_algebraicClosure_iff.mp (IntermediateField.div_mem _
    (mem_algebraicClosure_iff.mpr h1) (mem_algebraicClosure_iff.mpr h2)))

end SymPlGH.Hardness.Ordinary.Moments
