module

public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCode

/-!
# The scale of the one-sided contractions of the fused pair actions at the cell (Section 15)

Lemma 15.16 (the realized unit of a probe is `q^(-1/2)` times the nested cup of the wire),
Lemma 15.23 (the entries lie in a number field), Lemma 15.17.

The unit of the host of the cell is `hostScaleB` times the realized unscaled unit, whose blocks are `q^(-1/2)` times the
nested cups of the wire; so the cut unit is `σ = hostScaleB / q` times the nested cup of the host, and the
contractions of the fused pair actions act at the scale `ξ = q hostScaleA = σ⁻¹`. Both are values of elements of any
field containing the field of the presentation (`exists_fusedScale`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.RNatCell

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes
open PlanarCounting.Statement (ExactFieldPresentation)

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

/-- **The scale of the fused pair actions at the cell and its inverse** (Section 15): elements `ξ`, `σ` of a
field `L` containing the field of the presentation with `ξ σ = 1`, `ξ = q hostScaleA` and `σ = hostScaleB / q`. -/
theorem exists_fusedScale (hq : q ≠ 0) {L : ExactFieldPresentation} (ι : D.presentation.field.K →ₐ[ℚ] L.K)
    (hι : ∀ x, L.complexEmbedding (ι x) = D.presentation.field.complexEmbedding x) :
    ∃ ξ σ : L.K, ξ ≠ 0 ∧ ξ * σ = 1 ∧ L.complexEmbedding ξ = (q : ℂ) * hostScaleA Y ∧
      L.complexEmbedding σ = hostScaleB Y / (q : ℂ) := by
  obtain ⟨t, ht, hte⟩ := hostScaleA_field Y
  have hξ : L.complexEmbedding ((q : L.K) * ι t) = (q : ℂ) * hostScaleA Y := by
    rw [map_mul, map_natCast, hι, hte]
  have hA : hostScaleA Y ≠ 0 := fun h => by
    have hab := hostScale_ab Y
    rw [h, zero_mul] at hab
    exact zero_ne_one hab
  have hne : (q : L.K) * ι t ≠ 0 := fun h0 => by
    have h1 := hξ
    rw [h0, map_zero] at h1
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hq) hA h1.symm
  refine ⟨(q : L.K) * ι t, ((q : L.K) * ι t)⁻¹, hne, mul_inv_cancel₀ hne, hξ, ?_⟩
  have hab := hostScale_ab Y
  have hq' : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  rw [map_inv₀, hξ, eq_div_iff hq', mul_inv, mul_comm ((q : ℂ))⁻¹, mul_assoc, inv_mul_cancel₀ hq', mul_one]
  exact (eq_inv_of_mul_eq_one_right hab).symm

end SymPlGH.Evaluation.Odd.Record.RNatCell
