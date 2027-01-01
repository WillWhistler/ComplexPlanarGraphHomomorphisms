module

public import SymPlGH.Problem.RouteSAssembly
public import SymPlGH.Problem.OneColourWordEvaluator
public import SymPlGH.Problem.Twin.TwinSplitGramCertificate

/-!
# The cyclic value at entry period one

Theorem 15.1 (the odd cyclic evaluator at every entry period `2^s`), at `s = 0`. At entry period one every
block entry is one (`entryPeriodic`), and the unitary normalization of the cyclic presentation then forces a single
colour: all entries of the normalized block equal `1/√q`, so no two distinct rows are orthogonal, and there is one
colour (`colours_eq_one_of_entryPeriod_one`). The cyclic value reduces by one query to the value of the local palette
(`toLocalFiniteQuery`); with one colour that value is one edge factor per edge and one field value per mark, evaluated
exactly by the one-colour fielded evaluator (`residueValue_fp_of_oneColour`), so the cyclic value is in FP
(`valueInFP_of_entryPeriod_one`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.FramedCyclicPresentation

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Bridge SymPlGH.Reduction.Exact

variable {q e : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}
  (C : FramedCyclicPresentation D e)

include C in
/-- **At entry period one there is a single colour**: every block entry is one, so every entry of the unitary
normalized block is the same nonzero number `1/√q`. For `q ≥ 2` the entry `(0, 1)` of `U U^*` is then
`q · (1/√q)² = 1` instead of `0`, and `q = 0` is excluded as the root `√q` is nonzero. -/
theorem colours_eq_one_of_entryPeriod_one (he : e = 1) : q = 1 := by
  have hq0 : q ≠ 0 := by
    intro h0
    apply C.rootNonzero
    apply C.field.complexEmbedding_injective
    rw [map_zero, C.readRoot, h0, Nat.cast_zero, Real.sqrt_zero, Complex.ofReal_zero]
  have hb : ∀ i j, D.presentation.block i j = 1 := by
    intro i j
    have h := C.entryPeriodic i j
    rw [he, pow_one] at h
    exact h
  by_contra hq1
  have h2 : 2 ≤ q := by omega
  set c : ℂ := C.field.complexEmbedding C.root⁻¹ with hc
  have hc0 : c ≠ 0 := by
    rw [hc]
    intro h0
    apply inv_ne_zero C.rootNonzero
    apply C.field.complexEmbedding_injective
    rw [h0, map_zero]
  have hentry : ∀ i j : Fin q, C.field.complexEmbedding
      (((D.presentation.coefficientExtend C.embed.toRingHom).edgeScaled C.root⁻¹).block i j) = c := by
    intro i j
    simp only [Presentation.edgeScaled, Presentation.coefficientExtend, hb, map_one, mul_one, hc]
  have hU := Unitary.mul_star_self_of_mem C.unitary
  have e01 := congrFun (congrFun hU ⟨0, by omega⟩) ⟨1, by omega⟩
  simp only [hentry, Matrix.one_apply, Fin.mk.injEq, zero_ne_one, ite_false] at e01
  have e02 : ∑ _j : Fin q, c * star c = 0 := e01
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at e02
  have hcc : c * star c = 0 := by
    rcases mul_eq_zero.mp e02 with h | h
    · exact absurd (Nat.cast_eq_zero.mp h) hq0
    · exact h
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_eq_zero, Complex.normSq_eq_zero] at hcc
  exact hc0 hcc

/-- **The cyclic value at entry period one is in FP** (Section 15 at `s = 0`): there is a single colour
(`colours_eq_one_of_entryPeriod_one`), and the one-colour fielded evaluator computes the value of the local palette,
to which the cyclic value reduces by one query (`toLocalFiniteQuery`). -/
theorem valueInFP_of_entryPeriod_one (he : e = 1) : C.ValueInFP := by
  have hq := C.colours_eq_one_of_entryPeriod_one he
  subst hq
  exact C.toLocalFiniteQuery.fp_of_targetFP
    (residueValue_fp_of_oneColour rfl D.presentation (localPalette D e))

end SymPlGH.TwoSorted.FramedCyclicPresentation
