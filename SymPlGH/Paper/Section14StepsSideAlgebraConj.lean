module

public import SymPlGH.Paper.Section14StepsRealisableParts
public import SymPlGH.Problem.SupportedFineUniformCode
public import SymPlGH.Paper.Section14StepsKrausSpan
public import SymPlGH.Paper.Section14StepsDisplacementFrame

/-!
# The algebra of a side is closed under conjugation (Section 14.6, Lemma 14.17)

The least expectation `ℰ_s` of a side is real (`Y ↦ conj ℰ_s(conj Y)` is `ℰ_s`), so the conjugate of a minimal
projection of `𝒜_s` is a projection in `𝒜_s` of the same trace: a minimal projection.

* `conj_mem_of_sop_real` : for orthogonal projections `E_g` of one trace with sum `1` whose map is real, the
  conjugate of every `E_g` is some `E_h`.
* `sideAlgebra_conj` : at the datum, the algebra of a side given by `exists_sideAlgebraM` is closed under
  conjugation.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsSideAlgebraConj

open Matrix SymPlGH.Paper.StepsDisplacement SymPlGH.Paper.StepsChannel SymPlGH.Paper.StepsCommutant
open scoped ComplexConjugate

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r d : ℕ} [NeZero r]

/-- **The conjugate of a minimal projection of a real algebra is a minimal projection.** -/
theorem conj_mem_of_sop_real (A : SideAlgebra ι r d) (htr : ∀ g, trace (A.E g) = (d : ℂ)) (hd : (d : ℂ) ≠ 0)
    (hreal : (sop A.E).map star = sop A.E) (g : Fin r) : ∃ h, (A.E g).map star = A.E h := by
  -- the conjugate family has the same map
  have hk : ∀ X, kraus (fun h => (A.E h).map star) X = kraus A.E X := by
    intro X
    have e : sop (fun h => (A.E h).map star) = sop A.E := by
      rw [← hreal]
      ext p p'
      simp [sop, Matrix.map_apply, star_sum, Complex.star_def]
    have := congrArg (· *ᵥ vecE X) e
    simp only [sop_mulVec] at this
    funext a b
    exact congrFun this (a, b)
  have hspan := kraus_span_eq _ _ hk
  have hmem : (A.E g).map star ∈ Submodule.span ℂ (Set.range A.E) := by
    rw [← hspan]; exact Submodule.subset_span ⟨g, rfl⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hmem
  set P := (A.E g).map star with hP
  have hPP : P * P = P := by
    have := congrArg (fun M : Matrix ι ι ℂ => M.map (starRingEnd ℂ)) (A.orth g g)
    simp only [if_pos rfl, Matrix.map_mul] at this
    exact this
  have hPE : ∀ h, P * A.E h = c h • A.E h := by
    intro h
    rw [← hc, Finset.sum_mul]
    simp only [Matrix.smul_mul, A.orth]
    rw [Finset.sum_eq_single h (fun k _ hk => by simp [hk]) (by simp)]
    simp
  have hc01 : ∀ h, c h * c h = c h := by
    intro h
    have e1 : P * P * A.E h = (c h * c h) • A.E h := by
      rw [Matrix.mul_assoc, hPE, Matrix.mul_smul, hPE, smul_smul]
    rw [hPP, hPE] at e1
    have hne : A.E h ≠ 0 := by
      intro h0
      have := htr h
      rw [h0, trace_zero] at this
      exact hd this.symm
    by_contra hcc
    apply hne
    have e2 : (c h - c h * c h) • A.E h = 0 := by rw [sub_smul, e1, sub_self]
    exact (smul_eq_zero.mp e2).resolve_left (sub_ne_zero.mpr (Ne.symm hcc))
  have htrP : trace P = (d : ℂ) := by
    rw [hP]
    have : trace ((A.E g).map star) = star (trace (A.E g)) := by simp [trace, star_sum]
    rw [this, htr g]; simp
  have hsum : ∑ h, c h = 1 := by
    have e := htrP
    rw [← hc, trace_sum] at e
    simp only [trace_smul, htr, smul_eq_mul, ← Finset.sum_mul] at e
    have := mul_right_cancel₀ hd (e.trans (one_mul _).symm)
    exact this
  have hc' : ∀ h, c h = 0 ∨ c h = 1 := fun h => by
    have := hc01 h
    have : c h * (c h - 1) = 0 := by linear_combination this
    rcases mul_eq_zero.mp this with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  have hcast : ∀ j, c j = if c j = 1 then 1 else 0 := by
    intro j; rcases hc' j with h0 | h0 <;> simp [h0]
  have hcard : ((Finset.univ.filter fun j => c j = 1).card : ℂ) = 1 := by
    calc ((Finset.univ.filter fun j => c j = 1).card : ℂ) = ∑ j, (if c j = 1 then (1 : ℂ) else 0) := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ = ∑ j, c j := Finset.sum_congr rfl fun j _ => (hcast j).symm
      _ = 1 := hsum
  have hcard' : (Finset.univ.filter fun j => c j = 1).card = 1 := by exact_mod_cast hcard
  obtain ⟨h, hset⟩ := Finset.card_eq_one.mp hcard'
  have hh : c h = 1 := by
    have : h ∈ Finset.univ.filter fun j => c j = 1 := by rw [hset]; exact Finset.mem_singleton_self h
    simpa using this
  have hothers : ∀ k, k ≠ h → c k = 0 := by
    intro k hk
    rcases hc' k with h0 | h1
    · exact h0
    · exfalso
      have : k ∈ Finset.univ.filter fun j => c j = 1 := by simp [h1]
      rw [hset, Finset.mem_singleton] at this
      exact hk this
  refine ⟨h, ?_⟩
  rw [← hc, Finset.sum_eq_single h (fun k _ hk => by rw [hothers k hk, zero_smul]) (by simp), hh, one_smul]

section Datum

open SymPlGH.TwoSorted SymPlGH.Paper.StepsFiveWire MarkedRectangularOperator SymPlGH.CopyPartition

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} (D : FramedProductData P R)

/-- **The algebra of a side is closed under conjugation** (Lemma 14.17): the least supported anchored
expectation `ℰ_s = sop 𝒜_s` of the side is real, being absorbed by its transpose, and so the conjugate of
every minimal projection of `𝒜_s` is a minimal projection. -/
theorem sideAlgebra_conj {side : Bool} {colour : Fin q ↪ Fin q ⊕ Fin q}
    (c : CheckerboardEncoderControl D.residuePalette side colour D.presentation.field.complexEmbedding)
    [Nonempty (Fin q)] {r d : ℕ} [NeZero r] (A : SideAlgebra (Fin q) r d)
    {E : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ}
    (hE : SupportedAnchoredExpectation (I := Fin q) D.residuePalette (neutralChannelWord side) 0
      (orderedProductChart (controlWire D c).chart (controlWire D c).chart) E)
    (common : ∀ A', SupportedAnchoredExpectation (I := Fin q) D.residuePalette (neutralChannelWord side) 0
      (orderedProductChart (controlWire D c).chart (controlWire D c).chart) A' → E * A' = E ∧ A' * E = E)
    (hsop : sop A.E = E) (g : Fin r) : ∃ h, (A.E g).map star = A.E h := by
  have real : ∀ x u, star ((controlWire D c).chart x u) = (controlWire D c).chart x u := fun x u => by
    have h := congrFun (congrFun (controlWire_dualChart D c) x) u
    change star ((controlWire D c).chart (x ∘ Fin.rev) u) = _ at h
    rwa [show x ∘ Fin.rev = x from funext fun k => by fin_cases k; rfl] at h
  have hr := SupportedAnchoredExpectation.real_of_common (controlWire D c).chart real hE
    (fun A' hA' => (common A' hA').1)
  have hd : (d : ℂ) ≠ 0 := by
    have := StepsDisplacementFrame.sideParts_ne_zero A
    exact_mod_cast this
  refine conj_mem_of_sop_real A (trace_E A) hd ?_ g
  rw [hsop]
  exact hr

end Datum

end SymPlGH.Paper.StepsSideAlgebraConj
