module

public import SymPlGH.Decision.Even.CertSound
public import SymPlGH.Paper.Section42CertifiedSpace

/-!
# The certified space of a model of the sentence of the even case, and the powers it contains

Let the augmented sentence of a certificate of the even case be true at matrices `A`, read in the slot model. Its
certified space (`slotCertifiedSpace`) is the span of the test vectors of the lists of the model. The powers of the
neutral tables of a cyclic datum `Cy` (the values of the connected gadgets of `W` with two distinct left terminals of
degrees multiples of the period) span `powerSpan Cy e`: the tensors whose reading `zipL` is the mixed replica
`pw(g)` at the exponents `(1, 1, 1, 3)` of a table `g` over `ℚ(ζ_h)` with `f = κ g` in `ℂ`, `κ ≠ 0`, for a neutral
table `f`.

* `zipL_injective`: the reading of a tensor on pairs of tuples as a function of tuples of pairs is injective.
* `powerSpan_le_slotCertifiedSpace`: **containment**: when the containment of the certificate holds for `Cy`
  (`EvenContain`), the certified space contains the powers.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Cert

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Even SymPlGH.Decision.Replica
open SymPlGH.Decision.Arithmetic SymPlGH.TwoSorted

variable {s : Shape} {lay : EvenLayout} {A : ℕ → FM}

/-- **The certified space of a model of the augmented sentence**, read in the slot model of the matrices `A`: the
span of the test vectors of its lists. -/
def slotCertifiedSpace (ha : (evenAug s lay).ActionChecks A) (hs : ScalarRef (evenAug s lay) A)
    (hok : LayOK s lay) (hq : lay.q ^ 4 = lay.kd lay.mk)
    (hl : (Shape.slotModel ha).ListedChecksAt (Shape.slotModel ha).slotDt) :
    Submodule ℂ (Matrix (Fin 4 → Fin lay.q) (Fin 4 → Fin lay.q) ℂ) :=
  certifiedSpace (namesOf (Shape.slotModel ha) _ (Shape.slotModel_evenFlat ha hs hok.nsym) hl.unitary hl.isometric)
    ((jointFrame (mkOf (Shape.slotModel ha) _ (Shape.slotModel_evenFlat ha hs hok.nsym) hl.unitary hl.isometric
      hok)).comapMarks (markEquiv (Shape.slotModel ha) _ (Shape.slotModel_evenFlat ha hs hok.nsym) hl.unitary
        hl.isometric lay (mkOf (Shape.slotModel ha) _ (Shape.slotModel_evenFlat ha hs hok.nsym) hl.unitary
          hl.isometric hok) hq))
    (listsOf (numOf (Shape.slotModel ha) _ (Shape.slotModel_evenFlat ha hs hok.nsym) hl.unitary hl.isometric lay)
      (mkOf (Shape.slotModel ha) _ (Shape.slotModel_evenFlat ha hs hok.nsym) hl.unitary hl.isometric hok)
      (flatL (Shape.slotModel ha) _ (Shape.slotModel_evenFlat ha hs hok.nsym) hl.unitary hl.isometric))

/-- **The powers of the neutral tables of a cyclic datum**: the span of the tensors whose reading is the mixed
replica `pw(g)` of a table `g` over `ℚ(ζ_h)` with `f = κ g`, `κ ≠ 0`, for a neutral table `f`. -/
def powerSpan {q entryPeriod : ℕ} {Pr : Presentation q q} {Rp : ResiduePalette Pr} {Dp : FramedProductData Pr Rp}
    (Cy : FramedCyclicPresentation Dp entryPeriod) (e : Cy.field.K →+* ℂ) :
    Submodule ℂ (Matrix (Fin 4 → Fin q) (Fin 4 → Fin q) ℂ) :=
  Submodule.span ℂ {T | ∃ f ∈ Cy.leftNeutralTables, ∃ (g : Fin q × Fin q → cycField Cy.tagPeriod) (κ : ℂ),
    κ ≠ 0 ∧ (∀ z, e (f z) = κ * (g z : ℂ)) ∧ zipL 4 T = mixedReplica Cy.tagPeriod sortedLam g}

/-- **The reading `zipL` is injective.** -/
theorem zipL_injective {C K : Type} [Field K] (d : ℕ) :
    Function.Injective (zipL (K := K) (C := C) d) := by
  intro t t' h
  funext m m'
  have := congrFun h fun i => (m i, m' i)
  exact this

/-- A table over `ℚ(ζ_N)` proportional in `ℂ` to another is a multiple of it over `ℚ(ζ_N)`. -/
theorem exists_mul_of_proportional {N : ℕ} {X : Type} {g g' : X → cycField N} {κ κ' : ℂ} (hκ' : κ' ≠ 0)
    (h : ∀ z, κ * (g z : ℂ) = κ' * (g' z : ℂ)) (hg : ∃ z, g z ≠ 0) :
    ∃ μ : cycField N, ∀ z, g' z = μ * g z := by
  obtain ⟨z₀, hz₀⟩ := hg
  refine ⟨g' z₀ / g z₀, fun z => ?_⟩
  apply Subtype.ext
  have hz₀' : (g z₀ : ℂ) ≠ 0 := fun h0 => hz₀ (Subtype.ext h0)
  have e1 := h z
  have e2 := h z₀
  simp only [IntermediateField.coe_mul, IntermediateField.coe_div]
  have hg' : (g' z : ℂ) = κ / κ' * (g z : ℂ) := by
    field_simp
    linear_combination -e1
  have hg0' : (g' z₀ : ℂ) = κ / κ' * (g z₀ : ℂ) := by
    field_simp
    linear_combination -e2
  rw [hg', hg0']
  field_simp

/-- **Containment**: if the containment of the certificate holds for the cyclic datum `Cy` at the matrices `A` of a
true sentence, the certified space contains the powers of the neutral tables of `Cy`. -/
theorem powerSpan_le_slotCertifiedSpace (hok : LayOK s lay) (hq : lay.q ^ 4 = lay.kd lay.mk)
    {entryPeriod : ℕ} {Pr : Presentation lay.q lay.q} {Rp : ResiduePalette Pr} {Dp : FramedProductData Pr Rp}
    {Cy : FramedCyclicPresentation Dp entryPeriod} (contain : EvenContain s lay hok hq Cy)
    {L : List ℝ} (hlits : (evenAug s lay).Lits L A) (hex : (evenAug s lay).Extra A)
    (ha : (evenAug s lay).ActionChecks A) (hD : (Shape.slotModel ha).slotDt.Matches)
    (hl : (Shape.slotModel ha).ListedChecksAt (Shape.slotModel ha).slotDt) (hs : ScalarRef (evenAug s lay) A) :
    ∃ e : Cy.field.K →+* ℂ, powerSpan Cy e ≤ slotCertifiedSpace ha hs hok hq hl := by
  have h := Shape.slotModel_evenFlat ha hs hok.nsym
  have ht := Shape.slotModel_trivFlat ha hs hok.nsym
  obtain ⟨e, he⟩ := contain A hlits hex ha hD hl hs h hl.unitary hl.isometric
  refine ⟨e, Submodule.span_le.2 ?_⟩
  rintro T ⟨f, hf, g', κ', hκ', hg', hT⟩
  obtain ⟨g, κ, hκ, hg, c, hc, terms, hterms, hsum⟩ := he f hf
  have hL := hL_of_flatClosure (flatClosureOf (Shape.slotModel ha) _ h hl.unitary hl.isometric hok hD hl.slots ht hex)
  have hmem : terms.sum ∈ slotCertifiedSpace ha hs hok hq hl :=
    requiredTLL_le_certifiedSpace _ hL (sum_endReadings_mem terms hterms)
  show T ∈ slotCertifiedSpace ha hs hok hq hl
  by_cases hz : ∃ z, g z ≠ 0
  · obtain ⟨μ, hμ⟩ := exists_mul_of_proportional hκ' (fun z => (hg z).symm.trans (hg' z)) hz
    have hrep : mixedReplica Cy.tagPeriod sortedLam g' =
        (∏ i, ((cycTwist Cy.tagPeriod (sortedLam i) μ : cycField Cy.tagPeriod) : ℂ)) •
          mixedReplica Cy.tagPeriod sortedLam g := by
      rw [← mixedReplica_mul_left]
      congr 1
      funext z
      exact hμ z
    have hT' : T = ((∏ i, ((cycTwist Cy.tagPeriod (sortedLam i) μ : cycField Cy.tagPeriod) : ℂ)) * c⁻¹) •
        terms.sum := by
      apply zipL_injective 4
      rw [hT, hrep, map_smul, hsum, smul_smul, mul_assoc, inv_mul_cancel₀ hc, mul_one]
    rw [hT']
    exact Submodule.smul_mem _ _ hmem
  · push_neg at hz
    have hg'0 : ∀ z, g' z = 0 := by
      intro z
      apply Subtype.ext
      have e1 := (hg z).symm.trans (hg' z)
      rw [hz z, ZeroMemClass.coe_zero, mul_zero] at e1
      exact (mul_eq_zero.1 e1.symm).resolve_left hκ'
    have hT0 : T = 0 := by
      apply zipL_injective 4
      rw [hT, map_zero]
      funext w
      simp [mixedReplica_apply, hg'0]
    rw [hT0]
    exact Submodule.zero_mem _

end SymPlGH.Decision.Even.Cert
