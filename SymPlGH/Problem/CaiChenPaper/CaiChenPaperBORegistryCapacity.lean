module

public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptiveRootRayTable
public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBORayWitnessTable

/-!
# Physical marginal registries under paper Block Orthogonality

The incremental registry stores one actual nonzero row per projective
ray. The paper Block Orthogonality condition bounds those rays by the
domain size, independently of a finite-frame certificate. These
lemmas make that bound available to the physical row search and to
its complete-table output. They do not construct a marginal scalar
evaluator or a support frame.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Problem

/-- A physical list of distinct actual row rays has at most `d`
members under the paper's global Block Orthogonality condition. -/
theorem typedRowRayRegistry_length_le_of_paperBO
    {d n : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPaperPurifiedBO P L)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (hf : NonplanarRealizable L (n + 1) f)
    (rows : List (Fin d → P.K))
    (hnodup : (rows.map (projectiveRay P.K)).Nodup)
    (hactual : ∀ row ∈ rows,
      ∃ pre : Fin n → Fin d,
        row = nonplanarRowVector f pre ∧ row ≠ 0) :
    rows.length ≤ d := by
  apply typedRowRayRegistry_length_le P rows
    (nonplanarNonzeroRowRaySet P f) hnodup
  · intro row hrow
    obtain ⟨pre, hvalue, hnonzero⟩ := hactual row hrow
    apply Finset.mem_erase.mpr
    constructor
    · exact (projectiveRay_eq_bot_iff P.K row).not.mpr
        hnonzero
    · apply Finset.mem_image.mpr
      exact ⟨pre, Finset.mem_univ _, by rw [← hvalue]⟩
  · exact primePurifiedSingletonBO_nonzeroRowRaySet_card_le
      P f ((primeGlobalBO_iff_paperPurifiedBO P L).mpr hBO n f hf)

/-- The actual marginal registry inherits the paper-BO capacity
bound, including when the marginal has zero rows. -/
theorem ActualMarginalRayRegistry.length_le_domain_of_paperBO
    {d n : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPaperPurifiedBO P L)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (hf : NonplanarRealizable L (n + 1) f)
    (registry : ActualMarginalRayRegistry P f) :
    registry.rows.length ≤ d :=
  typedRowRayRegistry_length_le_of_paperBO P L hBO f hf
    registry.rows registry.nodupRays registry.actual

/-- An exact root type and its physical registry give a complete
row-ray table under paper BO. The root and registry are explicit
resources; this theorem does not infer them from the BO criterion. -/
theorem originalMarginalRegistry_completeTable_of_exactRoot_paperBO
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPaperPurifiedBO P L)
    (base : CheckedRawCSP L × ℕ)
    (hcount :
      (originalMarginalPrefixArity P L base + 1) +
        base.2 = base.1.val.variableCount)
    (registry : ActualMarginalRayRegistry P
      (originalSplitMarginal P L base hcount))
    (names : List (Fin d))
    (hexact : IsExactAdaptiveTypeRow P
      (originalSplitMarginal P L base hcount)
      registry [] names) :
    IsCompleteRayClassTable P
      (originalMarginalPrefixArity P L)
      (OriginalMarginalRowSupported P L)
      (originalMarginalRowValue P L)
      (base, registry.rows.map List.ofFn) := by
  refine ⟨registry.rows, rfl,
    registry.length_le_domain_of_paperBO P L hBO
      (originalSplitMarginal P L base hcount)
      (originalSplitMarginal_realizable P L base hcount), ?_⟩
  intro tuple hsupport
  have hnonzero : nonplanarRowVector
      (originalSplitMarginal P L base hcount) tuple ≠ 0 := by
    rw [← originalSplitMarginal_row P L base hcount]
    exact hsupport
  obtain ⟨name, _, hindex, hray⟩ :=
    hexact.2 tuple hnonzero (by simp)
  have hmember : registry.rows[name.val]'hindex ∈
      registry.rows := List.getElem_mem hindex
  obtain ⟨_, _, hrepresentativeNonzero⟩ :=
    registry.actual _ hmember
  refine ⟨registry.rows[name.val]'hindex, hmember,
    hsupport, hrepresentativeNonzero, ?_⟩
  rw [originalSplitMarginal_row P L base hcount]
  exact hray

end SymPlGH.Problem.CaiChen
