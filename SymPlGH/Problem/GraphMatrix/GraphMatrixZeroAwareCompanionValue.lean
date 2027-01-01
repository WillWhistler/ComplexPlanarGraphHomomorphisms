module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixCompanionValueFiniteQuery
public import SymPlGH.Bridge.GraphMatrixAdaptiveComponentHardnessTransfer
public import SymPlGH.Reduction.StructuredAdaptiveGuardedBoundsDerived

/-!
# Zero-aware exact companion graph values

The positive-moment oracle row determines every nonzero product fiber.
When a second table sends zero products to zero, its graph value can
be read from those fibers without requiring the first table to have
positive or even nonzero entries.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped Classical BigOperators
open SymPlGH.Statement
open SymPlGH.Core
open SymPlGH.Reduction.Exact

/-- An entrywise zero-preserving companion also sends the semantic
readout of the zero product to zero. -/
theorem productRelationReadout_zero_of_entry_zero
    {d : ℕ} {K L : Type*} [Field K] [Field L]
    (M : Matrix (Fin d) (Fin d) K)
    (B : Matrix (Fin d) (Fin d) L)
    (hzero : ∀ i j, M i j = 0 → B i j = 0) :
    productRelationReadout M B 0 = 0 := by
  classical
  by_cases h : ∃ entries : List (Fin d × Fin d),
      (entries.map fun p => M p.1 p.2).prod = 0
  · rw [productRelationReadout, dite_eq_left h]
    have hmem : (0 : K) ∈
        ((Classical.choose h).map fun p => M p.1 p.2) :=
      List.prod_eq_zero_iff.mp (Classical.choose_spec h)
    obtain ⟨entry, hentry, hentryzero⟩ := List.mem_map.mp hmem
    apply List.prod_eq_zero_iff.mpr
    exact List.mem_map.mpr
      ⟨entry, hentry, hzero entry.1 entry.2 hentryzero⟩
  · exact dite_eq_right h

/-- A graph value with a zero-preserving companion is a sum over the
fixed nonzero candidate row. Assignments whose first product is zero
contribute zero to the second graph value as well. -/
theorem graphValue_eq_candidateProductFiberReadout_of_zero
    {d : ℕ} {L : Type*} [CommSemiring L]
    (P : Presentation d)
    (M : Matrix (Fin d) (Fin d) P.K)
    (B : Matrix (Fin d) (Fin d) L)
    (hrelation : PreservesEntryProductRelations M B)
    (hreadout : productRelationReadout M B 0 = 0)
    (source : Code) :
    value B source =
      ∑ product ∈
        ((P.distinctNonzeroCandidateProductsProgram
          (matrixEntryRow M)).run (edgesOfCode source).length).toFinset,
        (crossFieldFiberCount
          (graphProductNode M source) product : L) *
          productRelationReadout M B product := by
  classical
  let nodes := crossFieldNodeSet (graphProductNode M source)
  let candidates :=
    ((P.distinctNonzeroCandidateProductsProgram
      (matrixEntryRow M)).run (edgesOfCode source).length).toFinset
  let term : P.K → L := fun product =>
    (crossFieldFiberCount
      (graphProductNode M source) product : L) *
      productRelationReadout M B product
  have hsubset : nodes.erase 0 ⊆ candidates := by
    intro product hproduct
    have hnode : product ∈ nodes :=
      Finset.mem_of_mem_erase hproduct
    have hnonzero : product ≠ 0 :=
      (Finset.mem_erase.mp hproduct).1
    obtain ⟨assignment, _, heq⟩ :=
      Finset.mem_image.mp hnode
    subst product
    exact List.mem_toFinset.mpr
      (graphProductNode_mem_candidateProducts P M source
        assignment hnonzero)
  have hnodes : (∑ product ∈ nodes, term product) =
      ∑ product ∈ nodes.erase 0, term product := by
    by_cases hmem : (0 : P.K) ∈ nodes
    · rw [← nodes.sum_erase_add term hmem]
      simp [term, hreadout]
    · rw [Finset.erase_eq_self.mpr hmem]
  have hcandidateNonzero : (0 : P.K) ∉ candidates := by
    intro hmem
    have hlist := List.mem_toFinset.mp hmem
    exact ((P.mem_distinctNonzeroCandidateProducts_iff
      (matrixEntryRow M) (edgesOfCode source).length 0).mp hlist).1 rfl
  have hextra : ∀ product ∈ candidates,
      product ∉ nodes.erase 0 → term product = 0 := by
    intro product hproduct hnot
    have hnotnode : product ∉ nodes := by
      intro hnode
      exact hnot (Finset.mem_erase.mpr
        ⟨by intro hp; exact hcandidateNonzero (hp ▸ hproduct), hnode⟩)
    have hfiber : crossFieldFiberCount
        (graphProductNode M source) product = 0 := by
      apply Finset.card_eq_zero.mpr
      ext assignment
      have hnotassignment :
          graphProductNode M source assignment ≠ product := by
        intro hassignment
        apply hnotnode
        exact Finset.mem_image.mpr
          ⟨assignment, Finset.mem_univ _, hassignment⟩
      simp [hnotassignment]
    simp [term, hfiber]
  rw [graphValue_eq_productRelationFiberReadout M B hrelation source]
  change (∑ product ∈ nodes, term product) =
    ∑ product ∈ candidates, term product
  rw [hnodes]
  exact Finset.sum_subset hsubset hextra

/-- Exact recovery by the costed moment, witness, and dot
product programs, including matrices with zero entries. -/
theorem graphCompanionValueRecoveryProgram_correct_of_zero
    {d : ℕ} (P : Presentation d)
    (M B : Matrix (Fin d) (Fin d) P.K)
    (hrelation : PreservesEntryProductRelations M B)
    (hzero : ∀ i j, M i j = 0 → B i j = 0)
    (source : Code) :
    (graphCompanionValueRecoveryProgram P M B).run
        (source,
          ((graphProductFiberMomentQueryProgram P M).run source).map
            (value M)) = value B source := by
  let nodes := (graphCandidateProductsProgram P M).run source
  rw [graphCompanionValueRecoveryProgram_run,
    graphProductFiberMomentRecovery_correct,
    graphCandidateReadoutRowProgram_correct P M B hrelation source]
  change P.fieldListDotProductProgram.run
      (List.ofFn fun i : Fin nodes.length =>
        (crossFieldFiberCount
          (graphProductNode M source) (nodes.get i) : P.K),
        nodes.map (productRelationReadout M B)) = _
  rw [dot_of_indexed_fibers P M B source nodes
    (graphCandidateProductsProgram_nodup P M source)]
  simpa only [nodes, graphCandidateProductsProgram_run] using
    (graphValue_eq_candidateProductFiberReadout_of_zero
      P M B hrelation
      (productRelationReadout_zero_of_entry_zero M B hzero)
      source).symm

/-- The physical query and recovery programs yield a
nonadaptive, bit-costed reduction for every zero-preserving companion
table that respects finite entry-product equalities. -/
noncomputable def graphCompanionValueFiniteQueryOfZero
    {d : ℕ} (P : Presentation d)
    (M B : Matrix (Fin d) (Fin d) P.K)
    (hrelation : PreservesEntryProductRelations M B)
    (hzero : ∀ i j, M i j = 0 → B i j = 0) :
    StructuredFiniteQuery bitEncoding bitEncoding
      P.bitEncoding P.bitEncoding (value B) (value M) where
  queries := (graphProductFiberMomentQueryProgram P M).run
  recover source answers :=
    (graphCompanionValueRecoveryProgram P M B).run
      (source, answers)
  correct source :=
    graphCompanionValueRecoveryProgram_correct_of_zero
      P M B hrelation hzero source
  queryProgram := graphProductFiberMomentQueryProgram P M
  recoveryProgram := graphCompanionValueRecoveryProgram P M B
  queryProgram_run _ := rfl
  recoveryProgram_run _ := rfl

end SymPlGH.Problem.GraphMatrix
