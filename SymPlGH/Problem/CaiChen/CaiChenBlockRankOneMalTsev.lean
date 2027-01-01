module

public import SymPlGH.Problem.Nonplanar.NonplanarMalTsevTable
public import SymPlGH.Problem.CaiChen.CaiChenFiniteCellCorner
public import SymPlGH.Core.MalTsevSingletonSplice

/-!
# Common Mal'tsev operation from block-rank-one purifications

The finite operation-table relation is a primitive-positive generated
support relation. Its arbitrary singleton coordinate projections are
rectangular under the block-rank-one purification resource. The
singleton splice then constructs a common Mal'tsev polymorphism.
-/

@[expose] public section

namespace SymPlGH.Problem

open scoped Classical

variable {d : ℕ}

/-- The support-relevant block-rank-one consequence of Cai–Chen
Block Orthogonality supplies a common Mal'tsev polymorphism for any
finite selection of actual generated support relations. -/
theorem finiteActualSupports_commonMalTsev_of_blockRankOne
    (P : Statement.Presentation d)
    (L : WeightedLanguage P.K d)
    (hblock : HasBlockRankOnePurifications P L)
    (selected : Finset (ActualSupportIndex P L)) :
    ∃ operation : Fin d → Fin d → Fin d → Fin d,
      IsMalTsev operation ∧
      ∀ entry ∈ selected,
        PreservesRelation operation entry.relation := by
  let table : (Fin d → Fin d → Fin d → Fin d) → Prop :=
    fun operation =>
      ∀ entry ∈ selected,
        PreservesRelation operation entry.relation
  have hfirst : table (firstProjection (D := Fin d)) := by
    intro entry _ first second third hfirst _ _
    exact hfirst
  have hthird : table (thirdProjection (D := Fin d)) := by
    intro entry _ first second third _ _ hthird
    exact hthird
  have hminor : ∀ operation, table operation →
      table (repeatSecondMinor operation) := by
    intro operation hoperation entry hentry
    exact (hoperation entry hentry).repeatSecondMinor
  have hpp := selectedOperationTableRelation_pp P L selected
  have hcorner (fixed : Finset (OperationTriple (Fin d)))
      (cell : OperationTriple (Fin d)) :
      IsSingletonRectangularOperationTable table fixed cell := by
    intro first second third hfirstTable hsecondTable
      hthirdTable hfixed hsame
    by_cases hcell : cell ∈ fixed
    · refine ⟨first, hfirstTable, fun _ _ => rfl, ?_⟩
      exact hsame.trans (hfixed cell hcell)
    · let indices : Finset (Fin (operationTableArity d)) :=
        fixed.image (operationTripleEquiv d)
      let selectedIndex : Fin (operationTableArity d) :=
        operationTripleEquiv d cell
      have hnot : selectedIndex ∉ indices := by
        intro hmem
        obtain ⟨triple, htriple, heq⟩ :=
          Finset.mem_image.mp hmem
        have htripleEq : triple = cell :=
          (operationTripleEquiv d).injective heq
        exact hcell (htripleEq ▸ htriple)
      have hfirstRel :
          SelectedOperationTableRelation P L selected
            (operationTable d first) :=
        (selectedOperationTableRelation_iff_preserves
          P L selected first).2 hfirstTable
      have hsecondRel :
          SelectedOperationTableRelation P L selected
            (operationTable d second) :=
        (selectedOperationTableRelation_iff_preserves
          P L selected second).2 hsecondTable
      have hthirdRel :
          SelectedOperationTableRelation P L selected
            (operationTable d third) :=
        (selectedOperationTableRelation_iff_preserves
          P L selected third).2 hthirdTable
      have hfixedIndices :
          ∀ i ∈ indices,
            operationTable d second i =
              operationTable d third i := by
        intro i hi
        obtain ⟨triple, htriple, heq⟩ :=
          Finset.mem_image.mp hi
        subst i
        simpa [operationAt, operationTable] using
          hfixed triple htriple
      have hsameIndex :
          operationTable d first selectedIndex =
            operationTable d second selectedIndex := by
        simpa [selectedIndex, operationAt,
          operationTable] using hsame
      obtain ⟨fourthTable, hfourthRel,
          hfourthFixed, hfourthCell⟩ :=
        hpp.finiteCellCorner_of_blockRankOne
          P L hblock indices selectedIndex hnot
          (operationTable d first)
          (operationTable d second)
          (operationTable d third)
          hfirstRel hsecondRel hthirdRel
          hfixedIndices hsameIndex
      let fourth := operationFromTable d fourthTable
      have hfourthTable : table fourth := by
        apply (selectedOperationTableRelation_iff_preserves
          P L selected fourth).1
        simpa [fourth] using hfourthRel
      refine ⟨fourth, hfourthTable, ?_, ?_⟩
      · intro triple htriple
        have hindex : operationTripleEquiv d triple ∈
            indices :=
          Finset.mem_image_of_mem
            (operationTripleEquiv d) htriple
        have hvalue :=
          hfourthFixed
            (operationTripleEquiv d triple) hindex
        simpa [fourth, operationAt,
          operationFromTable, operationTable] using hvalue
      · simpa [fourth, selectedIndex, operationAt,
          operationFromTable, operationTable] using
            hfourthCell
  obtain ⟨operation, htable, hmal⟩ :=
    exists_malTsev_in_of_singleton_rectangular
      table hfirst hthird hminor hcorner
  exact ⟨operation, hmal, htable⟩

/-- One Mal'tsev operation preserves every actual generated support
and its entire equality-free primitive-positive closure under the
block-rank-one purification resource. -/
theorem NonplanarRealizable.commonMalTsev_for_pp_of_blockRankOne
    (P : Statement.Presentation d)
    (L : WeightedLanguage P.K d)
    (hblock : HasBlockRankOnePurifications P L) :
    ∃ operation : Fin d → Fin d → Fin d → Fin d,
      IsMalTsev operation ∧
      ∀ (n : ℕ) (relation : (Fin n → Fin d) → Prop),
        NonplanarPPRelation P L n relation →
          PreservesRelation operation relation := by
  apply commonMalTsev_for_nonplanarPP P L
  intro selected
  exact finiteActualSupports_commonMalTsev_of_blockRankOne
    P L hblock selected

end SymPlGH.Problem
