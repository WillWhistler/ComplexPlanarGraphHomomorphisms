module

public import SymPlGH.Complexity.Structured.RationalMatrixOneEditOriginalRow
public import SymPlGH.Complexity.Structured.RationalMatrixEliminationCappedFold

/-!
# Uniform row bound during one rational column pass

Distinct target rows are edited once. Before its edit, each target
still has its original value, while the source row is never edited.
Thus every row in every prefix is bounded by the original matrix
word and one source-relative row-addition bound.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH.Complexity.TM2ThreadedListFold

abbrev RationalMatrixColumnRowBound.QL := listBitEncoding ratBitEncoding
open RationalMatrixColumnRowBound
abbrev RationalMatrixColumnRowBound.QLL := listBitEncoding QL

private theorem rationalMatrixEliminationFold_rows_bound_aux
    (constant exponent : ℕ)
    (hOneEdit : ∀ (original current : List (List ℚ))
      (column source target : ℕ)
      (_hsource : source < original.length)
      (htarget : target < original.length)
      (_hcurrent : target < current.length)
      (_hcolumn : column < original[target].length)
      (_hsourceRow : current[source]?.getD [] =
        original[source]?.getD [])
      (_htargetRow : current[target]?.getD [] =
        original[target]?.getD []),
      QL.size
        ((rationalColumnEliminateRowProgram.run
          (((column, source), target), current))[target]?.getD []) ≤
        constant * (QLL.size original + 1) ^ exponent)
    (original current : List (List ℚ))
    (column source : ℕ) (targets : List ℕ)
    (hsource : source < original.length)
    (hlength : current.length = original.length)
    (hsourceRow : current[source]?.getD [] =
      original[source]?.getD [])
    (htargetRow : ∀ target ∈ targets,
      current[target]?.getD [] =
        original[target]?.getD [])
    (hrowBound : ∀ row (hrow : row < current.length),
      QL.size current[row] ≤
        max (QLL.size original)
          (constant * (QLL.size original + 1) ^ exponent))
    (hTargets : ∀ target ∈ targets,
      target < original.length ∧
      column < (original[target]?.getD []).length ∧
      target ≠ source)
    (hNodup : targets.Nodup) :
    ∀ row
      (hrow : row <
        (foldWords rationalMatrixEliminationStepProgram.run
          (((column, source), current), targets)).2.length),
      QL.size
        (foldWords rationalMatrixEliminationStepProgram.run
          (((column, source), current), targets)).2[row] ≤
        max (QLL.size original)
          (constant * (QLL.size original + 1) ^ exponent) := by
  induction targets generalizing current with
  | nil =>
      intro row hrow
      exact hrowBound row hrow
  | cons target rest ih =>
      let edited := rationalColumnEliminateRowProgram.run
        (((column, source), target), current)
      have htargetData := hTargets target (by simp)
      have htargetCurrent : target < current.length := by
        omega
      have hsourceCurrent : source < current.length := by
        omega
      have htargetOrig := htargetRow target (by simp)
      have htargetNe : target ≠ source := htargetData.2.2
      have hlen : edited.length = original.length := by
        rw [rationalColumnEliminateRowProgram_length]
        exact hlength
      have hsourceEdited : edited[source]?.getD [] =
          original[source]?.getD [] := by
        calc
          edited[source]?.getD [] =
              current[source]?.getD [] :=
            rationalColumnEliminateRowProgram_other_row
              column source target source current hsourceCurrent
                htargetNe.symm
          _ = _ := hsourceRow
      have hrestOrig : ∀ next ∈ rest,
          edited[next]?.getD [] =
            original[next]?.getD [] := by
        intro next hnext
        have hnextData := hTargets next (by simp [hnext])
        have hnextCurrent : next < current.length := by omega
        have hnextNe : next ≠ target := by
          intro heq
          subst next
          exact (List.nodup_cons.mp hNodup).1 hnext
        calc
          edited[next]?.getD [] =
              current[next]?.getD [] :=
            rationalColumnEliminateRowProgram_other_row
              column source target next current hnextCurrent
                hnextNe
          _ = _ := htargetRow next (by simp [hnext])
      have hrowEdited : ∀ row (hrow : row < edited.length),
          QL.size edited[row] ≤
            max (QLL.size original)
              (constant * (QLL.size original + 1) ^ exponent) := by
        intro row hrow
        have hrowCurrent : row < current.length := by
          rw [rationalColumnEliminateRowProgram_length] at hrow
          exact hrow
        by_cases heq : row = target
        · subst row
          have hcolumn : column < original[target].length := by
            simpa [List.getElem?_eq_getElem htargetData.1]
              using htargetData.2.1
          have hsize := hOneEdit original current column source
            target hsource htargetData.1 htargetCurrent
              hcolumn hsourceRow htargetOrig
          have hcell : QL.size edited[target] =
              QL.size (edited[target]?.getD []) := by
            rw [List.getElem?_eq_getElem hrow]
            rfl
          rw [hcell]
          exact hsize.trans (Nat.le_max_right _ _)
        · have hsame :=
            rationalColumnEliminateRowProgram_other_row
              column source target row current hrowCurrent heq
          rw [List.getElem?_eq_getElem hrow,
            List.getElem?_eq_getElem hrowCurrent] at hsame
          simp only [Option.getD_some] at hsame
          rw [hsame]
          exact hrowBound row hrowCurrent
      have hrestTargets : ∀ next ∈ rest,
          next < original.length ∧
          column < (original[next]?.getD []).length ∧
          next ≠ source := by
        intro next hnext
        exact hTargets next (by simp [hnext])
      have hrestNodup := (List.nodup_cons.mp hNodup).2
      change ∀ row
        (hrow : row <
          (foldWords rationalMatrixEliminationStepProgram.run
            (((column, source), edited), rest)).2.length),
          QL.size
            (foldWords rationalMatrixEliminationStepProgram.run
              (((column, source), edited), rest)).2[row] ≤ _
      exact ih edited hlen hsourceEdited hrestOrig hrowEdited
        hrestTargets hrestNodup

/-- Every prefix row of one distinct-target elimination pass has a
bound in the complete original matrix word. -/
theorem rationalMatrixEliminationFold_rows_bound :
    ∃ constant exponent : ℕ,
      ∀ (original : List (List ℚ))
        (column source : ℕ) (targets : List ℕ)
        (_hsource : source < original.length)
        (_hTargets : ∀ target ∈ targets,
          target < original.length ∧
          column < (original[target]?.getD []).length ∧
          target ≠ source)
        (_hNodup : targets.Nodup)
        (row : ℕ)
        (hrow : row <
          (foldWords rationalMatrixEliminationStepProgram.run
            (((column, source), original), targets)).2.length),
      QL.size
        (foldWords rationalMatrixEliminationStepProgram.run
          (((column, source), original), targets)).2[row] ≤
        max (QLL.size original)
          (constant * (QLL.size original + 1) ^ exponent) := by
  obtain ⟨constant, exponent, hOneEdit⟩ :=
    rationalColumnEliminateRowProgram_target_original_size
  refine ⟨constant, exponent, ?_⟩
  intro original column source targets hsource hTargets
    hNodup row hrow
  exact rationalMatrixEliminationFold_rows_bound_aux
    constant exponent hOneEdit original original column source
    targets hsource rfl rfl (by intro target _; rfl)
    (by
      intro readRow hread
      exact (rationalMatrixRowSize_le original readRow hread).trans
        (Nat.le_max_left _ _))
    hTargets hNodup row hrow

/-- The whole matrix after a distinct-target column pass has an
explicit source-word size bound. The only shape requirement is that
every selected target actually contains the selected column. -/
theorem rationalMatrixEliminationFold_matrix_bound :
    ∃ constant exponent : ℕ,
      ∀ (original : List (List ℚ))
        (column source : ℕ) (targets : List ℕ)
        (_hsource : source < original.length)
        (_hTargets : ∀ target ∈ targets,
          target < original.length ∧
          column < (original[target]?.getD []).length ∧
          target ≠ source)
        (_hNodup : targets.Nodup),
      QLL.size
        (foldWords rationalMatrixEliminationStepProgram.run
          (((column, source), original), targets)).2 ≤
        2 * (original.length *
          (max (QLL.size original)
            (constant * (QLL.size original + 1) ^ exponent) +
              1) + 1) := by
  obtain ⟨constant, exponent, hrows⟩ :=
    rationalMatrixEliminationFold_rows_bound
  refine ⟨constant, exponent, ?_⟩
  intro original column source targets hsource hTargets hNodup
  let result :=
    (foldWords rationalMatrixEliminationStepProgram.run
      (((column, source), original), targets)).2
  have hlength : result.length = original.length :=
    rationalMatrixEliminationFold_length
      column source original targets
  have hbound : ∀ row ∈ result,
      QL.size row ≤
        max (QLL.size original)
          (constant * (QLL.size original + 1) ^ exponent) := by
    intro row hmem
    obtain ⟨index, hindex, hget⟩ :=
      List.getElem_of_mem hmem
    rw [← hget]
    exact hrows original column source targets hsource hTargets
      hNodup index hindex
  have hsize := SymPlGH.listBitEncoding_size_le
    QL result
      (max (QLL.size original)
        (constant * (QLL.size original + 1) ^ exponent))
      hbound
  simpa only [hlength] using hsize

end SymPlGH.Complexity.Structured
