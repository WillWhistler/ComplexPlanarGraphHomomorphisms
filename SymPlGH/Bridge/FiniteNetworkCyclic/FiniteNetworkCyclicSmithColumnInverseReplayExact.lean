module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithColumnInverseReplaySurjective
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithDenseSolution

/-!
# Exact solution-set recovery from a Smith inverse transcript

The coset and label replay laws together turn exact diagonal
solutions into exact original-coordinate solutions. Surjectivity
handles arbitrary output labels, rather than only replay images.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity.TM2ThreadedListFold

/-- The label projection of paired semantic replay is the ordinary
label transcript fold. -/
theorem inverseColumnReplayPairFold_labels
    (modulus : ℕ) (coset : CosetWord)
    (labels : List ℕ) (entries : List DensePivotReplayEntry) :
    (stateAfter
      (fun pair : (CosetWord × List ℕ) × DensePivotReplayEntry =>
        inverseColumnReplayPairStep modulus pair.1 pair.2)
      (coset, labels) entries).2 =
      stateAfter
        (fun pair : List ℕ × DensePivotReplayEntry =>
          inverseColumnReplayLabelStep modulus pair.1 pair.2)
        labels entries := by
  induction entries using List.reverseRecOn with
  | nil => rfl
  | @append_singleton previous entry ih =>
      rw [stateAfter_append_singleton,
        stateAfter_append_singleton]
      simp only [inverseColumnReplayPairStep]
      exact congrArg
        (fun prior => inverseColumnReplayLabelStep modulus prior entry)
          ih

/-- Physical replay membership at the label obtained by applying
the same complete transcript to a canonical diagonal label. -/
theorem inverseColumnReplaySourceFold_contains_labels_iff
    (modulus : ℕ) (coset : CosetWord)
    (hvalid : CosetValid modulus coset)
    (labels : List ℕ)
    (hlength : labels.length = coset.1)
    (hbound : ∀ value ∈ labels, value < modulus)
    (entries : List DensePivotReplayEntry)
    (hentries : ∀ entry ∈ entries,
      InverseColumnReplayEntryValid coset.1 entry) :
    CosetContains modulus
      ((inverseColumnReplaySourceFold modulus).run
        (coset, entries))
      (stateAfter
        (fun pair : List ℕ × DensePivotReplayEntry =>
          inverseColumnReplayLabelStep modulus pair.1 pair.2)
        labels entries) ↔
      CosetContains modulus coset labels := by
  have h := inverseColumnReplaySourceFold_contains_iff
    modulus coset hvalid labels hlength hbound entries hentries
  dsimp only at h
  rw [inverseColumnReplayPairFold_labels] at h
  exact h

/-- Exact diagonal membership and exact solution transport imply
exact membership of the replayed original-coordinate coset at every
numeric label list. -/
theorem inverseColumnReplaySourceFold_exact_solution
    (modulus : ℕ) (diagonal original : DenseSystemWord)
    (coset : CosetWord) (entries : List DensePivotReplayEntry)
    (hvalid : CosetValid modulus coset)
    (hwidth : coset.1 = original.1)
    (hentries : ∀ entry ∈ entries,
      InverseColumnReplayEntryValid coset.1 entry)
    (hdiagonal : ∀ labels : List ℕ,
      CosetContains modulus coset labels ↔
        DenseSystemSolution modulus diagonal labels)
    (htransport : ∀ labels : List ℕ,
      labels.length = coset.1 →
      (∀ value ∈ labels, value < modulus) →
      (DenseSystemSolution modulus diagonal labels ↔
        DenseSystemSolution modulus original
          (stateAfter
            (fun pair : List ℕ × DensePivotReplayEntry =>
              inverseColumnReplayLabelStep modulus pair.1 pair.2)
            labels entries)))
    (labels : List ℕ) :
    CosetContains modulus
      ((inverseColumnReplaySourceFold modulus).run
        (coset, entries)) labels ↔
      DenseSystemSolution modulus original labels := by
  by_cases hcanonical :
      labels.length = original.1 ∧
        ∀ value ∈ labels, value < modulus
  · obtain ⟨prior, hpriorLength, hpriorBound, hlabel⟩ :=
      inverseColumnReplayLabels_surjective
        modulus coset.1 hvalid.1 entries hentries labels
          (hcanonical.1.trans hwidth.symm) hcanonical.2
    have hmembership :=
      inverseColumnReplaySourceFold_contains_labels_iff
        modulus coset hvalid prior hpriorLength hpriorBound
          entries hentries
    have hsolution := htransport prior hpriorLength hpriorBound
    rw [hlabel] at hmembership hsolution
    exact hmembership.trans ((hdiagonal prior).trans hsolution)
  · obtain ⟨hreplayValid, hreplayWidth⟩ :=
      inverseColumnReplaySourceFold_valid modulus coset
        entries hvalid hentries
    constructor
    · intro hmember
      exact False.elim (hcanonical
        ⟨hmember.2.1.trans (hreplayWidth.trans hwidth),
          hmember.2.2.1⟩)
    · intro hsolution
      exact False.elim (hcanonical
        ⟨hsolution.2.1, hsolution.2.2.1⟩)

/-- A canonical diagonal system and the original matrix have
solutions simultaneously under a valid bijective transcript. -/
theorem inverseColumnReplay_exists_solution_iff
    (modulus : ℕ) (diagonal original : DenseSystemWord)
    (coset : CosetWord) (entries : List DensePivotReplayEntry)
    (hvalid : CosetValid modulus coset)
    (hdiagonalWidth : diagonal.1 = coset.1)
    (horiginalWidth : coset.1 = original.1)
    (hentries : ∀ entry ∈ entries,
      InverseColumnReplayEntryValid coset.1 entry)
    (htransport : ∀ labels : List ℕ,
      labels.length = coset.1 →
      (∀ value ∈ labels, value < modulus) →
      (DenseSystemSolution modulus diagonal labels ↔
        DenseSystemSolution modulus original
          (stateAfter
            (fun pair : List ℕ × DensePivotReplayEntry =>
              inverseColumnReplayLabelStep modulus pair.1 pair.2)
            labels entries))) :
    (∃ labels : List ℕ,
      DenseSystemSolution modulus diagonal labels) ↔
      ∃ labels : List ℕ,
        DenseSystemSolution modulus original labels := by
  constructor
  · rintro ⟨labels, hsolution⟩
    let result := stateAfter
      (fun pair : List ℕ × DensePivotReplayEntry =>
        inverseColumnReplayLabelStep modulus pair.1 pair.2)
      labels entries
    exact ⟨result,
      (htransport labels
        (hsolution.2.1.trans hdiagonalWidth)
        hsolution.2.2.1).1 hsolution⟩
  · rintro ⟨labels, hsolution⟩
    obtain ⟨prior, hlength, hbound, hlabel⟩ :=
      inverseColumnReplayLabels_surjective modulus coset.1
        hvalid.1 entries hentries labels
          (hsolution.2.1.trans horiginalWidth.symm)
          hsolution.2.2.1
    refine ⟨prior, ?_⟩
    have h := htransport prior hlength hbound
    rw [hlabel] at h
    exact h.2 hsolution

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
