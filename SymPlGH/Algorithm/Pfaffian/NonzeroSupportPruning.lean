module

public import SymPlGH.Algorithm.Pfaffian.MinimalHomogeneousSupport

/-!
# Bounded deletion sweeps for a nonzero finite-support query

Each sweep asks whether deleting one labelled coordinate preserves a
nonzero value. It deletes exactly when the answer stays nonzero. After
at most `e + 1` sweeps over `e` labels, every retained coordinate is
necessary. This algorithmic lemma makes no algebraic assumption on the
query; homogeneity is used afterward to identify a perfect matching.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open Finset
open scoped Classical

noncomputable section

/-- Delete one edge from the allowed set unless the value becomes zero without it. -/
def pruneNonzeroStep {K : Type} [Zero K]
    {e : ℕ} (value : Finset (Fin e) → K)
    (allowed : Finset (Fin e)) (edge : Fin e) :
    Finset (Fin e) :=
  if value (allowed.erase edge) = 0 then
    allowed else allowed.erase edge

/-- One sweep of `pruneNonzeroStep` over all edges. -/
def pruneNonzeroSweep {K : Type} [Zero K]
    {e : ℕ} (value : Finset (Fin e) → K)
    (allowed : Finset (Fin e)) : Finset (Fin e) :=
  (List.finRange e).foldl (pruneNonzeroStep value) allowed

/-- `e + 1` deletion sweeps of `pruneNonzeroSweep` from the allowed set. -/
def pruneNonzeroRounds {K : Type} [Zero K]
    {e : ℕ} (value : Finset (Fin e) → K)
    (allowed : Finset (Fin e)) : Finset (Fin e) :=
  (pruneNonzeroSweep value)^[e + 1] allowed

private theorem pruneNonzeroStep_subset
    {K : Type} [Zero K] {e : ℕ}
    (value : Finset (Fin e) → K)
    (allowed : Finset (Fin e)) (edge : Fin e) :
    pruneNonzeroStep value allowed edge ⊆ allowed := by
  unfold pruneNonzeroStep
  split_ifs
  · exact Subset.rfl
  · exact erase_subset edge allowed

private theorem pruneNonzeroStep_nonzero
    {K : Type} [Zero K] {e : ℕ}
    (value : Finset (Fin e) → K)
    (allowed : Finset (Fin e)) (edge : Fin e)
    (h : value allowed ≠ 0) :
    value (pruneNonzeroStep value allowed edge) ≠ 0 := by
  unfold pruneNonzeroStep
  split_ifs with hzero
  · exact h
  · exact hzero

private theorem pruneFold_subset
    {K : Type} [Zero K] {e : ℕ}
    (value : Finset (Fin e) → K)
    (entries : List (Fin e))
    (allowed : Finset (Fin e)) :
    entries.foldl (pruneNonzeroStep value) allowed ⊆ allowed := by
  induction entries generalizing allowed with
  | nil => exact Subset.rfl
  | cons edge rest ih =>
      exact (ih (pruneNonzeroStep value allowed edge)).trans
        (pruneNonzeroStep_subset value allowed edge)

private theorem pruneFold_nonzero
    {K : Type} [Zero K] {e : ℕ}
    (value : Finset (Fin e) → K)
    (entries : List (Fin e))
    (allowed : Finset (Fin e))
    (h : value allowed ≠ 0) :
    value (entries.foldl
      (pruneNonzeroStep value) allowed) ≠ 0 := by
  induction entries generalizing allowed with
  | nil => exact h
  | cons edge rest ih =>
      exact ih (pruneNonzeroStep value allowed edge)
        (pruneNonzeroStep_nonzero value allowed edge h)

/-- A pruning sweep returns a subset of the allowed set. -/
theorem pruneNonzeroSweep_subset
    {K : Type} [Zero K] {e : ℕ}
    (value : Finset (Fin e) → K)
    (allowed : Finset (Fin e)) :
    pruneNonzeroSweep value allowed ⊆ allowed :=
  pruneFold_subset value (List.finRange e) allowed

/-- A pruning sweep returns a set of nonzero value. -/
theorem pruneNonzeroSweep_nonzero
    {K : Type} [Zero K] {e : ℕ}
    (value : Finset (Fin e) → K)
    (allowed : Finset (Fin e))
    (h : value allowed ≠ 0) :
    value (pruneNonzeroSweep value allowed) ≠ 0 :=
  pruneFold_nonzero value (List.finRange e) allowed h

private theorem pruneFold_eq_self_step
    {K : Type} [Zero K] {e : ℕ}
    (value : Finset (Fin e) → K)
    (entries : List (Fin e))
    (allowed : Finset (Fin e))
    (h : entries.foldl (pruneNonzeroStep value) allowed = allowed) :
    ∀ edge ∈ entries,
      pruneNonzeroStep value allowed edge = allowed := by
  induction entries generalizing allowed with
  | nil => simp
  | cons first rest ih =>
      have hfirstSubset :=
        pruneNonzeroStep_subset value allowed first
      have hrestSubset :=
        pruneFold_subset value rest
          (pruneNonzeroStep value allowed first)
      have hfirst :
          pruneNonzeroStep value allowed first = allowed := by
        have h' :
            rest.foldl (pruneNonzeroStep value)
              (pruneNonzeroStep value allowed first) =
              allowed := by
          simpa only [List.foldl_cons] using h
        apply Finset.Subset.antisymm hfirstSubset
        calc
          allowed = rest.foldl (pruneNonzeroStep value)
              (pruneNonzeroStep value allowed first) := h'.symm
          _ ⊆ pruneNonzeroStep value allowed first := hrestSubset
      have hrest :
          rest.foldl (pruneNonzeroStep value) allowed =
            allowed := by
        simpa [hfirst] using h
      intro edge hedge
      rcases List.mem_cons.mp hedge with rfl | hmem
      · exact hfirst
      · exact ih allowed hrest edge hmem

/-- A stable sweep has queried every retained edge and found its
deletion would make the value zero. -/
theorem pruneNonzeroSweep_fixed_minimal
    {K : Type} [Zero K] {e : ℕ}
    (value : Finset (Fin e) → K)
    (allowed : Finset (Fin e))
    (hfixed : pruneNonzeroSweep value allowed = allowed) :
    ∀ edge ∈ allowed,
      value (allowed.erase edge) = 0 := by
  intro edge hedge
  have hstep := pruneFold_eq_self_step value
    (List.finRange e) allowed hfixed edge
      (by simp)
  by_contra hnonzero
  have herase : allowed.erase edge = allowed := by
    simpa [pruneNonzeroStep, hnonzero] using hstep
  have hnot : edge ∉ allowed.erase edge := by simp
  rw [herase] at hnot
  exact hnot hedge

private theorem pruneNonzeroSweep_strict_card
    {K : Type} [Zero K] {e : ℕ}
    (value : Finset (Fin e) → K)
    (allowed : Finset (Fin e))
    (hchange : pruneNonzeroSweep value allowed ≠ allowed) :
    (pruneNonzeroSweep value allowed).card < allowed.card :=
  Finset.card_lt_card
    ((Finset.ssubset_iff_subset_ne).mpr
      ⟨pruneNonzeroSweep_subset value allowed, hchange⟩)

private theorem pruneNonzeroSweep_iterate_fixed_of_card_lt
    {K : Type} [Zero K] {e : ℕ}
    (value : Finset (Fin e) → K)
    (n : ℕ) :
    ∀ allowed : Finset (Fin e), allowed.card < n →
      pruneNonzeroSweep value
        ((pruneNonzeroSweep value)^[n] allowed) =
        (pruneNonzeroSweep value)^[n] allowed := by
  induction n with
  | zero =>
      intro allowed hcard
      omega
  | succ n ih =>
      intro allowed hcard
      by_cases hfixed : pruneNonzeroSweep value allowed = allowed
      · rw [Function.iterate_fixed hfixed (n + 1)]
        exact hfixed
      · have hdecrease :=
          pruneNonzeroSweep_strict_card value allowed hfixed
        have hnext :
            (pruneNonzeroSweep value allowed).card < n := by
          omega
        simpa only [Function.iterate_succ_apply] using
          ih (pruneNonzeroSweep value allowed) hnext

/-- The result of the pruning rounds is fixed by a further sweep. -/
theorem pruneNonzeroRounds_fixed
    {K : Type} [Zero K] {e : ℕ}
    (value : Finset (Fin e) → K)
    (allowed : Finset (Fin e)) :
    pruneNonzeroSweep value
      (pruneNonzeroRounds value allowed) =
      pruneNonzeroRounds value allowed := by
  apply pruneNonzeroSweep_iterate_fixed_of_card_lt value (e + 1)
  have hcard : allowed.card ≤ e := by
    simpa using Finset.card_le_univ allowed
  omega

/-- Pruning keeps the value nonzero. -/
theorem pruneNonzeroRounds_nonzero
    {K : Type} [Zero K] {e : ℕ}
    (value : Finset (Fin e) → K)
    (allowed : Finset (Fin e))
    (h : value allowed ≠ 0) :
    value (pruneNonzeroRounds value allowed) ≠ 0 := by
  unfold pruneNonzeroRounds
  induction e + 1 with
  | zero => exact h
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact pruneNonzeroSweep_nonzero value _ ih

/-- After pruning, removing any further edge makes the value zero. -/
theorem pruneNonzeroRounds_minimal
    {K : Type} [Zero K] {e : ℕ}
    (value : Finset (Fin e) → K)
    (allowed : Finset (Fin e)) :
    ∀ edge ∈ pruneNonzeroRounds value allowed,
      value ((pruneNonzeroRounds value allowed).erase edge) = 0 :=
  pruneNonzeroSweep_fixed_minimal value _
    (pruneNonzeroRounds_fixed value allowed)

end
end SymPlGH.Algorithm.Pfaffian
