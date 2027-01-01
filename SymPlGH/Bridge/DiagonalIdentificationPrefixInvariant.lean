module

public import SymPlGH.Bridge.DiagonalIdentificationFoldCorrect

/-!
# Numeric prefix invariants for the identification fold

At every valid prefix the current row is the finite table of a
surjective map onto the distinct variables. Each printed route table
is a genuine permutation table from a width no larger than the
original physical scope. These facts support an explicit bit-size
cap without relying on the program's polynomial-time type alone.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity.TM2ThreadedListFold

/-- Each recorded route is bounded by the source width in both its
number of entries and every numeric coordinate. -/
def NumericRouteHistoryBound (source : ℕ)
    (history : List (List ℕ)) : Prop :=
  ∀ route ∈ history,
    route.length ≤ source ∧ ∀ value ∈ route, value < source

private theorem routeTable_bounded
    {width source : ℕ} (hle : width ≤ source)
    (route : Equiv.Perm (Fin width)) :
    (List.ofFn fun port : Fin width => (route port).val).length ≤
        source ∧
      ∀ value ∈
        List.ofFn (fun port : Fin width => (route port).val),
        value < source := by
  constructor
  · simpa only [List.length_ofFn] using hle
  · intro value hmem
    obtain ⟨port, rfl⟩ := List.mem_ofFn.mp hmem
    exact (route port).isLt.trans_le hle

private theorem historyBound_append_route
    {width source : ℕ} (hle : width ≤ source)
    (history : List (List ℕ))
    (hbound : NumericRouteHistoryBound source history)
    (route : Equiv.Perm (Fin width)) :
    NumericRouteHistoryBound source
      (history ++ [List.ofFn fun port : Fin width =>
        (route port).val]) := by
  intro row hrow
  rcases List.mem_append.mp hrow with hold | hnew
  · exact hbound row hold
  · have heq : row = List.ofFn
        (fun port : Fin width => (route port).val) := by
      simpa using hnew
    subst row
    exact routeTable_bounded hle route

/-- Exact typed state after any input-paid number of prefix markers.
The width falls by one per marker and the route history has exactly
that many tables. -/
theorem numericIdentification_prefixInvariant
    {source target : ℕ}
    (index : Fin source → Fin target)
    (hsurj : Function.Surjective index)
    (k : ℕ) (hk : k ≤ source - target) :
    ∃ (width : ℕ) (current : Fin width → Fin target)
      (history : List (List ℕ)),
      Function.Surjective current ∧
      width + k = source ∧ history.length = k ∧
      NumericRouteHistoryBound source history ∧
      stateAfter numericIdentificationFoldStepProgram.run
        ((target,
          List.ofFn (fun port : Fin source => (index port).val)),
          []) (List.replicate k ()) =
        ((target,
          List.ofFn (fun port : Fin width =>
            (current port).val)), history) := by
  induction k with
  | zero =>
      exact ⟨source, index, [], hsurj, by omega, rfl,
        by simp [NumericRouteHistoryBound], rfl⟩
  | succ k ih =>
      have hkPrev : k ≤ source - target := by omega
      obtain ⟨width, current, history, hcurrent,
        hwidth, hhistory, hbound, hstate⟩ := ih hkPrev
      have hle : target ≤ source := by
        simpa using Fintype.card_le_of_surjective index hsurj
      have hlt : target < width := by omega
      have htargetPos : 0 < target := by
        by_contra hzero
        have hzero' : target = 0 := by omega
        subst target
        exact (current ⟨0, by omega⟩).elim0
      cases width with
      | zero => omega
      | succ width =>
          cases width with
          | zero => omega
          | succ left =>
              obtain ⟨first, second, hne, hequal, hstep⟩ :=
                numericIdentificationFirstStepProgram_surjective
                  (left := left) current hlt
              let route :=
                deterministicReductionRoute left first second
              let reduced :=
                deterministicReducedIndex left target current
                  first second
              have hreduced : Function.Surjective reduced :=
                deterministicReducedIndex_surjective
                  left target current hcurrent first second
                    hne hequal
              let nextHistory := history ++
                [List.ofFn fun port : Fin (left + 2) =>
                  (route port).val]
              have hrouteBound : left + 2 ≤ source := by omega
              refine ⟨left + 1, reduced, nextHistory,
                hreduced, by omega, ?_,
                historyBound_append_route hrouteBound history
                  hbound route, ?_⟩
              · simp [nextHistory, hhistory]
              · rw [List.replicate_succ',
                  stateAfter_append_singleton]
                rw [hstate, numericIdentificationFoldStepProgram_run]
                have hactive : target <
                    (List.ofFn (fun port : Fin (left + 2) =>
                      (current port).val)).length := by
                  simpa only [List.length_ofFn] using hlt
                simp only [numericIdentificationFoldStep,
                  ite_eq_left hactive]
                rw [← numericIdentificationFirstStepProgram_run,
                  hstep]

end SymPlGH.Bridge
