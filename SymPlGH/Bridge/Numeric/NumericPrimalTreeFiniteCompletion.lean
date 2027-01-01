module

public import SymPlGH.Bridge.Numeric.NumericPrimalFirstCrossingCut
public import SymPlGH.Bridge.Numeric.NumericRawPrimalTreeSelectedProgram

/-!
# Finite completion of the primal first-crossing scan

For a finite row of vertex IDs, a cut-crossing condition ensures
that each scan grows the reached set until it contains the row.
The proof uses one physically supplied marker per row entry.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity.TM2ThreadedListFold

/-- Fresh-child extensions keep the reached IDs duplicate-free. -/
theorem NumericPrimalTreeChain.reached_nodup
    {endpoints : List (ℕ × ℕ)} {root : ℕ}
    {reached : List ℕ} {selected : List (ℕ × ℕ)}
    (history : NumericPrimalTreeChain endpoints root
      reached selected) : reached.Nodup := by
  induction history with
  | root => simp
  | extend parent previous hdart hedge hparent hchild ih =>
      exact ih.append (List.nodup_singleton _)
        (by simpa using hchild)

/-- If the root and each forward endpoint belong to a finite
vertex row, then so do all discovered IDs. -/
theorem NumericPrimalTreeChain.reached_subset
    {endpoints : List (ℕ × ℕ)} {root : ℕ}
    {reached : List ℕ} {selected : List (ℕ × ℕ)}
    (history : NumericPrimalTreeChain endpoints root
      reached selected)
    (vertices : List ℕ)
    (hroot : root ∈ vertices)
    (hchild : ∀ edge ∈ endpoints,
      edge.2 ∈ vertices) :
    ∀ value ∈ reached, value ∈ vertices := by
  induction history with
  | root =>
      intro value hvalue
      have hv : value = root := by simpa using hvalue
      subst value
      exact hroot
  | @extend reached selected child dart parent
      previous hdart hedge hparent hnew ih =>
      intro value hvalue
      rcases List.mem_append.mp hvalue with hold | hlast
      · exact ih value hold
      · have hvalueEq : value = child := by simpa using hlast
        subst value
        have hget : endpoints[dart]? = some (parent, child) := by
          simpa [List.getElem?_eq_getElem hdart] using hedge
        exact hchild (parent, child)
          (List.mem_of_getElem? hget)

/-- A guarded step never removes a reached vertex ID. -/
theorem numericPrimalTreeStep_reached_mono
    (state : NumericPrimalTreeState) (marker : Unit)
    {value : ℕ} (hvalue : value ∈ state.2.1) :
    value ∈ (numericPrimalTreeStep
      (state, marker)).2.1 := by
  cases h : numericPrimalFirstCrossingProgram.run
      (state.1, state.2.1) with
  | none => simpa only [numericPrimalTreeStep, h] using hvalue
  | some item =>
      rcases item with ⟨dart, parent, child⟩
      simpa only [numericPrimalTreeStep, h] using
        List.mem_append_left _ hvalue

/-- The complete marker fold preserves every initially reached ID. -/
theorem numericPrimalTreeFold_reached_mono
    (initial : NumericPrimalTreeState)
    (markers : List Unit) {value : ℕ}
    (hvalue : value ∈ initial.2.1) :
    value ∈ (stateAfter numericPrimalTreeStep
      initial markers).2.1 := by
  induction markers using List.reverseRecOn with
  | nil => exact hvalue
  | append_singleton consumed marker ih =>
      rw [stateAfter_append_singleton]
      exact numericPrimalTreeStep_reached_mono _ _ ih

/-- Every proper reached set containing the root has a physical
directed dart to a fresh vertex ID. -/
def NumericPrimalCutProperty
    (endpoints : List (ℕ × ℕ))
    (vertices : List ℕ) (root : ℕ) : Prop :=
  ∀ reached : List ℕ,
    root ∈ reached →
      (∃ value ∈ vertices, value ∉ reached) →
      ∃ edge ∈ endpoints,
        edge.1 ∈ reached ∧ edge.2 ∉ reached

/-- If a vertex remains absent after a marker prefix, every scan in
that prefix added one fresh vertex. -/
theorem numericPrimalTree_length_of_missing
    (endpoints : List (ℕ × ℕ))
    (vertices : List ℕ) (root target : ℕ)
    (hcut : NumericPrimalCutProperty
      endpoints vertices root)
    (htarget : target ∈ vertices)
    (markers : List Unit)
    (hmissing : target ∉
      (stateAfter numericPrimalTreeStep
        (endpoints, ([root], [])) markers).2.1) :
    (stateAfter numericPrimalTreeStep
      (endpoints, ([root], [])) markers).2.1.length =
      markers.length + 1 := by
  induction markers using List.reverseRecOn with
  | nil => rfl
  | append_singleton consumed marker ih =>
      let previous := stateAfter numericPrimalTreeStep
        (endpoints, ([root], [])) consumed
      have hpreviousMissing : target ∉ previous.2.1 := by
        intro hvalue
        apply hmissing
        rw [stateAfter_append_singleton]
        exact numericPrimalTreeStep_reached_mono
          previous marker hvalue
      have hpreviousRoot : root ∈ previous.2.1 :=
        numericPrimalTreeFold_reached_mono
          (endpoints, ([root], [])) consumed (by simp)
      obtain ⟨edge, hedge, hbefore, hafter⟩ :=
        hcut previous.2.1 hpreviousRoot
          ⟨target, htarget, hpreviousMissing⟩
      have hscan := numericPrimalFirstCrossingProgram_ne_none
        endpoints previous.2.1 edge hedge hbefore hafter
      have hfixed := numericPrimalTreeFold_endpoints
        (endpoints, ([root], [])) consumed
      have hlength := ih hpreviousMissing
      change previous.2.1.length = consumed.length + 1 at hlength
      rw [stateAfter_append_singleton]
      change (numericPrimalTreeStep
        (previous, marker)).2.1.length =
          (consumed ++ [marker]).length + 1
      cases hs : numericPrimalFirstCrossingProgram.run
          (endpoints, previous.2.1) with
      | none => exact (hscan hs).elim
      | some item =>
          rcases item with ⟨dart, parent, child⟩
          have hp : previous =
              (endpoints, (previous.2.1, previous.2.2)) :=
            Prod.ext hfixed rfl
          rw [hp]
          simp only [numericPrimalTreeStep, hs,
            List.length_append, List.length_cons]
          omega

end SymPlGH.Bridge
