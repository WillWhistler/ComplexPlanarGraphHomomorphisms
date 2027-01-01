module

public import SymPlGH.Bridge.Numeric.NumericPrimalTreeStepProgram

/-!
# Prefix certificates for numeric primal-tree growth

The selected row records the physical dart used to reach each new
vertex. Its construction order is the reached-vertex order after the
root. Each parent endpoint is already reached when its dart is chosen.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity.TM2ThreadedListFold

/-- Construction history of a primal tree rooted at one numeric vertex.
Each extension stores the dart and child ID, with its parent in the
previous reached row. -/
inductive NumericPrimalTreeChain
    (endpoints : List (ℕ × ℕ)) (root : ℕ) :
    List ℕ → List (ℕ × ℕ) → Prop where
  | root : NumericPrimalTreeChain endpoints root [root] []
  | extend {reached : List ℕ}
      {selected : List (ℕ × ℕ)}
      {child dart : ℕ}
      (parent : ℕ)
      (previous : NumericPrimalTreeChain endpoints root
        reached selected)
      (hdart : dart < endpoints.length)
      (hedge : endpoints[dart]?.getD (0, 0) = (parent, child))
      (hparent : parent ∈ reached)
      (hchild : child ∉ reached) :
      NumericPrimalTreeChain endpoints root
        (reached ++ [child])
        (selected ++ [(child, dart)])

/-- One guarded scan extends the construction history exactly when it
finds a reached-to-new dart. -/
theorem NumericPrimalTreeChain.step
    {endpoints : List (ℕ × ℕ)} {root : ℕ}
    {reached : List ℕ} {selected : List (ℕ × ℕ)}
    (history : NumericPrimalTreeChain endpoints root
      reached selected) (marker : Unit) :
    NumericPrimalTreeChain endpoints root
      (numericPrimalTreeStep
        ((endpoints, (reached, selected)), marker)).2.1
      (numericPrimalTreeStep
        ((endpoints, (reached, selected)), marker)).2.2 := by
  cases h : numericPrimalFirstCrossingProgram.run
      (endpoints, reached) with
  | none =>
      simpa only [numericPrimalTreeStep, h] using history
  | some item =>
      rcases item with ⟨dart, parent, child⟩
      obtain ⟨hdart, hedge, hparent, hchild⟩ :=
        numericPrimalFirstCrossingProgram_some
          endpoints reached dart (parent, child) h
      simpa only [numericPrimalTreeStep, h] using
        NumericPrimalTreeChain.extend parent history
          hdart hedge hparent hchild

/-- Every prefix of the scan preserves the endpoint row and a complete
construction history from the chosen root. -/
theorem numeric_primal_tree_prefix_chain
    (endpoints : List (ℕ × ℕ)) (root : ℕ)
    (markers : List Unit) :
    let result := stateAfter numericPrimalTreeStep
      (endpoints, ([root], [])) markers
    result.1 = endpoints ∧
      NumericPrimalTreeChain endpoints root
        result.2.1 result.2.2 := by
  induction markers using List.reverseRecOn with
  | nil =>
      exact ⟨rfl, NumericPrimalTreeChain.root⟩
  | append_singleton consumed marker ih =>
      rw [stateAfter_append_singleton]
      let previous := stateAfter numericPrimalTreeStep
        (endpoints, ([root], [])) consumed
      rcases ih with ⟨hendpoints, hhistory⟩
      change (numericPrimalTreeStep (previous, marker)).1 = endpoints ∧
        NumericPrimalTreeChain endpoints root
          (numericPrimalTreeStep (previous, marker)).2.1
          (numericPrimalTreeStep (previous, marker)).2.2
      have hp : previous =
          (endpoints, (previous.2.1, previous.2.2)) :=
        Prod.ext hendpoints rfl
      constructor
      · exact (numericPrimalTreeStep_endpoints previous marker).trans hendpoints
      · rw [hp]
        exact hhistory.step marker

/-- The reached row contains the root followed by exactly the child
IDs in selection order. -/
theorem NumericPrimalTreeChain.reached_eq
    {endpoints : List (ℕ × ℕ)} {root : ℕ}
    {reached : List ℕ} {selected : List (ℕ × ℕ)}
    (history : NumericPrimalTreeChain endpoints root
      reached selected) :
    reached = root :: selected.map Prod.fst := by
  induction history with
  | root => rfl
  | extend parent previous hdart hedge hparent hchild ih =>
      simp [ih]

end SymPlGH.Bridge
