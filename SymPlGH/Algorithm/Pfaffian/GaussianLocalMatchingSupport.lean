module

public import SymPlGH.Algorithm.Pfaffian.GaussianCanonicalCupModeMask

/-!
# Local matching on the complement of selected canonical cups

In a perfect selection of local quadratic edges and canonical wire
cups, a selected local edge cannot touch a wire-occupied mode. The
selected local edges cover every remaining mode exactly once. This
isolates the local perfect matching whose weight and intrinsic sign
must be compared with each regular Gaussian chart coefficient.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian.Gaussian

open SymPlGH.Algorithm.Pfaffian
open Finset
open scoped Classical

/-- Local edge labels included in a combined selection. -/
def selectedLocalRows
    {m localCount : ℕ}
    (selected : Finset (Fin (localCount + m))) :
    Finset (Fin localCount) :=
  Finset.univ.filter fun row =>
    Fin.castAdd m row ∈ selected

/-- A local row is selected exactly when its index among all rows is selected. -/
theorem selectedLocalRows_mem_iff
    {m localCount : ℕ}
    (selected : Finset (Fin (localCount + m)))
    (row : Fin localCount) :
    row ∈ selectedLocalRows selected ↔
      Fin.castAdd m row ∈ selected := by
  simp [selectedLocalRows]

/-- A selected local edge has both endpoints outside the selected
canonical wire mask. -/
theorem perfectSelection_selectedLocalEdge_avoids_wireMask
    {K : Type} {m localCount : ℕ}
    (localEdges : Fin localCount → Edge K (2 * m))
    (weight : Fin m → K)
    (selected : Finset (Fin (localCount + m)))
    (hperfect : IsPerfectSelection
      (combinedGaussianEdges localEdges
        (canonicalWireEdgeFamily m weight)) selected)
    (row : Fin localCount)
    (hrow : row ∈ selectedLocalRows selected) :
    canonicalPairIndex (localEdges row).source ∉
        selectedCanonicalWirePairs selected ∧
      canonicalPairIndex (localEdges row).target ∉
        selectedCanonicalWirePairs selected := by
  have hselected :=
    (selectedLocalRows_mem_iff selected row).1 hrow
  constructor
  · apply (perfectSelection_local_iff_pair_not_mem
      localEdges weight selected hperfect
        (localEdges row).source).1
    exact ⟨row, hselected, Or.inl rfl⟩
  · apply (perfectSelection_local_iff_pair_not_mem
      localEdges weight selected hperfect
        (localEdges row).target).1
    exact ⟨row, hselected, Or.inr rfl⟩

/-- Every mode outside the canonical wire mask belongs to one and
only one selected local edge. This is the local perfect matching on
the complement, expressed without reindexing that complement. -/
theorem perfectSelection_localRows_unique_on_complement
    {K : Type} {m localCount : ℕ}
    (localEdges : Fin localCount → Edge K (2 * m))
    (weight : Fin m → K)
    (selected : Finset (Fin (localCount + m)))
    (hperfect : IsPerfectSelection
      (combinedGaussianEdges localEdges
        (canonicalWireEdgeFamily m weight)) selected)
    (mode : Fin (2 * m))
    (hmode : canonicalPairIndex mode ∉
      selectedCanonicalWirePairs selected) :
    ∃! row : {row : Fin localCount //
        row ∈ selectedLocalRows selected},
      (localEdges row.val).Incident mode := by
  obtain ⟨row, hselected, hincident⟩ :=
    (perfectSelection_local_iff_pair_not_mem
      localEdges weight selected hperfect mode).2 hmode
  have hrow : row ∈ selectedLocalRows selected :=
    (selectedLocalRows_mem_iff selected row).2 hselected
  refine ⟨⟨row, hrow⟩, hincident, ?_⟩
  intro other hother
  obtain ⟨chosen, _, hunique⟩ := hperfect mode
  have hotherSelected :=
    (selectedLocalRows_mem_iff selected other.val).1 other.property
  have hfirst :
      (⟨Fin.castAdd m row, hselected⟩ :
        {edge : Fin (localCount + m) // edge ∈ selected}) =
      chosen :=
    hunique _ (by
      simpa [combinedGaussianEdges] using hincident)
  have hsecond :
      (⟨Fin.castAdd m other.val, hotherSelected⟩ :
        {edge : Fin (localCount + m) // edge ∈ selected}) =
      chosen :=
    hunique _ (by
      simpa [combinedGaussianEdges] using hother)
  have heq :
      (Fin.castAdd m row : Fin (localCount + m)) =
        Fin.castAdd m other.val :=
    congrArg Subtype.val (hfirst.trans hsecond.symm)
  apply Subtype.ext
  exact Fin.castAdd_injective localCount m heq.symm

/-- The local factor in each Pfaffian matching term is exactly the
product of the weights of its selected local edge labels. -/
theorem selectedLocalWeight_eq_product
    {K : Type} [CommMonoid K]
    {m localCount : ℕ}
    (localEdges : Fin localCount → Edge K (2 * m))
    (selected : Finset (Fin (localCount + m))) :
    (∏ row : Fin localCount,
      if Fin.castAdd m row ∈ selected then
        (localEdges row).weight else 1) =
      ∏ row ∈ selectedLocalRows selected,
        (localEdges row).weight := by
  rw [← Finset.prod_filter]
  rfl

end SymPlGH.Algorithm.Pfaffian.Gaussian
