module

public import SymPlGH.Algorithm.Pfaffian.GaussianLocalMatchingSupport

/-!
# Disjoint local and wire labels of a Gaussian selection

Every combined labelled edge set splits uniquely into its local row
set and canonical wire-pair mask. The split preserves cardinality and
the perfect-matching cardinality law gives the expected number of
selected local pairs on the complement of the wire mask.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian.Gaussian

open SymPlGH.Algorithm.Pfaffian
open Finset
open scoped Classical

/-- Assemble disjoint local and canonical wire edge labels. -/
def assembleGaussianSelection
    {m localCount : ℕ}
    (localRows : Finset (Fin localCount))
    (wireMask : Finset (Fin m)) :
    Finset (Fin (localCount + m)) :=
  localRows.image (Fin.castAdd m) ∪
    wireMask.image (Fin.natAdd localCount)

/-- A local row lies in the assembled selection exactly when it lies in the local rows. -/
theorem mem_assembleGaussianSelection_local
    {m localCount : ℕ}
    (localRows : Finset (Fin localCount))
    (wireMask : Finset (Fin m))
    (row : Fin localCount) :
    Fin.castAdd m row ∈
      assembleGaussianSelection localRows wireMask ↔
        row ∈ localRows := by
  have hcross : ¬ ∃ pair ∈ wireMask,
      Fin.natAdd localCount pair = Fin.castAdd m row := by
    rintro ⟨pair, _, heq⟩
    have hval := congrArg Fin.val heq
    simp at hval
    omega
  simp [assembleGaussianSelection, hcross]

/-- A wire pair lies in the assembled selection exactly when it lies in the wire mask. -/
theorem mem_assembleGaussianSelection_wire
    {m localCount : ℕ}
    (localRows : Finset (Fin localCount))
    (wireMask : Finset (Fin m))
    (pair : Fin m) :
    Fin.natAdd localCount pair ∈
      assembleGaussianSelection localRows wireMask ↔
        pair ∈ wireMask := by
  have hcross : ¬ ∃ row ∈ localRows,
      Fin.castAdd m row = Fin.natAdd localCount pair := by
    rintro ⟨row, _, heq⟩
    have hval := congrArg Fin.val heq
    simp at hval
    omega
  simp [assembleGaussianSelection, hcross]

/-- The local rows of an assembled selection are the given local rows. -/
theorem selectedLocalRows_assembleGaussianSelection
    {m localCount : ℕ}
    (localRows : Finset (Fin localCount))
    (wireMask : Finset (Fin m)) :
    selectedLocalRows
      (assembleGaussianSelection localRows wireMask) =
        localRows := by
  ext row
  rw [selectedLocalRows_mem_iff,
    mem_assembleGaussianSelection_local]

/-- The wire pairs of an assembled selection are the given wire mask. -/
theorem selectedCanonicalWirePairs_assembleGaussianSelection
    {m localCount : ℕ}
    (localRows : Finset (Fin localCount))
    (wireMask : Finset (Fin m)) :
    selectedCanonicalWirePairs
      (assembleGaussianSelection localRows wireMask) =
        wireMask := by
  ext pair
  rw [selectedCanonicalWirePairs_mem_iff,
    mem_assembleGaussianSelection_wire]

/-- A selection is assembled from its local rows and its wire pairs. -/
theorem assembleGaussianSelection_projections
    {m localCount : ℕ}
    (selected : Finset (Fin (localCount + m))) :
    assembleGaussianSelection
      (selectedLocalRows selected)
      (selectedCanonicalWirePairs selected) = selected := by
  ext edge
  induction edge using Fin.addCases with
  | left row =>
      rw [mem_assembleGaussianSelection_local,
        selectedLocalRows_mem_iff]
  | right pair =>
      rw [mem_assembleGaussianSelection_wire,
        selectedCanonicalWirePairs_mem_iff]

end SymPlGH.Algorithm.Pfaffian.Gaussian
