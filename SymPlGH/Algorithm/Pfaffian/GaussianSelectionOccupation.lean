module

public import SymPlGH.Algorithm.Pfaffian.GaussianCombinedMatchingExpansion

/-!
# Local and wire occupation of a perfect Gaussian edge selection

A perfect selected edge set in the combined local-and-wire family
covers every mode exactly once. At each mode, precisely one of the
local and wire families supplies that edge. This gives the Boolean
occupation mask to be compared with Fock state masks in the global
Berezin identity. The statement keeps parallel edge labels distinct.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian.Gaussian

open SymPlGH.Algorithm.Pfaffian
open scoped Classical

/-- A mode is covered by a selected local quadratic edge. -/
def SelectedLocalAt
    {K : Type} {m localCount wireCount : ℕ}
    (localEdges : Fin localCount → Edge K (2 * m))
    (selected : Finset (Fin (localCount + wireCount)))
    (mode : Fin (2 * m)) : Prop :=
  ∃ row : Fin localCount,
    Fin.castAdd wireCount row ∈ selected ∧
      (localEdges row).Incident mode

/-- A mode is covered by a selected structural wire edge. -/
def SelectedWireAt
    {K : Type} {m localCount wireCount : ℕ}
    (wireEdges : Fin wireCount → Edge K (2 * m))
    (selected : Finset (Fin (localCount + wireCount)))
    (mode : Fin (2 * m)) : Prop :=
  ∃ row : Fin wireCount,
    Fin.natAdd localCount row ∈ selected ∧
      (wireEdges row).Incident mode

/-- A selected local and a selected wire edge cannot touch the same
mode of a perfect combined selection. -/
theorem perfectSelection_local_wire_disjoint
    {K : Type} {m localCount wireCount : ℕ}
    (localEdges : Fin localCount → Edge K (2 * m))
    (wireEdges : Fin wireCount → Edge K (2 * m))
    (selected : Finset (Fin (localCount + wireCount)))
    (hperfect : IsPerfectSelection
      (combinedGaussianEdges localEdges wireEdges) selected)
    (mode : Fin (2 * m)) :
    ¬ (SelectedLocalAt localEdges selected mode ∧
       SelectedWireAt wireEdges selected mode) := by
  rintro ⟨⟨localRow, hlocal, hlocalIncident⟩,
    ⟨wire, hwire, hwireIncident⟩⟩
  obtain ⟨chosen, _, hunique⟩ := hperfect mode
  have hfirst : chosen =
      (⟨Fin.castAdd wireCount localRow, hlocal⟩ :
        {row : Fin (localCount + wireCount) // row ∈ selected}) :=
    (hunique (⟨Fin.castAdd wireCount localRow, hlocal⟩ :
      {row : Fin (localCount + wireCount) // row ∈ selected}) (by
      simpa [combinedGaussianEdges] using hlocalIncident)).symm
  have hsecond : chosen =
      (⟨Fin.natAdd localCount wire, hwire⟩ :
        {row : Fin (localCount + wireCount) // row ∈ selected}) :=
    (hunique (⟨Fin.natAdd localCount wire, hwire⟩ :
      {row : Fin (localCount + wireCount) // row ∈ selected}) (by
      simpa [combinedGaussianEdges] using hwireIncident)).symm
  have hcollision :
      (Fin.castAdd wireCount localRow : Fin (localCount + wireCount)) =
        Fin.natAdd localCount wire :=
    congrArg Subtype.val (hfirst.symm.trans hsecond)
  have hval := congrArg Fin.val hcollision
  simp at hval
  omega

/-- Every mode of a perfect combined selection is covered by one of
the two edge families. -/
theorem perfectSelection_local_or_wire
    {K : Type} {m localCount wireCount : ℕ}
    (localEdges : Fin localCount → Edge K (2 * m))
    (wireEdges : Fin wireCount → Edge K (2 * m))
    (selected : Finset (Fin (localCount + wireCount)))
    (hperfect : IsPerfectSelection
      (combinedGaussianEdges localEdges wireEdges) selected)
    (mode : Fin (2 * m)) :
    SelectedLocalAt localEdges selected mode ∨
      SelectedWireAt wireEdges selected mode := by
  obtain ⟨⟨row, hselected⟩, hincident, _⟩ := hperfect mode
  induction row using Fin.addCases with
  | left localRow =>
      left
      exact ⟨localRow, hselected,
        by simpa [combinedGaussianEdges] using hincident⟩
  | right wire =>
      right
      exact ⟨wire, hselected,
        by simpa [combinedGaussianEdges] using hincident⟩

/-- The local pairing covers exactly the modes left unoccupied by
structural wire edges. -/
theorem perfectSelection_local_iff_not_wire
    {K : Type} {m localCount wireCount : ℕ}
    (localEdges : Fin localCount → Edge K (2 * m))
    (wireEdges : Fin wireCount → Edge K (2 * m))
    (selected : Finset (Fin (localCount + wireCount)))
    (hperfect : IsPerfectSelection
      (combinedGaussianEdges localEdges wireEdges) selected)
    (mode : Fin (2 * m)) :
    SelectedLocalAt localEdges selected mode ↔
      ¬ SelectedWireAt wireEdges selected mode := by
  constructor
  · intro hlocal hwire
    exact perfectSelection_local_wire_disjoint
      localEdges wireEdges selected hperfect mode ⟨hlocal, hwire⟩
  · intro hnot
    rcases perfectSelection_local_or_wire
      localEdges wireEdges selected hperfect mode with hlocal | hwire
    · exact hlocal
    · exact False.elim (hnot hwire)

/-- The labelled-edge version of consecutive canonical wire cups. -/
def canonicalWireEdgeFamily
    {K : Type} (m : ℕ) (weight : Fin m → K) :
    Fin m → Edge K (2 * m) :=
  fun pair => {
    source := blockFirst pair
    target := blockSecond pair
    distinct := blockFirst_ne_second pair pair
    weight := weight pair
  }

/-- The labelled canonical cups are exactly the numeric records used
by the physical sparse-matrix producer. -/
theorem physicalGaussianEdges_canonicalWireEdgeFamily
    {K : Type} (m : ℕ) (weight : Fin m → K) :
    physicalGaussianEdges
      (canonicalWireEdgeFamily m weight) =
        canonicalWireEdges m weight := by
  simp [physicalGaussianEdges, canonicalWireEdges,
    canonicalWireEdgeFamily, blockFirst, blockSecond]

/-- The first mode of a pair is occupied by a selected canonical wire exactly when the pair is
    selected. -/
theorem selectedCanonicalWireAt_first_iff
    {K : Type} {m localCount : ℕ}
    (weight : Fin m → K)
    (selected : Finset (Fin (localCount + m)))
    (pair : Fin m) :
    SelectedWireAt (canonicalWireEdgeFamily m weight)
      selected (blockFirst pair) ↔
        Fin.natAdd localCount pair ∈ selected := by
  constructor
  · rintro ⟨row, hselected, hincident⟩
    rcases hincident with hfirst | hsecond
    · have hrow : pair = row :=
        blockFirst_injective (by
          simpa [canonicalWireEdgeFamily] using hfirst)
      simpa [hrow] using hselected
    · change blockFirst pair = blockSecond row at hsecond
      exact (blockFirst_ne_second pair row hsecond).elim
  · intro hselected
    exact ⟨pair, hselected, Or.inl rfl⟩

/-- The second mode of a pair is occupied by a selected canonical wire exactly when the pair is
    selected. -/
theorem selectedCanonicalWireAt_second_iff
    {K : Type} {m localCount : ℕ}
    (weight : Fin m → K)
    (selected : Finset (Fin (localCount + m)))
    (pair : Fin m) :
    SelectedWireAt (canonicalWireEdgeFamily m weight)
      selected (blockSecond pair) ↔
        Fin.natAdd localCount pair ∈ selected := by
  constructor
  · rintro ⟨row, hselected, hincident⟩
    rcases hincident with hfirst | hsecond
    · change blockSecond pair = blockFirst row at hfirst
      exact (blockSecond_ne_first pair row hfirst).elim
    · have hrow : pair = row :=
        blockSecond_injective (by
          simpa [canonicalWireEdgeFamily] using hsecond)
      simpa [hrow] using hselected
  · intro hselected
    exact ⟨pair, hselected, Or.inr rfl⟩

end SymPlGH.Algorithm.Pfaffian.Gaussian
