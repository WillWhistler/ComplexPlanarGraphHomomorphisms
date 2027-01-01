module

public import SymPlGH.Algorithm.Pfaffian.MatchingSelectionProperties

/-!
# Realising a perfect labelled-edge selection as an ordered pairing

Given `m` selected edges with exactly one incident edge at each of the
`2*m` vertices, enumerate the selected edge identities. Their source and
target endpoints give a vertex permutation and hence an ordered matching
in the Pfaffian expansion. No planarity or edge weights enter this step.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open Finset
open scoped Classical

/-- The endpoint indicated by a pair index and a zero/one endpoint bit. -/
def selectedEndpoint {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m)) (choice : Fin m → Fin e)
    (position : Fin m × Fin 2) : Fin (2 * m) :=
  if position.2 = 0 then (edges (choice position.1)).source
  else (edges (choice position.1)).target

/-- Slot `0` of pair `i` is the source of the chosen edge. -/
@[simp] theorem selectedEndpoint_zero {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m)) (choice : Fin m → Fin e)
    (i : Fin m) :
    selectedEndpoint edges choice (i, 0) = (edges (choice i)).source := by
  simp [selectedEndpoint]

/-- Slot `1` of pair `i` is the target of the chosen edge. -/
@[simp] theorem selectedEndpoint_one {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m)) (choice : Fin m → Fin e)
    (i : Fin m) :
    selectedEndpoint edges choice (i, 1) = (edges (choice i)).target := by
  simp [selectedEndpoint]

/-- The endpoint map of a perfect selected edge set, before choosing any
ordering of its edge identities. -/
def perfectSelectionEndpoint {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (selected : Finset (Fin e))
    (position : {edge : Fin e // edge ∈ selected} × Fin 2) :
    Fin (2 * m) :=
  if position.2 = 0 then (edges position.1.val).source
  else (edges position.1.val).target

/-- The endpoints of the edges of a perfect selection cover each vertex exactly once. -/
theorem perfectSelectionEndpoint_bijective {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (selected : Finset (Fin e))
    (hperfect : IsPerfectSelection edges selected) :
    Function.Bijective (perfectSelectionEndpoint edges selected) := by
  constructor
  · rintro ⟨edge, bit⟩ ⟨other, otherBit⟩ heq
    have hfirst : (edges edge.val).Incident
        (perfectSelectionEndpoint edges selected (edge, bit)) := by
      by_cases h : bit = 0
      · exact Or.inl (by simp [perfectSelectionEndpoint, h])
      · exact Or.inr (by simp [perfectSelectionEndpoint, h])
    have hsecond : (edges other.val).Incident
        (perfectSelectionEndpoint edges selected (edge, bit)) := by
      rw [heq]
      by_cases h : otherBit = 0
      · exact Or.inl (by simp [perfectSelectionEndpoint, h])
      · exact Or.inr (by simp [perfectSelectionEndpoint, h])
    obtain ⟨unique, _, hunique⟩ := hperfect
      (perfectSelectionEndpoint edges selected (edge, bit))
    have hedge : edge = other :=
      (hunique edge hfirst).trans (hunique other hsecond).symm
    subst other
    suffices bit = otherBit by cases this; rfl
    fin_cases bit <;> fin_cases otherBit
    · rfl
    · exfalso
      exact (edges edge.val).distinct
        (by simpa [perfectSelectionEndpoint] using heq)
    · exfalso
      exact (edges edge.val).distinct
        (by simpa [perfectSelectionEndpoint] using heq.symm)
    · rfl
  · intro vertex
    obtain ⟨edge, hincident, _⟩ := hperfect vertex
    rcases hincident with hsource | htarget
    · exact ⟨(edge, 0), by simpa [perfectSelectionEndpoint] using hsource.symm⟩
    · exact ⟨(edge, 1), by simpa [perfectSelectionEndpoint] using htarget.symm⟩

/-- Every perfect selected edge set on `2*m` vertices has exactly `m`
labelled edges. -/
theorem perfectSelection_card {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (selected : Finset (Fin e))
    (hperfect : IsPerfectSelection edges selected) :
    selected.card = m := by
  classical
  let endpointEquiv :
      ({edge : Fin e // edge ∈ selected} × Fin 2) ≃ Fin (2 * m) :=
    Equiv.ofBijective (perfectSelectionEndpoint edges selected)
      (perfectSelectionEndpoint_bijective edges selected hperfect)
  have hcard := Fintype.card_congr endpointEquiv
  simp only [Fintype.card_prod, Fintype.card_coe,
    Fintype.card_fin] at hcard
  omega

end SymPlGH.Algorithm.Pfaffian
