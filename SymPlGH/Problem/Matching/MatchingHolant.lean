module

public import SymPlGH.Statement.Defs

/-!
# The Boolean matching palette in canonical Holant semantics

An exact-one signature sits at each graph vertex. A weighted equality
signature sits at each graph edge, joining its two incidence flags. The
palette is finite whenever the vertex degrees and edge weights are drawn
from finite lists. The identity below restricts its Holant sum to
consistent, one-edge-per-vertex assignments. It applies
to every well-formed raw code; planarity is not needed for this semantic
step.
-/

@[expose] public section

namespace SymPlGH.Problem.Matching

open SymPlGH.Statement
open scoped Classical
noncomputable section

/-- Exactly one of the ordered ports carries the selected colour. -/
def IsOneHot {arity : ℕ} (colours : Fin arity → Fin 2) : Prop :=
  (Finset.univ.filter (fun port => colours port = 1)).card = 1

/-- Every ordered port carries the same colour. -/
def IsUniform {arity : ℕ} (colours : Fin arity → Fin 2) : Prop :=
  ∀ i j, colours i = colours j

/-- The exact-one vertex signature, including the zero-arity case. -/
def oneHotSignature {K : Type} [CommSemiring K]
    (arity : ℕ) : Signature K 2 where
  arity := arity
  table colours := if IsOneHot colours then 1 else 0

/-- An edge has weight `weight` when selected, weight one when unselected,
and forbids different colours at its two incidence flags. -/
def weightedEdgeSignature {K : Type} [CommSemiring K]
    (weight : K) : Signature K 2 where
  arity := 2
  table colours :=
    if IsUniform colours then
      if colours 0 = 1 then weight else 1
    else 0

/-- A finite matching palette: the left list specifies allowed vertex
degrees and the right list supplies available edge weights. -/
def palette {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K) : Palette K 2 where
  left := degrees.map oneHotSignature
  right := weights.map weightedEdgeSignature

/-- The colours seen at the ordered ports of one row. -/
def rowColours {e : ℕ} (assignment : Fin e → Fin 2)
    (row : Row e) : Fin row.ports.length → Fin 2 :=
  fun port => assignment (row.ports.get port)

/-- An assignment selects exactly one incidence at each vertex and gives
both ends of every graph edge the same selection state. -/
def IsMatchingAssignment (code : RawCode)
    (assignment : Fin code.edgeCount → Fin 2) : Prop :=
  (∀ row ∈ code.left, IsOneHot (rowColours assignment row)) ∧
  (∀ row ∈ code.right, IsUniform (rowColours assignment row))

/-- Local equations sufficient for the exact matching interpretation of a
well-formed bipartite Holant code. They deliberately allow selected edges of
weight zero: the right equation only requires a zero for inconsistent ends. -/
structure LocalMatchingLaws {K : Type} [CommSemiring K]
    (palette : Palette K 2) (code : RawCode) : Prop where
  vertex : ∀ (assignment : Fin code.edgeCount → Fin 2)
      (row : Row code.edgeCount), row ∈ code.left →
      rowValue palette.left assignment row =
        if IsOneHot (rowColours assignment row) then 1 else 0
  edge : ∀ (assignment : Fin code.edgeCount → Fin 2)
      (row : Row code.edgeCount), row ∈ code.right →
      ¬IsUniform (rowColours assignment row) →
      rowValue palette.right assignment row = 0

/-- Under the local matching laws, only colourings selecting exactly one
incidence at every vertex and agreeing across every graph edge can contribute
to the actual `holant` sum. Each surviving term retains the product of its
edge weights. -/
theorem holant_eq_matching_assignments {K : Type} [CommSemiring K]
    (palette : Palette K 2) (code : RawCode)
    (laws : LocalMatchingLaws palette code) :
    holant palette code =
      ∑ assignment : Fin code.edgeCount → Fin 2,
        if IsMatchingAssignment code assignment then
          (code.right.map (rowValue palette.right assignment)).prod
        else 0 := by
  classical
  unfold holant
  apply Finset.sum_congr rfl
  intro assignment _
  by_cases hleft : ∀ row ∈ code.left,
      IsOneHot (rowColours assignment row)
  · have hleftProd :
        (code.left.map (rowValue palette.left assignment)).prod = 1 := by
      apply List.prod_eq_one
      intro value hvalue
      obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hvalue
      rw [laws.vertex assignment row hrow]
      simp [hleft row hrow]
    by_cases hright : ∀ row ∈ code.right,
        IsUniform (rowColours assignment row)
    · have hmatching : IsMatchingAssignment code assignment :=
        ⟨hleft, hright⟩
      simp [hmatching, hleftProd]
    · have hmatching : ¬IsMatchingAssignment code assignment :=
        fun h => hright h.2
      have hrightProd :
          (code.right.map (rowValue palette.right assignment)).prod = 0 := by
        push Not at hright
        obtain ⟨row, hrow, hnot⟩ := hright
        apply List.prod_eq_zero
        apply List.mem_map.mpr
        exact ⟨row, hrow, laws.edge assignment row hrow hnot⟩
      simp [hmatching, hleftProd, hrightProd]
  · have hmatching : ¬IsMatchingAssignment code assignment :=
      fun h => hleft h.1
    have hleftProd :
        (code.left.map (rowValue palette.left assignment)).prod = 0 := by
      push Not at hleft
      obtain ⟨row, hrow, hnot⟩ := hleft
      apply List.prod_eq_zero
      apply List.mem_map.mpr
      refine ⟨row, hrow, ?_⟩
      rw [laws.vertex assignment row hrow]
      simp [hnot]
    simp [hmatching, hleftProd]

end
end SymPlGH.Problem.Matching
