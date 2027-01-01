module

public import SymPlGH.Problem.Bipartite.BipartiteColoring
public import SymPlGH.Statement.PlaneGraphEdgewiseReverse

/-!
# Numbering the two shores of a properly coloured GH graph

The left and right vertex sets are complementary finite subsets of the
public vertex range. Mathlib's sorted finite-set equivalence numbers
each shore consecutively. This retains isolated vertices and gives a
bijection with the original vertex set.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open scoped Classical

noncomputable section

/-- The vertices on the left shore of a proper colouring. -/
def leftVertexSet (input : PlaneGraphInput)
    (side : Fin input.val.vertices → Bool) :
    Finset (Fin input.val.vertices) :=
  Finset.univ.filter (fun vertex => side vertex = false)

/-- The number of left vertices. -/
def leftVertexCount (input : PlaneGraphInput)
    (side : Fin input.val.vertices → Bool) : ℕ :=
  (leftVertexSet input side).card

/-- The number of right vertices. -/
def rightVertexCount (input : PlaneGraphInput)
    (side : Fin input.val.vertices → Bool) : ℕ :=
  (leftVertexSet input side)ᶜ |>.card

/-- Ordered numbering of both shores, viewed as a bijection onto the
ordinary public vertex set. -/
def shoreNumbering (input : PlaneGraphInput)
    (side : Fin input.val.vertices → Bool) :
    (Fin (leftVertexCount input side) ⊕
      Fin (rightVertexCount input side)) ≃
        Fin input.val.vertices :=
  finSumEquivOfFinset (s := leftVertexSet input side) rfl rfl

/-- The inverse numbering records the shore tag of every vertex. -/
def shoreTag (input : PlaneGraphInput)
    (side : Fin input.val.vertices → Bool) :
    Fin input.val.vertices →
      Fin (leftVertexCount input side) ⊕
        Fin (rightVertexCount input side) :=
  (shoreNumbering input side).symm

/-- The shore numbering sends each left vertex to a vertex on the `false` side. -/
theorem shoreNumbering_left (input : PlaneGraphInput)
    (side : Fin input.val.vertices → Bool)
    (vertex : Fin (leftVertexCount input side)) :
    side (shoreNumbering input side (Sum.inl vertex)) = false := by
  have hmem : shoreNumbering input side (Sum.inl vertex) ∈
      leftVertexSet input side := by
    change (leftVertexSet input side).orderEmbOfFin rfl vertex ∈
      leftVertexSet input side
    exact (leftVertexSet input side).orderEmbOfFin_mem rfl vertex
  simpa [leftVertexSet] using hmem

/-- The shore numbering sends each right vertex to a vertex on the `true` side. -/
theorem shoreNumbering_right (input : PlaneGraphInput)
    (side : Fin input.val.vertices → Bool)
    (vertex : Fin (rightVertexCount input side)) :
    side (shoreNumbering input side (Sum.inr vertex)) = true := by
  have hmem : shoreNumbering input side (Sum.inr vertex) ∈
      (leftVertexSet input side)ᶜ := by
    change ((leftVertexSet input side)ᶜ).orderEmbOfFin rfl vertex ∈
      (leftVertexSet input side)ᶜ
    exact ((leftVertexSet input side)ᶜ).orderEmbOfFin_mem rfl vertex
  have hnot : side (shoreNumbering input side (Sum.inr vertex)) ≠ false := by
    simpa [leftVertexSet] using hmem
  cases hside : side (shoreNumbering input side (Sum.inr vertex)) <;>
    simp_all

/-- A false shore bit yields a left numbered vertex. -/
theorem shoreTag_left (input : PlaneGraphInput)
    (side : Fin input.val.vertices → Bool)
    (vertex : Fin input.val.vertices)
    (hside : side vertex = false) :
    ∃ indexed, shoreTag input side vertex = Sum.inl indexed := by
  cases htag : shoreTag input side vertex with
  | inl indexed => exact ⟨indexed, rfl⟩
  | inr indexed =>
      have heq : shoreNumbering input side (Sum.inr indexed) = vertex := by
        exact (shoreNumbering input side).apply_symm_apply vertex ▸
          congrArg (shoreNumbering input side) htag.symm
      have hright := shoreNumbering_right input side indexed
      rw [heq, hside] at hright
      cases hright

/-- A true shore bit yields a right numbered vertex. -/
theorem shoreTag_right (input : PlaneGraphInput)
    (side : Fin input.val.vertices → Bool)
    (vertex : Fin input.val.vertices)
    (hside : side vertex = true) :
    ∃ indexed, shoreTag input side vertex = Sum.inr indexed := by
  cases htag : shoreTag input side vertex with
  | inr indexed => exact ⟨indexed, rfl⟩
  | inl indexed =>
      have heq : shoreNumbering input side (Sum.inl indexed) = vertex := by
        exact (shoreNumbering input side).apply_symm_apply vertex ▸
          congrArg (shoreNumbering input side) htag.symm
      have hleft := shoreNumbering_left input side indexed
      rw [heq, hside] at hleft
      cases hleft

/-- Whether an edge must be reversed so that it runs from left to right: when its source is on the
    right. -/
def edgeFlip (input : PlaneGraphInput)
    (side : Fin input.val.vertices → Bool) :
    Fin input.val.edges.length → Bool :=
  fun edge => side ((input.val.toGraph
    (Classical.choose input.property)).src edge)

/-- The graph with its edges reoriented from left to right. -/
def orientedGraph (input : PlaneGraphInput)
    (side : Fin input.val.vertices → Bool) :
    MultiGraph (Fin input.val.vertices)
      (Fin input.val.edges.length) :=
  (input.val.toGraph
    (Classical.choose input.property)).reorient (edgeFlip input side)

/-- For a proper side assignment, every oriented edge starts on side false. -/
theorem orientedGraph_src_false (input : PlaneGraphInput)
    (side : Fin input.val.vertices → Bool)
    (hproper : IsProperSide input side)
    (edge : Fin input.val.edges.length) :
    side ((orientedGraph input side).src edge) = false := by
  have h := hproper edge
  change side ((input.val.toGraph
    (Classical.choose input.property)).src edge) ≠
    side ((input.val.toGraph
      (Classical.choose input.property)).dst edge) at h
  unfold orientedGraph edgeFlip MultiGraph.reorient
  cases hsrc : side ((input.val.toGraph
      (Classical.choose input.property)).src edge) <;>
    cases hdst : side ((input.val.toGraph
      (Classical.choose input.property)).dst edge) <;>
    simp_all

/-- For a proper side assignment, every oriented edge ends on side true. -/
theorem orientedGraph_dst_true (input : PlaneGraphInput)
    (side : Fin input.val.vertices → Bool)
    (hproper : IsProperSide input side)
    (edge : Fin input.val.edges.length) :
    side ((orientedGraph input side).dst edge) = true := by
  have h := hproper edge
  change side ((input.val.toGraph
    (Classical.choose input.property)).src edge) ≠
    side ((input.val.toGraph
      (Classical.choose input.property)).dst edge) at h
  unfold orientedGraph edgeFlip MultiGraph.reorient
  cases hsrc : side ((input.val.toGraph
      (Classical.choose input.property)).src edge) <;>
    cases hdst : side ((input.val.toGraph
      (Classical.choose input.property)).dst edge) <;>
    simp_all

/-- The number of a left vertex, and zero for a right vertex. -/
def leftTagNumber {left right : ℕ} :
    Fin left ⊕ Fin right → ℕ
  | Sum.inl vertex => vertex.val
  | Sum.inr _ => 0

/-- The number of a right vertex, and zero for a left vertex. -/
def rightTagNumber {left right : ℕ} :
    Fin left ⊕ Fin right → ℕ
  | Sum.inl _ => 0
  | Sum.inr vertex => vertex.val

/-- One typed edge occurrence for each original edge. The indexed source
is on the left and the indexed target on the right. -/
def numberedCode (input : PlaneGraphInput)
    (side : Fin input.val.vertices → Bool) : GraphCode where
  leftVertices := leftVertexCount input side
  rightVertices := rightVertexCount input side
  edges := List.ofFn fun edge : Fin input.val.edges.length =>
    (leftTagNumber (shoreTag input side
      ((orientedGraph input side).src edge)),
     rightTagNumber (shoreTag input side
      ((orientedGraph input side).dst edge)))

/-- The numbered two-sorted code of a properly sided input is valid. -/
theorem numberedCode_valid (input : PlaneGraphInput)
    (side : Fin input.val.vertices → Bool)
    (hproper : IsProperSide input side) :
    (numberedCode input side).Valid := by
  intro edge
  let original : Fin input.val.edges.length :=
    ⟨edge.val, by
      simpa [numberedCode] using edge.isLt⟩
  obtain ⟨left, hleft⟩ := shoreTag_left input side
    ((orientedGraph input side).src original)
    (orientedGraph_src_false input side hproper original)
  obtain ⟨right, hright⟩ := shoreTag_right input side
    ((orientedGraph input side).dst original)
    (orientedGraph_dst_true input side hproper original)
  have hedge : (numberedCode input side).edges.get edge =
      (left.val, right.val) := by
    let f : Fin input.val.edges.length → ℕ × ℕ := fun e =>
      (leftTagNumber (shoreTag input side
        ((orientedGraph input side).src e)),
       rightTagNumber (shoreTag input side
        ((orientedGraph input side).dst e)))
    have hlt : edge.val < (List.ofFn f).length := by
      simpa [numberedCode, f] using edge.isLt
    change (List.ofFn f)[edge.val]'hlt = _
    simp only [List.getElem_ofFn]
    change (leftTagNumber (shoreTag input side
      ((orientedGraph input side).src original)),
      rightTagNumber (shoreTag input side
        ((orientedGraph input side).dst original))) = _
    simp [hleft, hright, leftTagNumber, rightTagNumber]
  rw [hedge]
  exact ⟨left.isLt, right.isLt⟩

/-- Edge occurrences retain their list positions. -/
def numberedEdgeEquiv (input : PlaneGraphInput)
    (side : Fin input.val.vertices → Bool) :
    Fin input.val.edges.length ≃
      Fin (numberedCode input side).edges.length where
  toFun edge := ⟨edge.val, by simp [numberedCode]⟩
  invFun edge := ⟨edge.val, by
    simpa [numberedCode] using edge.isLt⟩
  left_inv edge := by apply Fin.ext; rfl
  right_inv edge := by apply Fin.ext; rfl

/-- Edge numbering keeps edge indices. -/
@[simp] theorem numberedEdgeEquiv_val
    (input : PlaneGraphInput)
    (side : Fin input.val.vertices → Bool)
    (edge : Fin input.val.edges.length) :
    (numberedEdgeEquiv input side edge).val = edge.val := rfl

/-- Each numbered edge joins the shore numbers of its endpoints. -/
theorem numberedCode_get (input : PlaneGraphInput)
    (side : Fin input.val.vertices → Bool)
    (edge : Fin input.val.edges.length) :
    (numberedCode input side).edges.get
      (numberedEdgeEquiv input side edge) =
      (leftTagNumber (shoreTag input side
        ((orientedGraph input side).src edge)),
       rightTagNumber (shoreTag input side
        ((orientedGraph input side).dst edge))) := by
  let f : Fin input.val.edges.length → ℕ × ℕ := fun e =>
    (leftTagNumber (shoreTag input side
      ((orientedGraph input side).src e)),
     rightTagNumber (shoreTag input side
      ((orientedGraph input side).dst e)))
  have hlt : edge.val < (List.ofFn f).length := by simp
  change (List.ofFn f)[edge.val]'hlt = f edge
  simp

/-- The numbered graph is the original graph with its edge directions
chosen from the side assignment and its vertices renamed by shore. -/
theorem numberedCode_graph (input : PlaneGraphInput)
    (side : Fin input.val.vertices → Bool)
    (hproper : IsProperSide input side) :
    (numberedCode input side).toGraph
      (numberedCode_valid input side hproper) =
      (orientedGraph input side).relabel
        (shoreNumbering input side).symm
        (numberedEdgeEquiv input side) := by
  unfold GraphCode.toGraph MultiGraph.relabel
  congr 1
  · funext edge
    let original := (numberedEdgeEquiv input side).symm edge
    obtain ⟨left, hleft⟩ := shoreTag_left input side
      ((orientedGraph input side).src original)
      (orientedGraph_src_false input side hproper original)
    have hget := numberedCode_get input side original
    have hindex : numberedEdgeEquiv input side original = edge :=
      (numberedEdgeEquiv input side).apply_symm_apply edge
    rw [hindex] at hget
    change _ = shoreTag input side
      ((orientedGraph input side).src original)
    rw [hleft]
    congr 1
    apply Fin.ext
    simpa [hleft, leftTagNumber] using congrArg Prod.fst hget
  · funext edge
    let original := (numberedEdgeEquiv input side).symm edge
    obtain ⟨right, hright⟩ := shoreTag_right input side
      ((orientedGraph input side).dst original)
      (orientedGraph_dst_true input side hproper original)
    have hget := numberedCode_get input side original
    have hindex : numberedEdgeEquiv input side original = edge :=
      (numberedEdgeEquiv input side).apply_symm_apply edge
    rw [hindex] at hget
    change _ = shoreTag input side
      ((orientedGraph input side).dst original)
    rw [hright]
    congr 1
    apply Fin.ext
    simpa [hright, rightTagNumber] using congrArg Prod.snd hget

/-- Reorienting and numbering the shore vertices preserve the supplied
plane drawing, including isolated vertices and parallel occurrences. -/
theorem numberedCode_plane (input : PlaneGraphInput)
    (side : Fin input.val.vertices → Bool)
    (hproper : IsProperSide input side) :
    ∃ h : (numberedCode input side).Valid,
      ((numberedCode input side).toGraph h).IsPlane := by
  let h := numberedCode_valid input side hproper
  refine ⟨h, ?_⟩
  rw [numberedCode_graph input side hproper]
  exact (((Classical.choose_spec input.property).reorient
    (edgeFlip input side)).relabel
      (shoreNumbering input side).symm
      (numberedEdgeEquiv input side))

/-- A proper colouring makes an official two-sorted plane input. -/
def numberedPlaneInput (input : PlaneGraphInput)
    (side : Fin input.val.vertices → Bool)
    (hproper : IsProperSide input side) : PlaneInput :=
  ⟨numberedCode input side,
    numberedCode_plane input side hproper⟩

end
end SymPlGH.TwoSorted
