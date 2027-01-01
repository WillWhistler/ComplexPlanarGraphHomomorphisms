module

public import SymPlGH.Algorithm.Pfaffian.MatchingChoiceProperties

/-!
# The perfect edge selection underlying an ordered matching

The consecutive pair positions form a product of a pair index and a
two-element endpoint index. This gives each vertex a unique pair index
under an ordered permutation. A valid labelled-edge choice therefore
selects exactly one incident edge at every vertex.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open Finset
open scoped Classical

/-- Consecutive pair positions in `Fin (2*m)`. -/
def blockIndexEquiv (m : ℕ) : Fin m × Fin 2 ≃ Fin (2 * m) :=
  (finProdFinEquiv : Fin m × Fin 2 ≃ Fin (m * 2)).trans
    (finCongr (Nat.mul_comm m 2))

/-- The block index equivalence sends `(i, 0)` to the first position of block `i`. -/
@[simp] theorem blockIndexEquiv_zero {m : ℕ} (i : Fin m) :
    blockIndexEquiv m (i, 0) = blockFirst i := by
  apply Fin.ext
  simp [blockIndexEquiv, blockFirst]

/-- The block index equivalence sends `(i, 1)` to the second position of block `i`. -/
@[simp] theorem blockIndexEquiv_one {m : ℕ} (i : Fin m) :
    blockIndexEquiv m (i, 1) = blockSecond i := by
  apply Fin.ext
  simp [blockIndexEquiv, blockSecond, Nat.add_comm]

/-- The first index of pair `i` corresponds to `(i, 0)`. -/
@[simp] theorem blockIndexEquiv_symm_first {m : ℕ} (i : Fin m) :
    (blockIndexEquiv m).symm (blockFirst i) = (i, 0) := by
  rw [← blockIndexEquiv_zero]
  exact Equiv.symm_apply_apply _ _

/-- The second index of pair `i` corresponds to `(i, 1)`. -/
@[simp] theorem blockIndexEquiv_symm_second {m : ℕ} (i : Fin m) :
    (blockIndexEquiv m).symm (blockSecond i) = (i, 1) := by
  rw [← blockIndexEquiv_one]
  exact Equiv.symm_apply_apply _ _

/-- The unique consecutive-pair number of a vertex under a permutation. -/
def vertexPairIndex {m : ℕ}
    (σ : Equiv.Perm (Fin (2 * m))) (vertex : Fin (2 * m)) : Fin m :=
  ((blockIndexEquiv m).symm (σ.symm vertex)).1

/-- The pair index of the image of the first index of pair `i` is `i`. -/
@[simp] theorem vertexPairIndex_first {m : ℕ}
    (σ : Equiv.Perm (Fin (2 * m))) (i : Fin m) :
    vertexPairIndex σ (σ (blockFirst i)) = i := by
  simp [vertexPairIndex, ← blockIndexEquiv_zero]

/-- The pair index of the image of the second index of pair `i` is `i`. -/
@[simp] theorem vertexPairIndex_second {m : ℕ}
    (σ : Equiv.Perm (Fin (2 * m))) (i : Fin m) :
    vertexPairIndex σ (σ (blockSecond i)) = i := by
  simp [vertexPairIndex, ← blockIndexEquiv_one]

/-- Each vertex's selected labelled edge in an ordered matching. -/
def chosenEdgeAtVertex {m e : ℕ}
    (σ : Equiv.Perm (Fin (2 * m))) (choice : Fin m → Fin e)
    (vertex : Fin (2 * m)) : Fin e :=
  choice (vertexPairIndex σ vertex)

/-- A labelled edge touches one of its two endpoints. -/
def Edge.Incident {K : Type} {n : ℕ}
    (edge : Edge K n) (vertex : Fin n) : Prop :=
  vertex = edge.source ∨ vertex = edge.target

/-- A selected set is a perfect matching when every vertex belongs to
exactly one selected labelled edge. Parallel edges remain distinct. -/
def IsPerfectSelection {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (selected : Finset (Fin e)) : Prop :=
  ∀ vertex : Fin (2 * m),
    ∃! edge : {edge : Fin e // edge ∈ selected},
      (edges edge.val).Incident vertex

/-- Every vertex is the image of the first or the second index of its pair. -/
theorem vertex_eq_first_or_second {m : ℕ}
    (σ : Equiv.Perm (Fin (2 * m))) (vertex : Fin (2 * m)) :
    vertex = σ (blockFirst (vertexPairIndex σ vertex)) ∨
      vertex = σ (blockSecond (vertexPairIndex σ vertex)) := by
  let position := (blockIndexEquiv m).symm (σ.symm vertex)
  have hvertex : σ (blockIndexEquiv m position) = vertex := by
    simp [position]
  have hsecond : position.2 = 0 ∨ position.2 = 1 := by
    have hv := position.2.isLt
    have hval : position.2.val = 0 ∨ position.2.val = 1 := by omega
    rcases hval with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  rcases hsecond with hzero | hone
  · left
    have hp : position = (position.1, 0) := by
      exact Prod.ext rfl hzero
    rw [hp, blockIndexEquiv_zero] at hvertex
    exact hvertex.symm
  · right
    have hp : position = (position.1, 1) := by
      exact Prod.ext rfl hone
    rw [hp, blockIndexEquiv_one] at hvertex
    exact hvertex.symm

/-- The chosen edge at a vertex is incident to it. -/
theorem chosenEdgeAtVertex_incident {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (σ : Equiv.Perm (Fin (2 * m))) (choice : Fin m → Fin e)
    (hmatching : IsMatchingChoice edges σ choice)
    (vertex : Fin (2 * m)) :
    (edges (chosenEdgeAtVertex σ choice vertex)).Incident vertex := by
  let i := vertexPairIndex σ vertex
  have hfits := hmatching i
  rcases vertex_eq_first_or_second σ vertex with hfirst | hsecond
  · rcases hfits with hforward | hreverse
    · exact Or.inl (hfirst.trans hforward.1)
    · exact Or.inr (hfirst.trans hreverse.1)
  · rcases hfits with hforward | hreverse
    · exact Or.inr (hsecond.trans hforward.2)
    · exact Or.inl (hsecond.trans hreverse.2)

/-- A chosen edge incident to a vertex is the chosen edge at that vertex. -/
theorem selectedEdge_incident_eq_chosen {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (σ : Equiv.Perm (Fin (2 * m))) (choice : Fin m → Fin e)
    (hmatching : IsMatchingChoice edges σ choice)
    (vertex : Fin (2 * m)) (edge : Fin e)
    (hselected : edge ∈ selectedEdges choice)
    (hincident : (edges edge).Incident vertex) :
    edge = chosenEdgeAtVertex σ choice vertex := by
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hselected
  rw [← hi] at hincident
  have hfits := hmatching i
  have hvertex : vertex = σ (blockFirst i) ∨
      vertex = σ (blockSecond i) := by
    rcases hincident with hsource | htarget
    · rcases hfits with hforward | hreverse
      · exact Or.inl (hsource.trans hforward.1.symm)
      · exact Or.inr (hsource.trans hreverse.2.symm)
    · rcases hfits with hforward | hreverse
      · exact Or.inr (htarget.trans hforward.2.symm)
      · exact Or.inl (htarget.trans hreverse.1.symm)
  rcases hvertex with hfirst | hsecond
  · simp [chosenEdgeAtVertex, hfirst, hi]
  · simp [chosenEdgeAtVertex, hsecond, hi]

/-- The edges of an ordered perfect matching form a perfect edge selection. -/
theorem matchingChoice_perfectSelection {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (σ : Equiv.Perm (Fin (2 * m))) (choice : Fin m → Fin e)
    (hmatching : IsMatchingChoice edges σ choice) :
    IsPerfectSelection edges (selectedEdges choice) := by
  intro vertex
  let edge := chosenEdgeAtVertex σ choice vertex
  have hmem : edge ∈ selectedEdges choice := by
    unfold edge selectedEdges chosenEdgeAtVertex
    exact Finset.mem_image.mpr
      ⟨vertexPairIndex σ vertex, Finset.mem_univ _, rfl⟩
  refine ⟨⟨edge, hmem⟩,
    chosenEdgeAtVertex_incident edges σ choice hmatching vertex, ?_⟩
  intro other hother
  apply Subtype.ext
  exact selectedEdge_incident_eq_chosen edges σ choice
    hmatching vertex other.val other.property hother

end SymPlGH.Algorithm.Pfaffian
