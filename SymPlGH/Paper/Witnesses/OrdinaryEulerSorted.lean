module

public import SymPlGH.Paper.Witnesses.OrdinaryEulerQuery
public import SymPlGH.Paper.Witnesses.OrdinaryEulerLeavesDegree
public import SymPlGH.Paper.Witnesses.OrdinaryEulerOutputInput

/-!
# The pinned query of the sorted sheet

Section 48 and Section 16 (the leaf rule). The sorted query of an even pinned
plane input `J` gets `c v` right leaves at each left vertex `v`: at a free old vertex the number
that brings the left degree `d` to `deg v / 2` modulo the half period `T₂` of `β`, at an old pinned
vertex none, and at every other left vertex the number that brings `d` to zero modulo `T₂`
(`leafCount`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.ProjectingSpider SymPlGH.TwoSorted
open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn PlanarHom.PlanarityLRRealization
open SymPlGH.Bridge.RotationWheel.MeasuredPlaneDrawing
open scoped Classical

namespace PinnedFaceInput

variable {q : ℕ} (J : PinnedFaceInput q)
  (even : ∀ v, Even ((codeGraph J.graph J.valid).selectedDegree Finset.univ v)) (period T₂ : ℕ)

/-- The left degree of the vertex numbered `v` of the sorted query, zero off the left shore. -/
def queryDegree (v : ℕ) : ℕ :=
  if h : v < (J.queryJ even period).val.leftVertices then leftDegree (J.queryJ even period).val
      ⟨v, h⟩ else 0

/-- **The leaf counts**: at a free old vertex `(deg v / 2 - d) mod T₂`, at an old pinned vertex
zero, at every other left vertex `-d mod T₂`, where `d` is the left degree in the query. -/
def leafCount (v : ℕ) : ℕ :=
  if h : v < J.graph.vertices then
    if (J.pinOf ⟨v, h⟩).isSome then 0
    else ((J.graph.toGraph J.valid).degree ⟨v, h⟩ / 2 + (T₂ - 1) * J.queryDegree even period v) % T₂
  else ((T₂ - 1) * J.queryDegree even period v) % T₂

/-- The sorted query with its leaves. -/
abbrev leafQuery : SymPlGH.TwoSorted.GraphCode :=
  Leaves.addLeaves (J.queryJ even period).val (J.leafCount even period T₂)

theorem leafQuery_valid : (J.leafQuery even period T₂).Valid :=
  Leaves.addLeaves_valid (Classical.choose (J.queryJ even period).property) _

/-- The ports of the leafed query: the pinned vertices in the order of the prescribed face. -/
abbrev queryPorts : Fin J.sortedPins.length ↪ Fin (J.leafQuery even period T₂).leftVertices :=
  J.facePorts.trans (Function.Embedding.inl.trans (J.readJ even).left.toEmbedding)

theorem leafQuery_ordered :
    ∃ plane : ∃ h : (J.leafQuery even period T₂).Valid,
        ((J.leafQuery even period T₂).toGraph h).IsPlane,
      PlaneInput.HasOrderedBoundary ⟨J.leafQuery even period T₂, plane⟩
        ((J.queryPorts even period T₂).trans Function.Embedding.inl) :=
  Leaves.addLeaves_hasOrderedBoundary (J.queryJ even period) _ (J.queryJ_ordered even period) _

theorem leafQuery_connected (hp : 2 ≤ period) :
    ∀ u v, (codeGraph (Double.code (J.leafQuery even period T₂))
      (Double.code_valid (J.leafQuery_valid even period T₂))).componentSetoid Finset.univ u v := by
  have h1 := J.queryJ_connected even period hp (Classical.choose (J.queryJ even period).property)
  have h2 := Leaves.addLeaves_connected (Classical.choose (J.queryJ even period).property)
    (J.leafCount even period T₂) (J.leafQuery_valid even period T₂) h1
  exact connected_of_incidenceEquiv (Double.codeEquiv (J.leafQuery_valid even period T₂)) h2

end PinnedFaceInput

end SymPlGH.Paper.Witnesses
