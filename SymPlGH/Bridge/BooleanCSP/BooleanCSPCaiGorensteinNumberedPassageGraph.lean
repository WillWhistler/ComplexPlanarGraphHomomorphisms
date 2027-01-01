module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPCaiGorensteinPassageGraph
public import PlanarHom.IncidenceEmbedding
public import PlanarHom.PlaneDrawingMap

/-!
# Numbering the signed passage graph and flattening its boundary

Numbering retains every physical edge, its weight, and the original
increasing order of the external vertices. Subtracting the parabola
height is an injective continuous map, so a drawing above the
parabola becomes a drawing with the named ports on one axis.
-/

@[expose] public section

namespace SymPlGH.Bridge.CaiGorenstein

open PlanarHom PlanarHom.MultiGraph

noncomputable section

abbrev passageInternalFintype (n : ℕ) : Fintype (PassageInternalVertex n) := Fintype.ofFinite _

/-- The number of vertices inside the signed crossover cells. -/
def passageInternalCount (n : ℕ) : ℕ := @Fintype.card _ (passageInternalFintype n)

/-- The internal vertices are numbered by a bijection. -/
def passageInternalNumber (n : ℕ) : PassageInternalVertex n ≃ Fin (passageInternalCount n) :=
  @Fintype.equivFin _ (passageInternalFintype n)

abbrev passageEdgeFintype {n : ℕ} (boundary : ParabolicBoundary n) : Fintype (PassageEdge boundary) :=
  Fintype.ofFinite _

/-- The total number of segments and local signed-cell edges. -/
def ParabolicBoundary.passageEdgeCount {n : ℕ} (boundary : ParabolicBoundary n) : ℕ :=
  @Fintype.card _ (passageEdgeFintype boundary)

/-- All edges are numbered bijectively, including zero-weight first
segments of a passage. -/
def ParabolicBoundary.passageEdgeNumber {n : ℕ} (boundary : ParabolicBoundary n) :
    PassageEdge boundary ≃ Fin boundary.passageEdgeCount :=
  @Fintype.equivFin _ (passageEdgeFintype boundary)

/-- Keep the original external labels and number the crossover vertices. -/
def passageVertexNumber (n : ℕ) : PassageVertex n ≃ Fin n ⊕ Fin (passageInternalCount n) :=
  Equiv.sumCongr (Equiv.refl _) (passageInternalNumber n)

namespace ParabolicBoundary

variable {n : ℕ} (boundary : ParabolicBoundary n)

/-- The complete finite weighted graph used by the ordered matchgate
signature, with the original external vertex labels. -/
def numberedPassageGraph {K : Type} [Field K] (matrix : Matrix (Fin n) (Fin n) K) :
    OrderedOpenWeightedGraph K n (passageInternalCount n) boundary.passageEdgeCount where
  source index := passageVertexNumber n (boundary.passageGraph.src (boundary.passageEdgeNumber.symm index))
  target index := passageVertexNumber n (boundary.passageGraph.dst (boundary.passageEdgeNumber.symm index))
  distinct index := fun same => boundary.passageGraph_distinct (boundary.passageEdgeNumber.symm index)
    ((passageVertexNumber n).injective same)
  weight index := boundary.passageWeight matrix (boundary.passageEdgeNumber.symm index)

def numberedPassageIncidence {K : Type} [Field K] (matrix : Matrix (Fin n) (Fin n) K) :
    IncidenceEmbedding (boundary.numberedPassageGraph matrix).toMultiGraph boundary.passageGraph where
  vertex := (passageVertexNumber n).symm.toEmbedding
  edge := boundary.passageEdgeNumber.symm.toEmbedding
  src_eq := by intro edge; simp [OrderedOpenWeightedGraph.toMultiGraph, numberedPassageGraph]
  dst_eq := by intro edge; simp [OrderedOpenWeightedGraph.toMultiGraph, numberedPassageGraph]

def flattenParabola : C(Plane, Plane) :=
  ⟨fun p => (p.1, p.2 - p.1 ^ 2), by fun_prop⟩

theorem flattenParabola_injective : Function.Injective flattenParabola := by
  intro p q equal
  have x := congrArg Prod.fst equal
  have y := congrArg Prod.snd equal
  change p.1 = q.1 at x
  change p.2 - p.1 ^ 2 = q.2 - q.1 ^ 2 at y
  rw [x] at y
  exact Prod.ext x (by linarith)

/-- An exact drawing of the passage graph above the parabola supplies
an ordered half-plane drawing of the numbered matchgate. -/
def numberedPassageGraph_halfPlaneOfParabola {K : Type} [Field K]
    (matrix : Matrix (Fin n) (Fin n) K) (drawing : PlaneDrawing boundary.passageGraph)
    (external : ∀ port : Fin n, drawing.point (.inl port) =
      (boundary.position port, (boundary.position port) ^ 2))
    (vertexAbove : ∀ vertex, (drawing.point vertex).1 ^ 2 ≤ (drawing.point vertex).2)
    (curveAbove : ∀ edge time, (drawing.curve edge time).1 ^ 2 ≤ (drawing.curve edge time).2) :
    (boundary.numberedPassageGraph matrix).OrderedHalfPlaneDrawing := by
  let mapped := HardcoreLogicGadgets.mapPlaneDrawing drawing flattenParabola flattenParabola_injective
  let numbered := mapped.pullback (boundary.numberedPassageIncidence matrix)
  refine ⟨numbered, ?_, ?_, ?_, ?_⟩
  · intro port
    change (drawing.point (.inl port)).2 - (drawing.point (.inl port)).1 ^ 2 = 0
    simp [external port]
  · intro first second order
    change (drawing.point (.inl first)).1 < (drawing.point (.inl second)).1
    rw [external first, external second]
    exact boundary.position.strictMono order
  · intro vertex
    exact sub_nonneg.mpr (vertexAbove ((passageVertexNumber n).symm vertex))
  · intro edge time
    exact sub_nonneg.mpr (curveAbove (boundary.passageEdgeNumber.symm edge) time)

end ParabolicBoundary

end

end SymPlGH.Bridge.CaiGorenstein
