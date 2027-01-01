module

public import SymPlGH.Problem.ClosedBoundaryPairValue
public import PlanarHom.OccurrenceKasteleynHostFanChart
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The vertex-star form of an occurrence graph

Each edge has one wire colour. The source arm contributes its
interaction and the target arm imposes ordinary equality. Summing
the wire colours gives the original labelled graph value.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.MultiGraph.PolygonalDrawing.TwoSidedStripData
open scoped Classical Matrix

variable {V E C K : Type} [Fintype V] [Fintype E] [Fintype C] [CommSemiring K] [DecidableEq C]

/-- The table at a dart: the edge table at its source end and the identity at its target end. -/
def edgeEndTable (W : E → Matrix C C K) (a : Dart E) : Matrix C C K :=
  if a.2 then W a.1 else 1

/-- A weighted COPY tensor at one vertex, with both occurrences
retained when an edge is a loop. -/
def vertexStarValue (G : MultiGraph V E) (table : Dart E → Matrix C C K) (v : V)
    (pins : HostDart G v → C) : K :=
  ∑ x : C, ∏ a : HostDart G v, table a.val x (pins a)

omit [Fintype V] [Fintype E] [Fintype C] in
/-- If the identity and all edge tables are allowed, every edge end table is allowed. -/
theorem edgeEndTable_mem (tables : Set (Matrix C C K)) (identity : 1 ∈ tables)
    (W : E → Matrix C C K) (labels : ∀ e, W e ∈ tables) (a : Dart E) :
    edgeEndTable W a ∈ tables := by
  rcases a with ⟨e, flag⟩
  cases flag
  · exact identity
  · exact labels e

omit [Fintype C] in
private theorem prod_edgeEnds (G : MultiGraph V E) (W : E → Matrix C C K)
    (hosts : V → C) (wires : E → C) :
    (∏ v : V, ∏ a : HostDart G v, edgeEndTable W a.val (hosts v) (wires a.val.1)) =
      ∏ e : E, W e (hosts (G.src e)) (wires e) * (1 : Matrix C C K) (hosts (G.dst e)) (wires e) := by
  let term (a : Dart E) := edgeEndTable W a (hosts (G.dartPair a).1) (wires a.1)
  let hostIndex := Equiv.sigmaFiberEquiv (fun a : Dart E => (G.dartPair a).1)
  calc
    _ = ∏ p : (v : V) × HostDart G v, edgeEndTable W p.2.val (hosts p.1) (wires p.2.val.1) :=
      (Fintype.prod_sigma _).symm
    _ = ∏ a : Dart E, term a := by
      apply Fintype.prod_equiv hostIndex
      rintro ⟨v,a⟩
      change edgeEndTable W a.val (hosts v) (wires a.val.1) = term a.val
      simp only [term,a.property]
    _ = _ := by
      rw [Fintype.prod_prod_type]
      apply Finset.prod_congr rfl
      intro e _
      simp only [Fintype.prod_bool,term,edgeEndTable,dartPair]
      rfl

/-- Summing all star wires yields the original graph value over the
same field, including its isolated vertices and disconnected parts. -/
theorem labelledPlaneGraphValue_eq_wireColouring
    (G : MultiGraph V E) (W : E → Matrix C C K) :
    labelledPlaneGraphValue G W =
      ∑ wires : E → C, ∏ v, vertexStarValue G (edgeEndTable W) v (fun a => wires a.val.1) := by
  symm
  calc
    _ = ∑ wires : E → C, ∑ hosts : V → C,
        ∏ v, ∏ a : HostDart G v, edgeEndTable W a.val (hosts v) (wires a.val.1) := by
      apply Finset.sum_congr rfl
      intro wires _
      exact Fintype.prod_sum (fun v c => ∏ a : HostDart G v, edgeEndTable W a.val c (wires a.val.1))
    _ = ∑ hosts : V → C, ∑ wires : E → C,
        ∏ e : E, W e (hosts (G.src e)) (wires e) * (1 : Matrix C C K) (hosts (G.dst e)) (wires e) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro hosts _
      simp only [prod_edgeEnds]
    _ = _ := by
      unfold labelledPlaneGraphValue GHStatement.labelledMultigraphValue
      apply Finset.sum_congr rfl
      intro hosts _
      rw [← Fintype.prod_sum (fun e c =>
        W e (hosts (G.src e)) c * (1 : Matrix C C K) (hosts (G.dst e)) c)]
      apply Finset.prod_congr rfl
      intro e _
      rw [Finset.sum_eq_single (hosts (G.dst e))]
      · simp
      · intro c _ different
        simp [Ne.symm different]
      · simp

end SymPlGH
