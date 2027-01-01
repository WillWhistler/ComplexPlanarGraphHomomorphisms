module

public import SymPlGH.Problem.TreeContourValue
public import SymPlGH.Problem.TreeWireEnumeration
public import SymPlGH.Problem.Graph.GraphResidualContraction

/-!
# Closing a complete tree contour

The tree disk sums the internal wires. The remaining ports enumerate a
noncrossing matching on the complementary edge occurrences. Closing
the residual wires therefore sums the original edge colourings.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open PlanarHom PlanarHom.MultiGraph.Kasteleyn PlanarHom.NoncrossingBouquet
open SymPlGH.Bridge
open scoped Classical BigOperators

variable {V E C K : Type} [Fintype E] [Fintype C] [Field K]
variable [DecidableEq E] [DecidableEq C]

/-- Include the complementary edge occurrences and their two darts
in the original incidence set. -/
def residualDartLift (internal : List E) : Dart {e : E // e ∉ internal} → Dart E :=
  fun a => (a.1.val, a.2)

/-- The data needed to close an actual ordered tree disk by adjacent
caps, while retaining the literal graph value. -/
structure CompleteTreeContour (conjugate : K →+* K) (tables : Set (Matrix C C K))
    (G : MultiGraph V E) (W : E → Matrix C C K) where
  vertices : List V
  vertices_nodup : vertices.Nodup
  vertices_full : ∀ v, v ∈ vertices
  internal : List E
  internal_nodup : internal.Nodup
  ports : List (Dart {e : E // e ∉ internal})
  ports_nodup : ports.Nodup
  ports_full : ∀ a, a ∈ ports
  noncrossing :
    letI : BEq {e : E // e ∉ internal} := instBEqOfDecidableEq
    ∀ e f : {e : E // e ∉ internal}, e ≠ f →
      PortNoncrossing (ports.idxOf (e,true)) (ports.idxOf (e,false))
        (ports.idxOf (f,true)) (ports.idxOf (f,false))
  tree : TreeContourDisk conjugate tables G (edgeEndTable W) vertices internal
    (ports.map (residualDartLift internal))

namespace CompleteTreeContour

variable {conjugate : K →+* K} {tables : Set (Matrix C C K)}
    {G : MultiGraph V E} {W : E → Matrix C C K}

variable [Fintype V] [Nonempty C]

private theorem residualValue_eq_graphValue
    (D : CompleteTreeContour conjugate tables G W) :
    let disk := D.tree.disk.castPortCount (List.length_map (residualDartLift D.internal))
    residualContourValue D.ports disk = labelledPlaneGraphValue G W := by
  let R := {e : E // e ∉ D.internal}
  let arbitrary : C := Classical.choice (inferInstance : Nonempty C)
  let pad := residualWirePins D.internal arbitrary
  let read := contourVertexProduct G (edgeEndTable W) D.vertices
  let disk := D.tree.disk.castPortCount (List.length_map (residualDartLift D.internal))
  have padding (σ : R → C) :
      contourAssignment D.ports (σ ∘ Prod.fst) ∘
          Fin.cast (List.length_map (residualDartLift D.internal)) =
        contourAssignment (D.ports.map (residualDartLift D.internal)) (pad σ) := by
    funext i
    simp only [contourAssignment, Function.comp_apply, List.get_eq_getElem, Fin.val_cast, List.getElem_map]
    let a := D.ports[i.val]'(by simpa only [List.length_map] using i.isLt)
    change σ a.1 = pad σ (residualDartLift D.internal a)
    simp [pad,residualWirePins,residualDartLift,a.1.property]
  have vertices (pin : Dart E → C) :
      read pin = ∏ v, vertexStarValue G (edgeEndTable W) v (fun a => pin a.val) := by
    have full : D.vertices.toFinset = Finset.univ :=
      Finset.ext (fun v => by simp [D.vertices_full v])
    change (D.vertices.map (fun v => vertexStarValue G (edgeEndTable W) v (fun a => pin a.val))).prod = _
    rw [← List.prod_toFinset _ D.vertices_nodup, full]
  change residualContourValue D.ports disk = _
  calc
    _ = ∑ σ : R → C, sumWireColours D.internal read (pad σ) := by
      unfold residualContourValue
      apply Finset.sum_congr rfl
      intro σ _
      rw [OrderedGraphDisk.tensor_castPortCount, padding, D.tree.value (pad σ)]
    _ = ∑ assignment : E → C, read (assignment ∘ Prod.fst) :=
      sumWireColours_split_edges D.internal D.internal_nodup arbitrary read
    _ = labelledPlaneGraphValue G W := by
      rw [labelledPlaneGraphValue_eq_wireColouring]
      apply Finset.sum_congr (Finset.ext (fun _ => by simp))
      intro assignment _
      exact vertices (assignment ∘ Prod.fst)

/-- The complete residual word of a tree disk can be evaluated by
the certified ordinary norm contractions. -/
theorem norm_assembly (D : CompleteTreeContour conjugate tables G W) :
    OrderedGraphNormAssembly conjugate tables (graphPrimitiveNorms conjugate tables)
      0 (fun _ => labelledPlaneGraphValue G W) := by
  let disk := D.tree.disk.castPortCount (List.length_map (residualDartLift D.internal))
  obtain ⟨closed, value⟩ := exists_closedDisk_of_noncrossing D.ports
    D.ports_nodup D.ports_full D.noncrossing disk
  have closedValue : closed.tensor = fun _ => labelledPlaneGraphValue G W := by
    funext pins
    have empty : pins = Fin.elim0 := funext fun i => i.elim0
    rw [empty]
    exact value.trans D.residualValue_eq_graphValue
  rw [← closedValue]
  exact closed.assembled

end CompleteTreeContour
end SymPlGH
