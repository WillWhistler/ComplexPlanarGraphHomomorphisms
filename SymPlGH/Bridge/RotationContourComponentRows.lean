module

public import SymPlGH.Bridge.RotationContourPlanarityRecovery
public import PlanarHom.PlaneDrawingEdgeless
public import PlanarHom.PlaneDrawingFiniteDisjointUnion

/-!
# Planarity from the Euler count of each rotation component

The restricted rows retain exactly the old incidence labels and their
orders. Each component with edges uses its own Euler equation. A
component with no edges supplies a finite edgeless drawing.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Bridge.RotationContour.Component

open Classical
open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization PlanarHom.FinitePermutationCycles

variable {V E : Type} [Fintype E] (G : MultiGraph V E)

/-- The connected components of the graph. -/
abbrev Index := G.Components Finset.univ

/-- The component of a vertex. -/
def vertexClass (v : V) : Index G := Quotient.mk _ v

/-- The component of an edge: that of its source. -/
def edgeClass (e : E) : Index G := vertexClass G (G.src e)

/-- The target of an edge lies in the class of the edge. -/
theorem edgeClass_target (e : E) : vertexClass G (G.dst e) = edgeClass G e :=
  (Quotient.sound (show G.componentSetoid Finset.univ (G.src e) (G.dst e) from
    Relation.EqvGen.rel _ _ ⟨e,Finset.mem_univ _,rfl,rfl⟩)).symm

/-- The component class of an edge is the component class of the host vertex of each of its darts. -/
theorem edgeClass_dartHost (a : Dart E) :
    edgeClass G a.1 = vertexClass G (G.dartPair a).1 := by
  rcases a with ⟨e,b⟩
  cases b
  · exact (edgeClass_target G e).symm
  · rfl

/-- The vertices of a component. -/
abbrev Vertex (c : Index G) := {v : V // vertexClass G v = c}

/-- The edges of a component. -/
abbrev Edge (c : Index G) := {e : E // edgeClass G e = c}

/-- The exact component with original endpoints and occurrences. -/
def graph (c : Index G) : MultiGraph (Vertex G c) (Edge G c) where
  src e := ⟨G.src e.val, e.prop⟩
  dst e := ⟨G.dst e.val, (edgeClass_target G e.val).trans e.prop⟩

private theorem component_reach (c : Index G) {u v : V}
    (reaches : G.componentSetoid Finset.univ u v) :
    ∀ hu : vertexClass G u = c, ∀ hv : vertexClass G v = c,
      (graph G c).componentSetoid Finset.univ ⟨u,hu⟩ ⟨v,hv⟩ := by
  induction reaches with
  | rel u v step =>
    obtain ⟨e,_,rfl,rfl⟩ := step
    intro hu hv
    exact Relation.EqvGen.rel _ _ ⟨⟨e,hu⟩,Finset.mem_univ _,rfl,rfl⟩
  | refl u =>
    intro hu hv
    exact Relation.EqvGen.refl _
  | symm u v _ ih =>
    intro hv hu
    exact (ih hu hv).symm
  | trans u v w uv _ first second =>
    intro hu hw
    have step : vertexClass G u = vertexClass G v := Quotient.sound uv
    have hv := step.symm.trans hu
    exact Relation.EqvGen.trans _ _ _ (first hu hv) (second hv hw)

/-- Each exact class is connected in the component graph itself. -/
theorem connected (c : Index G) (u v : Vertex G c) :
    (graph G c).componentSetoid Finset.univ u v :=
  component_reach G c (Quotient.exact (u.prop.trans v.prop.symm)) u.prop v.prop

/-- A dart of a component as a dart of the graph. -/
def liftDart {c : Index G} (a : Dart (Edge G c)) : Dart E := (a.1.val,a.2)

/-- Lifting darts of a component is injective. -/
theorem liftDart_injective (c : Index G) : Function.Injective (liftDart G (c := c)) := by
  rintro ⟨e,b⟩ ⟨f,d⟩ same
  obtain ⟨ends,side⟩ := Prod.mk.inj same
  exact Prod.ext (Subtype.ext ends) side

/-- The host edge of a dart of a contour component is the host edge of its lift in `G`. -/
@[simp] theorem liftDart_host {c : Index G} (a : Dart (Edge G c)) :
    ((graph G c).dartPair a).1.val = (G.dartPair (liftDart G a)).1 := by
  rcases a with ⟨e,b⟩
  cases b <;> rfl

variable [DecidableEq (Dart E)] (R : RotationRows G) (c : Index G)

def restrictRow (v : Vertex G c) : List (Dart (Edge G c)) :=
  (R.row v.val).attach.map fun a =>
    (⟨a.val.1, (edgeClass_dartHost G a.val).trans
      ((congrArg (vertexClass G) ((R.mem v.val a.val).mp a.prop)).trans v.prop)⟩,a.val.2)

theorem restrictRow_lift (v : Vertex G c) :
    (restrictRow G R c v).map (liftDart G) = R.row v.val := by
  simp only [restrictRow, List.map_map, Function.comp_def, liftDart, Prod.mk.eta,
    List.attach_map_subtype_val]

/-- Restrict the supplied rotation without changing any cyclic row. -/
def rows : RotationRows (graph G c) where
  row := restrictRow G R c
  nodup v := by
    apply List.Nodup.of_map (liftDart G)
    rw [restrictRow_lift]
    exact R.nodup v.val
  mem v a := by
    have same : a ∈ restrictRow G R c v ↔ (liftDart G a) ∈ R.row v.val := by
      rw [← restrictRow_lift G R c v]
      exact (List.mem_map_of_injective (liftDart_injective G c)).symm
    rw [same,R.mem]
    exact ⟨fun h => Subtype.ext ((liftDart_host G a).trans h),
      fun h => (liftDart_host G a).symm.trans (congrArg Subtype.val h)⟩

/-- The rows of a component lift to the rows of the rotation. -/
theorem rows_lift (v : Vertex G c) :
    ((rows G R c).row v).map (liftDart G) = R.row v.val :=
  restrictRow_lift G R c v

/-- The literal component rotation intertwines the stored original one. -/
theorem liftDart_rotation (a : Dart (Edge G c)) :
    liftDart G ((rows G R c).rotation a) = R.rotation (liftDart G a) := by
  let v := ((graph G c).dartPair a).1
  have step := map_formPerm_apply (liftDart G) (liftDart_injective G c)
    ((rows G R c).row v) ((rows G R c).nodup v) (((rows G R c).mem v a).mpr rfl)
  change (((rows G R c).row v).map (liftDart G)).formPerm (liftDart G a) =
    liftDart G ((rows G R c).rotation a) at step
  rw [rows_lift, show v.val = (G.dartPair (liftDart G a)).1 from liftDart_host G a] at step
  exact step.symm

/-- The restricted face permutation also preserves the original dart labels. -/
theorem liftDart_face (a : Dart (Edge G c)) :
    liftDart G ((rows G R c).facePerm a) = R.facePerm (liftDart G a) := by
  change liftDart G ((rows G R c).rotation (reversePerm _ a)) =
    R.rotation (reversePerm _ (liftDart G a))
  rw [liftDart_rotation]
  rfl

/-- The Euler equation only for components with at least one occurrence. -/
def Euler : Prop :=
  ∀ c : Index G, Nonempty (Edge G c) →
    Nat.card (Vertex G c) + count (rows G R c).facePerm = Nat.card (Edge G c) + 2

private def originalIncidence :
    IncidenceEquiv (finiteDisjointUnion (graph G)) G where
  vertex := Equiv.sigmaFiberEquiv (vertexClass G)
  edge := Equiv.sigmaFiberEquiv (edgeClass G)
  src_eq := fun _ => rfl
  dst_eq := fun _ => rfl

/-- Recover a drawing of all original vertices and occurrences. The
hypothesis refers to the literal restrictions of the supplied rows. -/
theorem planar_of_euler [Fintype V] (euler : Euler G R) : G.Planar := by
  have planar (c : Index G) : (graph G c).Planar := by
    by_cases hasEdge : Nonempty (Edge G c)
    · obtain ⟨e⟩ := hasEdge
      exact planar_of_connectedEulerRotation (rows G R c) (e,true) (connected G c)
        (by simpa only [Nat.card_eq_fintype_card] using euler c ⟨e⟩)
    · let _ : IsEmpty (Edge G c) := ⟨fun e => hasEdge ⟨e⟩⟩
      exact MultiGraph.planar_of_isEmpty_edges (graph G c)
  exact (originalIncidence G).planar_iff.mp
    (finiteDisjointUnion_planar (fun _ => inferInstance) (fun _ => inferInstance) (graph G) planar)

end SymPlGH.Bridge.RotationContour.Component
