module

public import SymPlGH.Problem.ColumnCornerCode
public import SymPlGH.Problem.ColumnCornerGraph
public import SymPlGH.Problem.ComputedRotationPlane
public import PlanarHom.RotationRowsEulerTransport

/-!
# Planarity of the printed corner graph

The LR rotation used by the writer has zero Euler measure on a connected
plane input. The incidence equivalence retains the original occurrence
order and pairs every new label-one occurrence with its actual corner
chord, so the printed word satisfies the ordinary geometric plane promise.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.ColumnCorners

open Equiv PlanarHom PlanarHom.Complexity
open PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization PlanarHom.PlanarityLRConstraints
open PlanarHom.RadialPotts.Assembly
open SymPlGH.Source SymPlGH.Bridge
open scoped Classical

theorem addCornerArcs_length (g : MixedCode) :
    (addCornerArcs g).edges.length = g.edges.length + g.edges.length := by
  simp [addCornerArcs]

/-- The old occurrences precede the fresh chords, in identical order. -/
def arcIndex (g : MixedCode) :
    Fin g.edges.length ⊕ Fin g.edges.length ≃ Fin (addCornerArcs g).edges.length :=
  finSumFinEquiv.trans (finCongr (addCornerArcs_length g).symm)

/-- An old arc index reads the original edge. -/
theorem arcIndex_old_read (g : MixedCode) (e : Fin g.edges.length) :
    (addCornerArcs g).edges.get (arcIndex g (.inl e)) = g.edges.get e := by
  have index : (arcIndex g (.inl e)).val = e.val := by
    rw [arcIndex, Equiv.trans_apply, finSumFinEquiv_apply_left]
    rfl
  let j : Fin (addCornerArcs g).edges.length := ⟨e.val, by rw [addCornerArcs_length]; omega⟩
  rw [show arcIndex g (.inl e) = j from Fin.ext index]
  change (g.edges ++ (List.range g.edges.length).map (cornerArc g))[e.val] = g.edges[e.val]
  rw [List.getElem_append_left e.isLt]

/-- A new arc index reads the corner arc of its edge. -/
theorem arcIndex_new_read (g : MixedCode) (e : Fin g.edges.length) :
    (addCornerArcs g).edges.get (arcIndex g (.inr e)) = cornerArc g e.val := by
  have index : (arcIndex g (.inr e)).val = g.edges.length + e.val := by
    rw [arcIndex, Equiv.trans_apply, finSumFinEquiv_apply_right]
    rfl
  let j : Fin (addCornerArcs g).edges.length :=
    ⟨g.edges.length + e.val, by rw [addCornerArcs_length]; omega⟩
  rw [show arcIndex g (.inr e) = j from Fin.ext index]
  change (g.edges ++ (List.range g.edges.length).map (cornerArc g))[g.edges.length + e.val] = _
  rw [List.getElem_append_right (Nat.le_add_right _ _)]
  simp

set_option maxHeartbeats 600000 in
private theorem computed_euler_zero (g : MixedCode) {u : ℕ}
    (plane : g.PlanarValid 1 u) (connected : (PlanarHom.GraphComponentCode.support g).Connected)
    (edgeful : 0 < g.edges.length) :
    (RotationContour.rotationSystem (directRotationRows g plane.1
      (decideAligned g).2)).planarEulerMeasure = 0 := by
  let map := SymPlGH.Medial.computedRotationMap g plane.1
  let well := SymPlGH.Medial.computedRotationMap_wellFormed g plane.1
  have connectedPlane := SymPlGH.Medial.computedRotationMap_isPlane g plane connected edgeful
  have mapPlane := (map.isPlanar_iff_isPlane_of_connected connectedPlane.2.2.1 connectedPlane.2.1).2
    connectedPlane
  let compare : (RotationContour.rotationSystem (directRotationRows g plane.1
      (decideAligned g).2)).Isomorphism (map.componentPermutationSystem well) := {
    pointEquiv := dartIndexEquiv g.edges.length
    left_commutes := fun d => (SymPlGH.Medial.computedRotationMap_rotation_apply g plane.1 d).symm
    right_commutes := fun d => (SymPlGH.Medial.computedRotationMap_pairing_apply g plane.1 d).symm }
  exact compare.planarEulerMeasure_eq.trans
    (map.componentPermutationSystem_planarEulerMeasure_zero well mapPlane)

set_option maxHeartbeats 1200000 in
/-- The printed label-one chord code is a valid plane query on any
connected edgeful source with all edges oriented from row to column. -/
theorem addCornerArcs_planarValid {L R : Type} [Fintype L] [Fintype R]
    (g : MixedCode) {u : ℕ} (plane : g.PlanarValid 1 u)
    (connected : (PlanarHom.GraphComponentCode.support g).Connected)
    (edgeful : 0 < g.edges.length)
    (index : Fin g.vertices ≃ L ⊕ R)
    (rowOf : Fin g.edges.length → L) (columnOf : Fin g.edges.length → R)
    (srcRead : ∀ e, index ((g.toMultiGraph plane.1).src e) = .inl (rowOf e))
    (dstRead : ∀ e, index ((g.toMultiGraph plane.1).dst e) = .inr (columnOf e)) :
    (addCornerArcs g).PlanarValid 2 u := by
  let S := g.toMultiGraph plane.1
  let source := sourceGraph rowOf columnOf
  let oldRows := directRotationRows g plane.1 (decideAligned g).2
  let oriented : IncidenceEquiv S source :=
    { vertex := index, edge := Equiv.refl _
      src_eq := fun e => (srcRead e).symm
      dst_eq := fun e => (dstRead e).symm }
  let rows := oldRows.transport oriented
  let turn := sourceTurn rows true
  have turnRead (e : Fin g.edges.length) :
      turn e = (SymPlGH.Medial.computedRotation g plane.1 (e, true)).1 := by
    have reads := oldRows.transport_rotation_step oriented (e, true)
    exact congrArg Prod.fst reads
  have zero : (RotationContour.rotationSystem rows).planarEulerMeasure = 0 := by
    let rotate : (RotationContour.rotationSystem oldRows).Isomorphism
        (RotationContour.rotationSystem rows) :=
      { pointEquiv := oriented.darts
        left_commutes := fun d => (oldRows.transport_rotation_step oriented d).symm
        right_commutes := fun ⟨e, side⟩ => by cases side <;> rfl }
    exact rotate.planarEulerMeasure_eq.symm.trans (computed_euler_zero g plane connected edgeful)
  have oldConnected (a b : Fin g.vertices) : S.componentSetoid Finset.univ a b :=
    (PlanarHom.GraphComponentCode.componentSetoid_univ_iff_reach g plane.1 a b).2
      ((PlanarHom.GraphComponentCode.support_reachable_iff g plane.1 a b).1 (connected a b))
  let _ : Nonempty (Fin g.edges.length) := ⟨⟨0, edgeful⟩⟩
  have allIncident (v : L ⊕ R) : ∃ a : Dart (Fin g.edges.length), (source.dartPair a).1 = v := by
    obtain ⟨a, read⟩ := PlanarHom.Fisher.incident_of_connected oldConnected (index.symm v)
    refine ⟨oriented.darts a, ?_⟩
    rw [oriented.dart_host, read, index.apply_symm_apply]
  have chordPlane := chordGraph_planar rows allIncident zero
  let valid := addCornerArcs_valid g plane.1
  let target := (addCornerArcs g).toMultiGraph valid
  have srcOld (e : Fin g.edges.length) : target.src (arcIndex g (.inl e)) = S.src e := by
    apply Fin.ext
    exact congrArg Prod.fst (arcIndex_old_read g e)
  have dstOld (e : Fin g.edges.length) : target.dst (arcIndex g (.inl e)) = S.dst e := by
    apply Fin.ext
    exact congrArg (fun x : ℕ × (ℕ × ℕ) => x.2.1) (arcIndex_old_read g e)
  have readFresh (e : Fin g.edges.length) :
      (addCornerArcs g).edges.get (arcIndex g (.inr e)) =
        ((g.edges.get e).2.1, (g.edges.get (turn e)).2.1, 1) := by
    rw [arcIndex_new_read, turnRead]
    exact cornerArc_read g plane.1 e
  have srcFresh (e : Fin g.edges.length) : target.src (arcIndex g (.inr e)) = S.dst e := by
    apply Fin.ext
    exact congrArg Prod.fst (readFresh e)
  have dstFresh (e : Fin g.edges.length) : target.dst (arcIndex g (.inr e)) = S.dst (turn e) := by
    apply Fin.ext
    have second := congrArg (fun x : ℕ × (ℕ × ℕ) => x.2.1) (readFresh e)
    exact second
  let printed : IncidenceEquiv (chordGraph rowOf columnOf turn) target := {
    vertex := index.symm
    edge := arcIndex g
    src_eq := by
      rintro (e | e)
      · change target.src (arcIndex g (.inl e)) = index.symm (Sum.inl (rowOf e))
        rw [srcOld, ← srcRead, index.symm_apply_apply]
      · change target.src (arcIndex g (.inr e)) = index.symm (Sum.inr (columnOf e))
        rw [srcFresh, ← dstRead, index.symm_apply_apply]
    dst_eq := by
      rintro (e | e)
      · change target.dst (arcIndex g (.inl e)) = index.symm (Sum.inr (columnOf e))
        rw [dstOld, ← dstRead, index.symm_apply_apply]
      · change target.dst (arcIndex g (.inr e)) = index.symm (Sum.inr (columnOf (turn e)))
        rw [dstFresh, ← dstRead, index.symm_apply_apply] }
  exact ((addCornerArcs g).planarValid_iff valid).mpr (printed.planar_iff.mp chordPlane)

end SymPlGH.TwoSorted.ColumnCorners
