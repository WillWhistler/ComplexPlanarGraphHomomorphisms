module

public import SymPlGH.Source.Checkerboard.CheckerboardTrackGraph
public import SymPlGH.Source.Map.MapOrbitPortList
public import PlanarHom.PlanarityLRRealizationRotationSystem
public import PlanarHom.PlanarityLRFacePermutation

/-!
# Rotation rows of the original track graph

The midpoint ports alternate between the primal half-edges and face
spokes. Face centres read the inverse original face order. Original
vertices keep their original rotation order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.MapCode

open Equiv Equiv.Perm Permutation PlanarHom PlanarHom.MultiGraph
open PlanarHom.MultiGraph.Kasteleyn PlanarHom.PlanarityLRRealization

variable {code : MapCode} (well : code.WellFormed)

abbrev CheckerboardTrackRotation.p := code.rotationPermutation well
open CheckerboardTrackRotation
abbrev CheckerboardTrackRotation.face := p well * code.pairingPermutation well

/-- The darts of the track graph of a map code. -/
abbrev CheckerboardTrackDart (code : MapCode) := Dart code.CheckerboardTrack

/-- Outgoing half-edge at its original vertex. -/
abbrev checkerboardTrackVertexDart (d : Fin code.dartCount) : code.CheckerboardTrackDart :=
  (.inl d,true)

/-- Primal port at the midpoint of the original edge. -/
abbrev checkerboardTrackPrimalDart (d : Fin code.dartCount) : code.CheckerboardTrackDart :=
  (.inl d,false)

/-- Dual port at the midpoint of the original edge. -/
abbrev checkerboardTrackDualDart (d : Fin code.dartCount) : code.CheckerboardTrackDart :=
  (.inr d,true)

/-- Face spoke seen from the original face centre. -/
abbrev checkerboardTrackFaceDart (d : Fin code.dartCount) : code.CheckerboardTrackDart :=
  (.inr d,false)

abbrev CheckerboardTrackRotation.vertex := checkerboardTrackVertexDart (code := code)
abbrev CheckerboardTrackRotation.primal := checkerboardTrackPrimalDart (code := code)
abbrev CheckerboardTrackRotation.dual := checkerboardTrackDualDart (code := code)
abbrev CheckerboardTrackRotation.centre := checkerboardTrackFaceDart (code := code)

def midpointRow (d : Fin code.dartCount) : List code.CheckerboardTrackDart :=
  [primal d,dual d,primal (code.pairing d),dual (code.pairing d)]

include well in
private theorem midpointRow_nodup (d : Fin code.dartCount) :
    (midpointRow d).Nodup := by
  simp [midpointRow,(well.2.2 d).symm]

def trackRow : code.CheckerboardTrackPoint well → List code.CheckerboardTrackDart
  | .inl v => (orbitPortList (p well) v.out).map vertex
  | .inr (.inl m) => midpointRow m.val
  | .inr (.inr f) => (orbitPortList (face well).symm f.out).map centre

theorem trackRow_nodup (v : code.CheckerboardTrackPoint well) : (trackRow well v).Nodup := by
  rcases v with v | m | f
  · exact (orbitPortList_nodup _ _).map (fun _ _ eq => Sum.inl.inj (congrArg Prod.fst eq))
  · exact midpointRow_nodup well m.val
  · exact (orbitPortList_nodup _ _).map (fun _ _ eq => Sum.inr.inj (congrArg Prod.fst eq))

private theorem member_point_orbit (q : Perm (Fin code.dartCount))
    (v : OrbitQuotient q) (d : Fin code.dartCount) :
    d ∈ orbitPortList q v.out ↔ (⟦d⟧ : OrbitQuotient q) = v := by
  rw [mem_orbitPortList_iff_sameCycle]
  exact ⟨fun same => (Quotient.sound same.symm).trans (Quotient.out_eq v),
    fun equal => (Quotient.exact (equal.trans (Quotient.out_eq v).symm)).symm⟩

private theorem member_face_orbit (q : Perm (Fin code.dartCount))
    (v : OrbitQuotient q) (d : Fin code.dartCount) :
    d ∈ orbitPortList q.symm v.out ↔ (⟦d⟧ : OrbitQuotient q) = v := by
  rw [← member_point_orbit q,mem_orbitPortList_iff_sameCycle,mem_orbitPortList_iff_sameCycle]
  exact sameCycle_inv

theorem trackRow_mem (v : code.CheckerboardTrackPoint well) (a : code.CheckerboardTrackDart) :
    a ∈ trackRow well v ↔ ((code.checkerboardTrackGraph well).dartPair a).1 = v := by
  rcases a with ⟨d,b⟩
  rcases v with v | m | f
  · rcases d with d | d <;> cases b <;>
      simp [trackRow,vertex,checkerboardTrackVertexDart,MultiGraph.dartPair,checkerboardTrackGraph,
        List.mem_map,member_point_orbit]
  · have exactName : code.checkerboardEdgeName well m.val = m := by
      apply Subtype.ext
      exact min_eq_left m.prop.le
    have nameRead (d : Fin code.dartCount) :
        code.checkerboardEdgeName well d = m ↔ d = m.val ∨ d = code.pairing m.val := by
      change _ ↔ code.SamePhysicalEdge d m.val
      rw [← checkerboardEdgeName_eq_iff_samePhysicalEdge,exactName]
    rcases d with d | d <;> cases b <;>
      simp [trackRow,midpointRow,
        MultiGraph.dartPair,checkerboardTrackGraph,nameRead]
  · rcases d with d | d <;> cases b <;>
      simp [trackRow,centre,checkerboardTrackFaceDart,MultiGraph.dartPair,checkerboardTrackGraph,
        List.mem_map,member_face_orbit]

/-- The exact rotation rows on the literal original track arcs. -/
def checkerboardTrackRows : RotationRows (code.checkerboardTrackGraph well) where
  row := trackRow well
  nodup := trackRow_nodup well
  mem := trackRow_mem well

abbrev CheckerboardTrackRotation.rotate := (checkerboardTrackRows well).rotation

private theorem portList_next (q : Perm (Fin code.dartCount)) (d a : Fin code.dartCount)
    (member : a ∈ orbitPortList q d) :
    (orbitPortList q d).formPerm a = q a := by
  have reaches := orbitPortList_next_eq_rotation q d a member
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp member
  rw [List.formPerm_apply_getElem _ (orbitPortList_nodup _ _) i hi]
  rw [List.next_getElem _ (orbitPortList_nodup _ _) i hi] at reaches
  exact reaches

/-- The track rotation acts on vertex tracks as the map rotation. -/
theorem checkerboardTrackRotation_vertex (d : Fin code.dartCount) :
    rotate well (vertex d) = vertex (code.rotation d) := by
  let v : OrbitQuotient (p well) := ⟦d⟧
  have mem : d ∈ orbitPortList (p well) v.out := (member_point_orbit _ _ _).mpr rfl
  rw [RotationRows.rotation_apply]
  change ((orbitPortList (p well) v.out).map vertex).formPerm (vertex d) = _
  rw [map_formPerm_apply vertex (fun _ _ eq => Sum.inl.inj (congrArg Prod.fst eq)) _
    (orbitPortList_nodup _ _) mem,portList_next _ _ _ mem]
  rfl

/-- The track rotation acts on face centres as the inverse face permutation. -/
theorem checkerboardTrackRotation_face (d : Fin code.dartCount) :
    rotate well (centre d) = centre ((face well).symm d) := by
  let f : OrbitQuotient (face well) := ⟦d⟧
  have mem : d ∈ orbitPortList (face well).symm f.out := (member_face_orbit _ _ _).mpr rfl
  rw [RotationRows.rotation_apply]
  change ((orbitPortList (face well).symm f.out).map centre).formPerm (centre d) = _
  rw [map_formPerm_apply centre (fun _ _ eq => Sum.inr.inj (congrArg Prod.fst eq)) _
    (orbitPortList_nodup _ _) mem,portList_next _ _ _ mem]

include well in
private theorem midpointRow_steps (d : Fin code.dartCount) :
    (midpointRow d).formPerm (primal d) = dual d ∧
    (midpointRow d).formPerm (dual d) = primal (code.pairing d) ∧
    (midpointRow d).formPerm (primal (code.pairing d)) = dual (code.pairing d) ∧
    (midpointRow d).formPerm (dual (code.pairing d)) = primal d := by
  refine ⟨?_,?_,?_,?_⟩
  · exact List.formPerm_apply_getElem _ (midpointRow_nodup well d) 0 (by simp [midpointRow])
  · exact List.formPerm_apply_getElem _ (midpointRow_nodup well d) 1 (by simp [midpointRow])
  · exact List.formPerm_apply_getElem _ (midpointRow_nodup well d) 2 (by simp [midpointRow])
  · exact List.formPerm_cons_concat_apply_last (primal d) (dual (code.pairing d))
      [dual d,primal (code.pairing d)]

/-- The track rotation sends a primal track to the dual track of the dart. -/
theorem checkerboardTrackRotation_primal (d : Fin code.dartCount) :
    rotate well (primal d) = dual d := by
  rw [RotationRows.rotation_apply]
  change (midpointRow (code.checkerboardEdgeName well d).val).formPerm (primal d) = _
  change (midpointRow (min d (code.pairing d))).formPerm (primal d) = _
  rcases le_total d (code.pairing d) with ordered | ordered
  · rw [min_eq_left ordered]
    exact (midpointRow_steps well d).1
  · rw [min_eq_right ordered]
    simpa only [well.2.1 d] using (midpointRow_steps well (code.pairing d)).2.2.1

/-- The track rotation sends a dual track to the primal track of the mate. -/
theorem checkerboardTrackRotation_dual (d : Fin code.dartCount) :
    rotate well (dual d) = primal (code.pairing d) := by
  rw [RotationRows.rotation_apply]
  change (midpointRow (min d (code.pairing d))).formPerm (dual d) = _
  rcases le_total d (code.pairing d) with ordered | ordered
  · rw [min_eq_left ordered]
    exact (midpointRow_steps well d).2.1
  · rw [min_eq_right ordered]
    simpa only [well.2.1 d] using (midpointRow_steps well (code.pairing d)).2.2.2

end SymPlGH.Source.MapCode
