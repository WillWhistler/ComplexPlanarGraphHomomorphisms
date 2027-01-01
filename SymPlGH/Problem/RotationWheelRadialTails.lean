module

public import SymPlGH.Bridge.RotationWheelConnectorPaths

/-!
# Straight tails at the original wheel sockets

Each rail can be joined to the two vertices of its original edge by
radial segments inside the corresponding disjoint disks. The
intersection statements also apply to parallel edges and loops.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Bridge.RotationWheel

open Set unitInterval
open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.MultiGraph.PolygonalDrawing.TwoSidedStripData
open PlanarHom.PlanarityLRRealization PlanarHom.RadialPottsAssemblyGeometry

variable {V E : Type} [Fintype V] [Fintype E] {G : MultiGraph V E}
  [DecidableEq (Dart E)] {R : RotationRows G}
  {d : PolygonalDrawing (graph R)} {D : d.TwoSidedStripData} {positive : Bool}
  {rays : Dart (Edge E) → Plane} {F : ∀ a, D.EndpointFan positive a (rays a)}
  (C : CircleClipping F (ContinuousMap.id I))

abbrev center_rotationWheelRadialTails (v : V) : Plane := d.drawing.point (.inr v)
/-- The socket of a dart on the wheel. -/
abbrev spokeSocket (a : Dart E) : Plane := C.port (spokeCenter a) 0

/-- The actual straight segment from an original vertex to its named cut port. -/
def spokeTail (a : Dart E) : Path (center_rotationWheelRadialTails (d := d) (G.dartPair a).1) (spokeSocket C a) :=
  Path.segment _ _

/-- Spoke sockets are injective. -/
theorem spokeSocket_injective : Function.Injective (spokeSocket C) := by
  intro a b equal
  exact Sum.inr.inj (Sum.inr.inj (congrArg Prod.fst (C.port_injective equal).1))

/-- The spoke tail of a dart at time `t` is the vertex centre plus `t` times the radius in the
    spoke direction. -/
theorem spokeTail_eq (a : Dart E) (t : I) :
    spokeTail C a t =
      center_rotationWheelRadialTails (d := d) (G.dartPair a).1 + ((t : ℝ)*C.radius) • normalizedFan F (spokeCenter a) 0 := by
  change AffineMap.lineMap (center_rotationWheelRadialTails (d := d) (G.dartPair a).1) (spokeSocket C a) (t : ℝ) = _
  rw [show spokeSocket C a = _ from C.port_formula (spokeCenter a) 0]
  simp only [spokeCenter_host,AffineMap.lineMap_apply_module,smul_add,smul_smul]
  rw [← add_assoc,← add_smul,sub_add_cancel,one_smul]
  rfl

/-- The spoke tail at time `t` is at distance `t` times the radius from its centre. -/
theorem spokeTail_radius (a : Dart E) (t : I) :
    rayLength (spokeTail C a t - center_rotationWheelRadialTails (d := d) (G.dartPair a).1) = (t : ℝ)*C.radius := by
  rw [spokeTail_eq,add_sub_cancel_left,rayLength_smul,
    abs_of_nonneg (mul_nonneg t.2.1 C.radius_pos.le),normalizedFan_circle,mul_one]

/-- Spoke tails lie in the host disk. -/
theorem spokeTail_mem_disk (a : Dart E) (t : I) :
    spokeTail C a t ∈ C.hostDisk (.inr (G.dartPair a).1) := by
  change rayLength (spokeTail C a t - center_rotationWheelRadialTails (d := d) (G.dartPair a).1) ≤ C.radius
  rw [spokeTail_radius]
  nlinarith [t.2.2,C.radius_pos]

/-- Two spoke tails meet only at a common vertex and time, and at different darts only at the
    centre. -/
theorem spokeTail_intersection {a b : Dart E} {s t : I}
    (equal : spokeTail C a s = spokeTail C b t) :
    (G.dartPair a).1 = (G.dartPair b).1 ∧ s = t ∧ (a = b ∨ s = 0) := by
  have site : (G.dartPair a).1 = (G.dartPair b).1 := by
    by_contra apart
    exact Set.disjoint_left.mp (C.disks_disjoint _ _ (fun h => apart (Sum.inr.inj h)))
      (spokeTail_mem_disk C a s) (equal.symm ▸ spokeTail_mem_disk C b t)
  have length := congrArg (fun p : Plane => rayLength (p - center_rotationWheelRadialTails (d := d) (G.dartPair a).1)) equal
  have other : rayLength (spokeTail C b t - center_rotationWheelRadialTails (d := d) (G.dartPair a).1) = (t : ℝ)*C.radius :=
    site.symm ▸ spokeTail_radius C b t
  have time : s = t := by
    rw [spokeTail_radius,other] at length
    exact Subtype.ext (mul_right_cancel₀ C.radius_pos.ne' length)
  refine ⟨site,time,?_⟩
  subst t
  by_cases hs : s = 0
  · exact Or.inr hs
  left
  have nonzero : (s : ℝ)*C.radius ≠ 0 := by
    apply mul_ne_zero _ C.radius_pos.ne'
    exact fun h => hs (Subtype.ext h)
  apply spokeSocket_injective C
  have raysEqual : normalizedFan F (spokeCenter a) 0 = normalizedFan F (spokeCenter b) 0 := by
    rw [spokeTail_eq,spokeTail_eq,site,add_right_inj] at equal
    exact smul_right_injective Plane nonzero equal
  rw [show spokeSocket C a = _ from C.port_formula (spokeCenter a) 0,
    show spokeSocket C b = _ from C.port_formula (spokeCenter b) 0,
    spokeCenter_host,spokeCenter_host,site]
  exact congrArg (fun u : Plane => d.drawing.point (.inr (G.dartPair b).1) + C.radius • u) raysEqual

/-- Each spoke tail is injective. -/
theorem spokeTail_injective (a : Dart E) : Function.Injective (spokeTail C a) :=
  fun _ _ equal => (spokeTail_intersection C equal).2.1

/-- A spoke tail reaches a vertex centre only at its own vertex at time 0. -/
theorem spokeTail_eq_center {a : Dart E} {s : I} {v : V}
    (equal : spokeTail C a s = center_rotationWheelRadialTails (d := d) v) : (G.dartPair a).1 = v ∧ s = 0 := by
  have site : (G.dartPair a).1 = v := by
    by_contra apart
    apply Set.disjoint_left.mp (C.disks_disjoint _ _ (fun h => apart (Sum.inr.inj h)))
      (spokeTail_mem_disk C a s)
    rw [equal]
    change rayLength (center_rotationWheelRadialTails (d := d) v - center_rotationWheelRadialTails (d := d) v) ≤ C.radius
    simpa [rayLength] using C.radius_pos.le
  have time := spokeTail_radius C a s
  rw [equal,site,sub_self,show rayLength (0 : Plane) = 0 by simp [rayLength]] at time
  exact ⟨site,Subtype.ext ((mul_eq_zero.mp time.symm).resolve_right C.radius_pos.ne')⟩

/-- A rail meets a radial tail only at its own correctly named endpoint. -/
theorem railPath_spokeTail_contact {e : E} {a : Dart E} {s t : I}
    (equal : railPath R C e t = spokeTail C a s) :
    s = 1 ∧ ((a = (e,true) ∧ t = 0) ∨ (a = (e,false) ∧ t = 1)) := by
  have disk : railPath R C e t ∈ C.hostDisk (.inr (G.dartPair a).1) :=
    equal.symm ▸ spokeTail_mem_disk C a s
  have atEnd {b : Dart E} (site : (G.dartPair b).1 = (G.dartPair a).1)
      (contact : spokeSocket C b = spokeTail C a s) : s = 1 ∧ a = b := by
    have length := spokeTail_radius C a s
    rw [← contact,show spokeSocket C b = _ from C.port_formula (spokeCenter b) 0,
      spokeCenter_host,site,add_sub_cancel_left,rayLength_smul,abs_of_pos C.radius_pos,
        normalizedFan_circle,mul_one] at length
    have time : s = 1 := by
      apply Subtype.ext
      change (s : ℝ) = 1
      apply mul_right_cancel₀ C.radius_pos.ne'
      simpa only [one_mul] using length.symm
    have same := (spokeTail C a).target
    rw [← time,← contact] at same
    exact ⟨time,(spokeSocket_injective C same).symm⟩
  rcases (railPath_mem_hostDisk_iff R C e (G.dartPair a).1 t).mp disk with ⟨rfl,site⟩ | ⟨rfl,site⟩
  · rw [Path.source] at equal
    obtain ⟨time,same⟩ := atEnd (b := (e,true)) site equal
    exact ⟨time,Or.inl ⟨same,rfl⟩⟩
  · rw [Path.target] at equal
    obtain ⟨time,same⟩ := atEnd (b := (e,false)) site equal
    exact ⟨time,Or.inr ⟨same,rfl⟩⟩

end SymPlGH.Bridge.RotationWheel
