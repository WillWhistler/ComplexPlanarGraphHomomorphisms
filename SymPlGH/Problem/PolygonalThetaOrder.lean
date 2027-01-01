module

public import SymPlGH.Problem.Measured.MeasuredThetaCyclicOrder
public import PlanarHom.OccurrenceKasteleynFanOrientation

/-!
# Measured theta order from the actual signed strips

The central lanes of the three original paths use transverse
parameter zero. A second slice of the first band gives the fourth
lane. Its two endpoint orders come from the same signed strip.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PolygonalDrawing.TwoSidedStripData.CircleClipping

open PlanarHom Kasteleyn RadialPottsAssemblyGeometry Set unitInterval CirclePoleChart

variable {V E : Type} [Fintype V] [Fintype E] {G : MultiGraph V E}
variable {d : PolygonalDrawing G} {D : d.TwoSidedStripData} {rays : Dart E → Plane}
variable {F : ∀ a, D.EndpointFan false a (rays a)}

private theorem height_off_other_fan {u : V} (H : HostFanChart F u) {a b : HostDart G u} (different : b ≠ a)
    (t : I) : H.height b t < H.lower a ∨ H.upper a < H.height b t := by
  have inside : H.height b t ∈ Icc (H.lower b) (H.upper b) := by
    rw [← H.height_range b]
    exact mem_range_self t
  rcases H.intervals_ordered different with before | after
  · exact Or.inl (inside.2.trans_lt before)
  · exact Or.inr (after.trans_le inside.1)

private theorem clippingId_injective : Function.Injective (ContinuousMap.id I) := Function.injective_id

private abbrev bandIndex : Fin 4 → Fin 3 := ![0,1,2,0]
private abbrev lateral : Fin 4 → I := ![0,0,0,1]

private def thetaRail (C : CircleClipping F (ContinuousMap.id I)) (e : Fin 3 → E) (i : Fin 4) : C(I,Plane) :=
  ⟨fun t => C.band clippingId_injective (e (bandIndex i)) (t,lateral i),
    (C.band clippingId_injective (e (bandIndex i))).continuous.comp (continuous_id.prodMk continuous_const)⟩

/-- Three named bands of a measured polygonal theta have opposite
cyclic orders at their two actual endpoint circles. Paths that are
concatenated into one polygonal edge keep their original endpoint
germs in this statement. -/
theorem theta_cyclicOrder (C : CircleClipping F (ContinuousMap.id I))
    {x y : V} (apart : x ≠ y) (H : HostFanChart F x) (J : HostFanChart F y)
    (e : Fin 3 → E) (injective : Function.Injective e)
    (starts : ∀ i, G.src (e i) = x) (ends : ∀ i, G.dst (e i) = y) :
    let source (i : Fin 3) : HostDart G x := ⟨(e i,true),starts i⟩
    let target (i : Fin 3) : HostDart G y := ⟨(e i,false),ends i⟩
    CyclicHeightOrder (H.height (source 0) 0) (H.height (source 1) 0) (H.height (source 2) 0) ↔
      CyclicHeightOrder (J.height (target 0) 0) (J.height (target 2) 0) (J.height (target 1) 0) := by
  let source (i : Fin 3) : HostDart G x := ⟨(e i,true),starts i⟩
  let target (i : Fin 3) : HostDart G y := ⟨(e i,false),ends i⟩
  let xs (i : Fin 4) := H.height (source (bandIndex i)) (lateral i)
  let ys (i : Fin 4) := J.height (target (bandIndex i)) (lateral i)
  let R := thetaRail C e
  have atLeft (i : Fin 4) : R i 0 = measuredCirclePoint (d.drawing.point x) C.radius H.pole (xs i) := by
    change C.band clippingId_injective _ _ = _
    rw [C.band_zero]
    calc
      _ = C.port (source (bandIndex i)).val (lateral i) := by
        rw [C.port_formula]
        rfl
      _ = _ := (C.hostCircleMap_port H (source (bandIndex i)) (lateral i)).symm
  have atRight (i : Fin 4) : R i 1 = measuredCirclePoint (d.drawing.point y) C.radius J.pole (ys i) := by
    change C.band clippingId_injective (e (bandIndex i)) ((1 : I), lateral i) = _
    rw [C.band_one]
    calc
      _ = C.port (target (bandIndex i)).val (lateral i) := by
        rw [C.port_formula]
        rfl
      _ = _ := (C.hostCircleMap_port J (target (bandIndex i)) (lateral i)).symm
  have clearLeft (i : Fin 4) (t : I) (later : t ≠ 0) : C.radius < rayLength (R i t-d.drawing.point x) := by
    change C.radius < rayLength (C.band clippingId_injective (e (bandIndex i)) (t,lateral i)-d.drawing.point x)
    by_cases last : t = 1
    · rw [last]
      exact C.band_one_outside_other clippingId_injective _ _ _ ((ends _).trans_ne apart.symm)
    · exact C.band_outside clippingId_injective _ _ (PlaneDrawing.inside_of_ne_endpoints later last) _
  have clearRight (i : Fin 4) (t : I) (earlier : t ≠ 1) : C.radius < rayLength (R i t-d.drawing.point y) := by
    change C.radius < rayLength (C.band clippingId_injective (e (bandIndex i)) (t,lateral i)-d.drawing.point y)
    by_cases first : t = 0
    · rw [first]
      exact C.band_zero_outside_other clippingId_injective _ _ _ ((starts _).trans_ne apart)
    · exact C.band_outside clippingId_injective _ _ (PlaneDrawing.inside_of_ne_endpoints first earlier) _
  have circleClear (p : Plane) (onCircle : rayLength (p-d.drawing.point y) = C.radius) :
      C.radius < rayLength (p-d.drawing.point x) := by
    apply lt_of_not_ge
    intro hit
    exact Set.disjoint_left.mp (C.disks_disjoint x y apart) hit onCircle.le
  have tracksApart : Pairwise fun i j => Disjoint (range (R i)) (range (R j)) := by
    intro i j different
    apply Set.disjoint_left.mpr
    rintro _ ⟨t,rfl⟩ ⟨u,same⟩
    have bandRead := C.band_joint_injective clippingId_injective (e (bandIndex j)) (e (bandIndex i))
      (u,lateral j) (t,lateral i) same
    have edgeRead : bandIndex j = bandIndex i := injective bandRead.1
    have slotRead : lateral j = lateral i := congrArg Prod.snd bandRead.2
    apply different
    fin_cases i <;> fin_cases j <;> simp_all [bandIndex,lateral]
  have leftAnti : StrictAnti (H.height (source 0)) := by
    simpa [source] using H.height_orientation (source 0)
  have rightMono : StrictMono (J.height (target 0)) := by
    simpa [target] using J.height_orientation (target 0)
  have leftLane : xs 3 < xs 0 := leftAnti zero_lt_one
  have rightLane : ys 0 < ys 3 := rightMono zero_lt_one
  have leftNe {i : Fin 3} (ne : i ≠ 0) : source i ≠ source 0 := by
    intro same
    exact ne (injective (congrArg (fun a : HostDart G x => a.val.1) same))
  have rightNe {i : Fin 3} (ne : i ≠ 0) : target i ≠ target 0 := by
    intro same
    exact ne (injective (congrArg (fun a : HostDart G y => a.val.1) same))
  have lowLeft : H.lower (source 0) = xs 3 := by
    rw [H.lower_eq_enter]
    rfl
  have highLeft : H.upper (source 0) = xs 0 := by
    rw [H.upper_eq_exit]
    rfl
  have lowRight : J.lower (target 0) = ys 0 := by
    rw [J.lower_eq_enter]
    rfl
  have highRight : J.upper (target 0) = ys 3 := by
    rw [J.upper_eq_exit]
    rfl
  have leftAway : (xs 1 < xs 3 ∨ xs 0 < xs 1) ∧ (xs 2 < xs 3 ∨ xs 0 < xs 2) := by
    rw [← lowLeft,← highLeft]
    exact ⟨height_off_other_fan H (leftNe (show (1 : Fin 3) ≠ 0 by decide)) 0,
      height_off_other_fan H (leftNe (show (2 : Fin 3) ≠ 0 by decide)) 0⟩
  have rightAway : (ys 1 < ys 0 ∨ ys 3 < ys 1) ∧ (ys 2 < ys 0 ∨ ys 3 < ys 2) := by
    rw [← lowRight,← highRight]
    exact ⟨height_off_other_fan J (rightNe (show (1 : Fin 3) ≠ 0 by decide)) 0,
      height_off_other_fan J (rightNe (show (2 : Fin 3) ≠ 0 by decide)) 0⟩
  exact opposite_measuredThetaCyclicOrder R _ _ C.radius_pos C.radius_pos H.pole_circle J.pole_circle
    xs ys atLeft atRight clearLeft clearRight circleClear tracksApart leftLane rightLane leftAway rightAway

end PlanarHom.MultiGraph.PolygonalDrawing.TwoSidedStripData.CircleClipping
