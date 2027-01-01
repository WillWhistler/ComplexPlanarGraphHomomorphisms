module

public import SymPlGH.Problem.PlaneOrientation
public import SymPlGH.Problem.VertexRayAlignedChart

/-!
# Positively oriented radial charts and edge strips

Reflecting radial coordinates keeps the vertex disk and every
original arm parameter. Reflecting the transverse coordinate of a
strip keeps its full physical image and every core parameter.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.PlaneOrientation

open Set MultiGraph RadialPottsAssemblyGeometry

/-- A radial chart is positively oriented. -/
theorem planeSign_eq_one_of_radial (F : Plane ≃ₜ Plane)
    (radial : ∀ p : Plane, p ≠ 0 → ∃ a : ℝ, 0 < a ∧ F p - F 0 = a • p) :
    planeSign F = 1 := by
  apply windingAt_eq_one_of_radial
  intro t
  let d : Circle := Circle.exp (2 * Real.pi * (t : ℝ))
  let C := Complex.equivRealProdCLM
  have away : C (d : ℂ) ≠ 0 := fun zero => d.coe_ne_zero (C.injective (zero.trans (C.map_zero).symm))
  obtain ⟨a,pos,read⟩ := radial (C (d : ℂ)) away
  refine ⟨a,pos,?_⟩
  change C.symm (F (C ((0 : ℂ) + ((1 : ℝ) : ℂ) * (d : ℂ)))) - C.symm (F (C 0)) = (a : ℂ) * (d : ℂ)
  rw [Complex.ofReal_one,one_mul,zero_add,C.map_zero,← map_sub,read,map_smul,C.symm_apply_apply]
  rfl

/-- The round vertex disk chart is positively oriented. -/
theorem planeSign_roundVertexDiskChart (centre : Plane) {r : ℝ} (positive : 0 < r) :
    planeSign (roundVertexDiskChart centre positive) = 1 := by
  apply planeSign_eq_one_of_radial
  intro p live
  let a := ‖p‖ / rayLength p
  have pos : 0 < a := div_pos (norm_pos_iff.mpr live) (rayLength_pos_of_ne_zero live)
  refine ⟨r*a,mul_pos positive pos,?_⟩
  change (centre + r • DiskSquareMap.roundMap p) -
    (centre + r • DiskSquareMap.roundMap 0) = (r*a) • p
  rw [show DiskSquareMap.roundMap 0 = 0 by simp [DiskSquareMap.roundMap],smul_zero,add_zero,
    add_sub_cancel_left,DiskSquareMap.roundMap,smul_smul]

/-- The canonical passage from square to round disk
coordinates does not change the chart orientation. -/
theorem planeSign_roundDiskChart (H : Plane ≃ₜ Plane) : planeSign (roundDiskChart H) = planeSign H := by
  have disk : DiskSquareMap.squareHomeomorph.symm =
      roundVertexDiskChart 0 (zero_lt_one : (0 : ℝ) < 1) := by
    apply Homeomorph.ext
    intro p
    change DiskSquareMap.roundMap p = 0 + (1 : ℝ) • DiskSquareMap.roundMap p
    rw [one_smul,zero_add]
  have pos : planeSign DiskSquareMap.squareHomeomorph = 1 := by
    rw [← planeSign_symm, disk]
    exact planeSign_roundVertexDiskChart 0 zero_lt_one
  change planeSign (DiskSquareMap.squareHomeomorph.trans H) = planeSign H
  rw [planeSign_trans,pos,one_mul]

/-- The orientation sign of a plane homeomorphism is invariant under conjugation. -/
theorem planeSign_conjugate (H F : Plane ≃ₜ Plane) :
    planeSign ((H.symm.trans F).trans H) = planeSign F := by
  rw [planeSign_trans,planeSign_trans,planeSign_symm]
  rcases planeSign_cases H with positive | negative
  · rw [positive,one_mul,mul_one]
  · rw [negative,neg_one_mul,Int.mul_neg_one,neg_neg]

/-- Height reflection commutes with real scaling. -/
theorem reflectHeight_smul (r : ℝ) (p : Plane) : reflectHeight (r • p) = r • reflectHeight p := by
  apply Prod.ext
  · rfl
  · change -(r * p.2) = r * -p.2
    ring

/-- Height reflection preserves the ray length. -/
theorem rayLength_reflectHeight (p : Plane) : rayLength (reflectHeight p) = rayLength p := by
  rw [reflectHeight_apply,rayLength,rayLength]
  simp only [neg_sq]

theorem reflectHeight_image_radialBall (r : ℝ) :
    reflectHeight '' {p : Plane | rayLength p ≤ r} = {p : Plane | rayLength p ≤ r} := by
  ext x
  constructor
  · rintro ⟨p,whereP,rfl⟩
    change rayLength (reflectHeight p) ≤ r
    rwa [rayLength_reflectHeight]
  · intro whereX
    obtain ⟨p,rfl⟩ := reflectHeight.surjective x
    refine ⟨p,?_,rfl⟩
    change rayLength p ≤ r
    exact (rayLength_reflectHeight p) ▸ (show rayLength (reflectHeight p) ≤ r from whereX)

theorem reflectHeight_image_segment_zero (p : Plane) :
    reflectHeight '' segment ℝ 0 p = segment ℝ 0 (reflectHeight p) := by
  rw [segment_eq_image, segment_eq_image, image_image]
  congr 1
  funext t
  simp only [smul_zero,zero_add,reflectHeight_smul]

end PlanarHom.PlaneOrientation

namespace PlanarHom.MultiGraph.PlaneDrawing

open Set PlaneOrientation RadialPottsAssemblyGeometry RibbonDrawing

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G}

namespace ExactDrawingVertexDisk

variable {v : V} {U : Set Plane}

/-- Reverse the radial coordinates while keeping every literal
vertex disk, physical path and original cut time. -/
def reflectCoordinates (C : ExactDrawingVertexDisk D v U) : ExactDrawingVertexDisk D v U :=
  { C with
    coordinates := C.coordinates.trans reflectHeight
    direction := reflectHeight ∘ C.direction
    round := by
      change (reflectHeight ∘ C.coordinates) '' C.disk = _
      rw [image_comp,C.round,reflectHeight_image_radialBall]
    root_exact := by
      change reflectHeight (C.coordinates (D.point v)) = 0
      rw [C.root_exact]
      exact (reflectHeight_apply 0).trans (by simp)
    direction_injective := reflectHeight.injective.comp C.direction_injective
    direction_unit := fun a => (rayLength_reflectHeight _).trans (C.direction_unit a)
    arm_exact := by
      intro a t
      change reflectHeight (C.coordinates (D.dartPath a.val
        (middleParameter 0 (C.cut a) (C.cut_pos a).le t))) = _
      rw [C.arm_exact,reflectHeight_smul]
      rfl
    support_exact := by
      change (reflectHeight ∘ C.coordinates) '' (D.support ∩ C.disk) = _
      rw [image_comp,C.support_exact,image_insert_eq,image_iUnion]
      have zero : reflectHeight 0 = 0 := (reflectHeight_apply 0).trans (by simp)
      rw [zero]
      congr 1
      apply congrArg Set.iUnion
      funext a
      rw [reflectHeight_image_segment_zero,reflectHeight_smul]
      rfl }

/-- Choose the radial atlas so that both the coordinates and the
corresponding ray-aligned disk chart have positive orientation. -/
theorem exists_positiveRadialCharts (C : ExactDrawingVertexDisk D v U) :
    ∃ B : ExactDrawingVertexDisk D v U, B.disk = C.disk ∧ B.cut = C.cut ∧
      planeSign B.coordinates = 1 ∧ planeSign B.rayAligned.chart = 1 := by
  have radialChart (B : ExactDrawingVertexDisk D v U) (positive : planeSign B.coordinates = 1) :
      planeSign B.rayAligned.chart = 1 := by
    change planeSign ((roundVertexDiskChart 0 B.radius_pos).trans B.coordinates.symm) = 1
    rw [planeSign_trans,planeSign_roundVertexDiskChart,planeSign_symm,positive,one_mul]
  rcases planeSign_cases C.coordinates with positive | negative
  · exact ⟨C,rfl,rfl,positive,radialChart C positive⟩
  let B := C.reflectCoordinates
  have pos : planeSign B.coordinates = 1 := by
    change planeSign (C.coordinates.trans reflectHeight) = 1
    rw [planeSign_trans,negative,planeSign_reflectHeight]
    decide
  exact ⟨B,rfl,rfl,pos,radialChart B pos⟩

end ExactDrawingVertexDisk

namespace ExactDrawingEdgeStrip

variable {U : V → Set Plane} {C : ∀ v, ExactDrawingVertexDisk D v (U v)}
  {e : E} {R : Set Plane}

private def reflectTransverse (S : ExactDrawingEdgeStrip C e R) : ExactDrawingEdgeStrip C e R :=
  { S with
    chart := reflectHeight.trans S.chart
    axis := fun t => by simpa only [Homeomorph.trans_apply,reflectHeight_apply,neg_zero] using S.axis t
    within := fun x y hx hy => S.within x (-y) hx (by rwa [abs_neg])
    contact := fun v x y hx hy => S.contact v x (-y) hx (by rwa [abs_neg])
    cap_frontier := fun y hy => S.cap_frontier (-y) (by rwa [abs_neg]) }

private theorem reflectTransverse_closedStrip (S : ExactDrawingEdgeStrip C e R) :
    S.reflectTransverse.closedStrip = S.closedStrip := by
  have negWidth {v : ℝ} (h : v ∈ Icc (-S.width) S.width) : -v ∈ Icc (-S.width) S.width := by
    obtain ⟨low,high⟩ := h
    exact ⟨by linarith [high],by linarith [low]⟩
  ext x
  constructor
  · rintro ⟨⟨u,v⟩,⟨hu,hv⟩,eq⟩
    exact ⟨(u,-v),⟨hu,negWidth hv⟩,eq⟩
  · rintro ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩
    refine ⟨(u,-v),⟨hu,negWidth hv⟩,?_⟩
    change S.chart (u,- -v) = S.chart (u,v)
    rw [neg_neg]

/-- The positively oriented strip has exactly the same closed
support as the supplied strip. The old edge core remains its axis. -/
theorem exists_positiveStripChart (S : ExactDrawingEdgeStrip C e R) :
    ∃ T : ExactDrawingEdgeStrip C e R, T.closedStrip = S.closedStrip ∧ planeSign T.chart = 1 := by
  rcases planeSign_cases S.chart with positive | negative
  · exact ⟨S,rfl,positive⟩
  refine ⟨S.reflectTransverse,S.reflectTransverse_closedStrip,?_⟩
  change planeSign (reflectHeight.trans S.chart) = 1
  rw [planeSign_trans,planeSign_reflectHeight,negative]
  decide

end ExactDrawingEdgeStrip

end PlanarHom.MultiGraph.PlaneDrawing
