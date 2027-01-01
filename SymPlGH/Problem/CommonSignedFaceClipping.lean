module

public import PlanarHom.RadialPottsAssemblyRibbonCircleClip

/-!
# Both displaced face sides at the same original vertex circles

The original centerline is fixed. Both signed copies of every
occurrence can end at one chosen family of small vertex circles.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PolygonalDrawing.TwoSidedStripData

open Kasteleyn PlanarHom.PlanarityLRRealization PlanarHom.RadialPottsAssemblyGeometry
open unitInterval Set Topology
open scoped Classical

variable {V E : Type} [Fintype V] [Fintype E] {G : MultiGraph V E}
variable {d : PolygonalDrawing G} {D : d.TwoSidedStripData} {ray : Dart E → Plane}

/-- Clip both literal strip sides at the same radius, below any supplied
positive bound. The source germs and the longitudinal occurrence names
are the same for both sides. -/
theorem exists_sameRadiusSignedClipping (fans : ∀ side a, D.EndpointFan side a (ray a))
    (τ : C(I,I)) (injective : Function.Injective τ) {bound : ℝ} (positive : 0 < bound) :
    ∃ r : ℝ, 0 < r ∧ r < bound ∧ ∃ clip : ∀ side, CircleClipping (fans side) τ,
      ∀ side, (clip side).radius = r := by
  choose limit limitPos atRadius using fun side : Bool => exists_circleClipping_atSmallRadii (fans side) τ injective
  obtain ⟨shared,sharedPos,small⟩ := PlaneDrawing.finite_positive_lower_bound limit limitPos
  let r := min shared bound / 2
  have low : 0 < min shared bound := lt_min sharedPos positive
  have positiveR : 0 < r := half_pos low
  have within : r < min shared bound := half_lt_self low
  choose clip exactRadius using fun side : Bool =>
    atRadius side r positiveR (within.trans_le ((min_le_left _ _).trans (small side)))
  exact ⟨r,positiveR,within.trans_le (min_le_right _ _),clip,exactRadius⟩

namespace CircleClipping

variable {side : Bool} {fans : ∀ a, D.EndpointFan side a (ray a)} {τ : C(I,I)}

/-- A noncentral point of a clipped band avoids the full original drawing,
even at its circle endpoints. -/
theorem band_avoids_original (C : CircleClipping fans τ) (injective : Function.Injective τ)
    (e : E) (p : I × I) (away : 0 < (τ p.2 : ℝ)) : C.band injective e p ∉ d.drawing.support := by
  rw [band_apply]
  exact D.sideRibbon_not_mem_support side e _ _
    (RibbonDrawing.middleParameter_inside _ _ _ (C.left_inside e p.2) (C.right_inside e p.2) p.1) away

end CircleClipping

variable {fans : ∀ side a, D.EndpointFan side a (ray a)} {τ : C(I,I)}

/-- Opposite clipped sides can meet only at the original centerline.
The conclusion keeps the literal original edge occurrence. -/
theorem opposite_clippedBand_read (C₁ : CircleClipping (fans true) τ)
    (C₂ : CircleClipping (fans false) τ) (injective : Function.Injective τ)
    (e f : E) (p q : I × I) (equal : C₁.band injective e p = C₂.band injective f q) :
    e = f ∧ τ p.2 = 0 ∧ τ q.2 = 0 := by
  rw [CircleClipping.band_apply,CircleClipping.band_apply] at equal
  obtain ⟨edges,_,first,last⟩ := D.sideRibbon_opposite_intersection
    (RibbonDrawing.middleParameter_inside _ _ _ (C₁.left_inside e p.2) (C₁.right_inside e p.2) p.1)
    (RibbonDrawing.middleParameter_inside _ _ _ (C₂.left_inside f q.2) (C₂.right_inside f q.2) q.1) equal
  exact ⟨edges,first,last⟩

/-- The two noncentral displaced tracks of every edge, all on the same
source drawing and ending on the same vertex circles. -/
theorem exists_displacedFaceSides_withOldTime (fans : ∀ side a, D.EndpointFan side a (ray a))
    (τ : C(I,I)) (injective : Function.Injective τ) (top : 0 < (τ 1 : ℝ))
    {bound : ℝ} (positive : 0 < bound) :
    ∃ r : ℝ, 0 < r ∧ r < bound ∧ ∃ path : E × Bool → C(I,Plane),
      (∀ e b, path (e,b) 0 = d.drawing.point (G.src e) + r • circleRay ((fans b (e,true)).direction (τ 1))) ∧
      (∀ e b, path (e,b) 1 = d.drawing.point (G.dst e) + r • circleRay ((fans b (e,false)).direction (τ 1))) ∧
      (∀ a, Function.Injective (path a)) ∧
      Pairwise (fun a b => Disjoint (range (path a)) (range (path b))) ∧
      (∀ a t, path a t ∉ d.drawing.support) ∧
      (∀ a t, Inside t → ∀ v : V, r < rayLength (path a t-d.drawing.point v)) ∧
      ∀ a t, ∃ u : I, Inside u ∧ path a t = (D.sideRibbon a.2).band a.1 (u,τ 1) := by
  obtain ⟨r,live,small,C,atRadius⟩ := exists_sameRadiusSignedClipping fans τ injective positive
  let path (a : E × Bool) : C(I,Plane) :=
    { toFun := fun t => (C a.2).band injective a.1 (t,1)
      continuous_toFun := ((C a.2).band injective a.1).continuous.comp
        (continuous_id.prodMk continuous_const) }
  have point (a : E × Bool) (t : I) : path a t = (C a.2).band injective a.1 (t,1) := rfl
  refine ⟨r,live,small,path,?_,?_,?_,?_,?_,?_,?_⟩
  · intro e b
    rw [point]
    change (C b).band injective e (0,1) = _
    first | rw [(C b).band_zero injective e 1,atRadius] | (dsimp only; rw [(C b).band_zero injective e 1,atRadius])
  · intro e b
    rw [point]
    change (C b).band injective e (1,1) = _
    first | rw [(C b).band_one injective e 1,atRadius] | (dsimp only; rw [(C b).band_one injective e 1,atRadius])
  · intro a s t equal
    exact congrArg Prod.fst (((C a.2).band_isClosedEmbedding injective a.1).injective equal)
  · rintro ⟨e,b⟩ ⟨f,c⟩ different
    by_cases same : b = c
    · subst c
      refine ((C b).bands_disjoint injective (fun h => different (Prod.ext h rfl))).mono ?_ ?_
      all_goals rintro p ⟨t,rfl⟩; exact ⟨(t,1),rfl⟩
    · apply Set.disjoint_left.mpr
      rintro p ⟨s,rfl⟩ ⟨t,overlap⟩
      first | rw [point,point] at overlap | (rw [point] at overlap; dsimp only at overlap; rw [point] at overlap)
      cases b <;> cases c
      · exact (same rfl).elim
      · exact (ne_of_gt top) (congrArg Subtype.val (opposite_clippedBand_read (C true) (C false) injective f e _ _ overlap).2.1)
      · exact (ne_of_gt top) (congrArg Subtype.val (opposite_clippedBand_read (C true) (C false) injective e f _ _ overlap.symm).2.1)
      · exact (same rfl).elim
  · intro a t
    rw [point]
    exact (C a.2).band_avoids_original injective a.1 (t,1) top
  · intro a t inside v
    first | rw [point,← atRadius a.2] | (rw [point]; dsimp only; rw [← atRadius a.2])
    exact (C a.2).band_outside injective a.1 (t,1) inside v

  · intro a t
    let clip := C a.2
    let u := RibbonDrawing.middleParameter (clip.left a.1 1) (clip.right a.1 1) (clip.left_lt_right a.1 1).le t
    refine ⟨u,RibbonDrawing.middleParameter_inside _ _ _ (clip.left_inside a.1 1) (clip.right_inside a.1 1) t,?_⟩
    first | rw [point,CircleClipping.band_apply] | (rw [point]; dsimp only; rw [CircleClipping.band_apply])

end PlanarHom.MultiGraph.PolygonalDrawing.TwoSidedStripData
