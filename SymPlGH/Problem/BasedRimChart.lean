module

public import SymPlGH.Problem.BasedBodyRim
public import SymPlGH.Problem.PairedBoundaryArcChart

/-!
# Chart the existing based traversal of a body disk

The chart takes a full standard turn to the chosen original
perimeter traversal. It keeps its starting point and its direction.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.BasedRimWord

open Set unitInterval RibbonDrawing PlaneDrawing

variable {A : Type*} {point : A → Plane} {common rim : Set Plane}
variable {base : Plane} {word : List A}

private def halves (W : BasedRimWord point common rim base word) :
    Bool → Path base (W.path PlaneDrawing.half)
  | false => (W.path.subpath 0 PlaneDrawing.half).cast W.path.source.symm rfl
  | true => (W.path.subpath PlaneDrawing.half 1).symm.cast W.path.target.symm rfl

private theorem halves_first_range (W : BasedRimWord point common rim base word) :
    range (halves W false) = W.path '' Icc (0 : I) PlaneDrawing.half :=
  W.path.range_subpath_of_le 0 PlaneDrawing.half bot_le

private theorem halves_last_range (W : BasedRimWord point common rim base word) :
    range (halves W true) = W.path '' Icc PlaneDrawing.half (1 : I) := by
  change range (W.path.subpath PlaneDrawing.half 1).symm = _
  rw [Path.symm_range,W.path.range_subpath_of_le PlaneDrawing.half 1 le_top]

private theorem halves_simple (W : BasedRimWord point common rim base word) (side : Bool) :
    Function.Injective (halves W side) := by
  cases side
  · exact W.subpath_injective (show (0 : I) < PlaneDrawing.half from half_inside.1) (Or.inl half_inside.2)
  · exact (W.subpath_injective (show PlaneDrawing.half < (1 : I) from half_inside.2) (Or.inr half_inside.1)).comp
      unitInterval.symm_involutive.injective

private theorem halves_cover (W : BasedRimWord point common rim base word) :
    range (halves W false) ∪ range (halves W true) = rim := by
  rw [halves_first_range,halves_last_range,← image_union]
  have covers : Icc (0 : I) PlaneDrawing.half ∪ Icc PlaneDrawing.half (1 : I) = univ := by
    ext t
    simp only [mem_union,mem_Icc,mem_univ,iff_true]
    exact (le_total t PlaneDrawing.half).imp (fun prior => ⟨bot_le,prior⟩) (fun after => ⟨after,le_top⟩)
  rw [covers,image_univ]
  exact W.boundary

private theorem halves_meet (W : BasedRimWord point common rim base word) :
    range (halves W false) ∩ range (halves W true) ⊆ ({base,W.path PlaneDrawing.half} : Set Plane) := by
  rw [halves_first_range,halves_last_range]
  rintro z ⟨⟨s,⟨_,earlier⟩,readS⟩,⟨t,⟨later,_⟩,readT⟩⟩
  rcases W.time_eq_or_endpoints (readS.trans readT.symm) with same | ⟨start,_⟩ | ⟨stop,_⟩
  · have middle : s = PlaneDrawing.half := le_antisymm earlier (same ▸ later)
    exact Or.inr (mem_singleton_iff.mpr (readS.symm.trans (congrArg W.path middle)))
  · exact Or.inl (readS.symm.trans ((congrArg W.path start).trans W.path.source))
  · exact ((earlier.trans_lt (show PlaneDrawing.half < (1 : I) from half_inside.2)).ne stop).elim

private def splitTime (side : Bool) (t : I) : I :=
  if side then Icc.convexComb PlaneDrawing.half 1 (unitInterval.symm t) else Icc.convexComb 0 PlaneDrawing.half t

private theorem halves_apply (W : BasedRimWord point common rim base word) (side : Bool) (t : I) :
    halves W side t = W.path (splitTime side t) := by
  cases side <;> rfl

private theorem exists_splitTime (t : I) : ∃ side s, splitTime side s = t := by
  have halfPos : (0 : I) < PlaneDrawing.half := half_inside.1
  have halfShort : PlaneDrawing.half < (1 : I) := half_inside.2
  by_cases early : t ≤ PlaneDrawing.half
  · obtain ⟨s,same⟩ := middleParameter_surjective_Icc 0 PlaneDrawing.half halfPos bot_le early
    refine ⟨false,s,?_⟩
    apply Subtype.ext
    rw [← same]
    simp only [splitTime,Bool.false_eq_true,ite_false,Icc.coe_convexComb]
    change (1-(s : ℝ))*0+(s : ℝ)*(PlaneDrawing.half : ℝ) =
      0+((PlaneDrawing.half : ℝ)-0)*(s : ℝ)
    ring
  · obtain ⟨s,same⟩ := middleParameter_surjective_Icc PlaneDrawing.half 1 halfShort (le_of_not_ge early) le_top
    refine ⟨true,unitInterval.symm s,?_⟩
    apply Subtype.ext
    rw [← same]
    simp only [splitTime,ite_true,unitInterval.symm_symm,Icc.coe_convexComb]
    change (1-(s : ℝ))*(PlaneDrawing.half : ℝ)+(s : ℝ)*1 =
      (PlaneDrawing.half : ℝ)+(1-(PlaneDrawing.half : ℝ))*(s : ℝ)
    ring

private def roundWord : BasedRimWord (fun _ : Unit => (0 : Plane)) ∅
    (frontier (homeomorphicClosedDisk (Homeomorph.refl Plane)))
    (roundRimPoint (Homeomorph.refl Plane) 1) [] :=
  ⟨⟨roundRimTraversal _ _,roundRimTraversal_zero _ _,roundRimTraversal_one _ _⟩,
    roundRimTraversal_injOn_before_end _ _,roundRimTraversal_range _ _,
    fun i => i.elim0,fun i => i.elim0,fun i => i.elim0,fun i => i.elim0,by simp⟩

/-- One chart realizes the chosen original traversal at every time,
with the same ordering and starting point as the saved body word. -/
theorem exists_roundChart {H : Plane ≃ₜ Plane}
    (W : BasedRimWord point common (frontier (homeomorphicClosedDisk H)) base word) :
    ∃ L : Plane ≃ₜ Plane, homeomorphicClosedDisk L = homeomorphicClosedDisk H ∧
      ∀ t : I, roundRimTraversal L 1 t = W.path t := by
  obtain ⟨L,shape,atHalf⟩ := exists_ambientFaceMap_of_twoBoundaryPaths (Homeomorph.refl Plane) H
    (halves roundWord) (halves W) (halves_simple roundWord) (halves_simple W)
    (halves_cover roundWord) (halves_cover W) (halves_meet roundWord) (halves_meet W)
  have forwardDisk : L '' homeomorphicClosedDisk (Homeomorph.refl Plane) = homeomorphicClosedDisk L := by
    simp [homeomorphicClosedDisk]
  refine ⟨L,forwardDisk.symm.trans shape,?_⟩
  intro t
  obtain ⟨side,s,read⟩ := exists_splitTime t
  have atTime := atHalf side s
  rw [halves_apply,halves_apply,read] at atTime
  exact atTime

end PlanarHom.MultiGraph.BasedRimWord
