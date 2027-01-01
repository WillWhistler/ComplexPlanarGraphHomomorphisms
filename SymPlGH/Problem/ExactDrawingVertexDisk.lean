module

public import SymPlGH.Problem.LeafRadialChart
public import SymPlGH.Problem.VertexStarDisk

/-!
# Exact disk neighbourhoods of finite drawn vertices

All original outgoing darts are retained with their old parameters.
An isolated vertex gives the degenerate star consisting of its centre.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PlaneDrawing

open Kasteleyn Set Metric unitInterval RibbonDrawing RadialPottsAssemblyGeometry

variable {V E : Type} {G : MultiGraph V E}

/-- A radial disk in ambient coordinates, with its literal outgoing
parameters and exact support and frontier of the original drawing. -/
structure ExactDrawingVertexDisk (D : PlaneDrawing G) (v : V) (U : Set Plane) where
  chart : Plane ≃ₜ Plane
  coordinates : Plane ≃ₜ Plane
  radius : ℝ
  direction : {a : Dart E // (G.dartPair a).1 = v} → Plane
  cut : {a : Dart E // (G.dartPair a).1 = v} → I
  radius_pos : 0 < radius
  cut_pos : ∀ a, 0 < cut a
  cut_short : ∀ a, cut a < half
  in_neighbourhood : homeomorphicClosedDisk chart ⊆ U
  round : coordinates '' homeomorphicClosedDisk chart = {x : Plane | rayLength x ≤ radius}
  root_inside : D.point v ∈ interior (homeomorphicClosedDisk chart)
  root_exact : coordinates (D.point v) = 0
  direction_injective : Function.Injective direction
  direction_unit : ∀ a, rayLength (direction a) = 1
  arm_exact : ∀ a (t : I),
    coordinates (D.dartPath a.val (middleParameter 0 (cut a) (cut_pos a).le t)) =
      (radius * (t : ℝ)) • direction a
  arm_before : ∀ a (t : I), t < cut a → D.dartPath a.val t ∈ interior (homeomorphicClosedDisk chart)
  support_exact : coordinates '' (D.support ∩ homeomorphicClosedDisk chart) =
    Insert.insert (0 : Plane) (⋃ a, segment ℝ (0 : Plane) (radius • direction a))
  frontier_exact : D.support ∩ frontier (homeomorphicClosedDisk chart) =
    range (fun a => D.dartPath a.val (cut a))

private theorem exists_exactDrawingVertexDisk_of_isolated [Finite V] [Finite E] (D : PlaneDrawing G) (v : V)
    {U : Set Plane} (openU : IsOpen U) (inU : D.point v ∈ U)
    (none : IsEmpty {a : Dart E // (G.dartPair a).1 = v}) :
    Nonempty (ExactDrawingVertexDisk D v U) := by
  let A := {a : Dart E // (G.dartPair a).1 = v}
  let remainder := D.point '' ({v}ᶜ : Set V) ∪ ⋃ e, range (D.curve e)
  have closed : IsClosed remainder := by
    exact (((Set.toFinite _).image _).isCompact.union
      (isCompact_iUnion (fun e => isCompact_range (D.curve e).continuous))).isClosed
  have off : D.point v ∉ remainder := by
    rintro (⟨w,different,equal⟩ | along)
    · exact different (D.point_injective equal)
    · obtain ⟨e,t,equal⟩ := mem_iUnion.mp along
      by_cases first : t = 0
      · rw [first,D.curve_zero] at equal
        exact none.false ⟨(e,true),D.point_injective equal⟩
      by_cases last : t = 1
      · rw [last,D.curve_one] at equal
        exact none.false ⟨(e,false),D.point_injective equal⟩
      exact D.interior_avoids e t (inside_of_ne_endpoints first last) v equal
  obtain ⟨δ,δPos,near⟩ := Metric.isOpen_iff.mp (openU.inter closed.isOpen_compl) (D.point v)
    (show D.point v ∈ U ∩ remainderᶜ from ⟨inU,off⟩)
  let r := δ/2
  have positive : 0 < r := half_pos δPos
  let C := roundVertexDiskChart (D.point v) positive
  let F : Plane ≃ₜ Plane := Homeomorph.addRight (-D.point v)
  have coord (x : Plane) : F x = x - D.point v := by simp [F,sub_eq_add_neg]
  have disk : homeomorphicClosedDisk C = {x : Plane | rayLength (F x) ≤ r} := by
    rw [homeomorphicClosedDisk_roundVertexDiskChart]
    simp only [coord]
  have rootCoord : F (D.point v) = 0 := by rw [coord,sub_self]
  have rootInside : D.point v ∈ interior (homeomorphicClosedDisk C) := by
    rw [interior_roundVertexDiskChart]
    change rayLength (D.point v - D.point v) < r
    simpa [rayLength] using positive
  have fits : homeomorphicClosedDisk C ⊆ U ∩ remainderᶜ := by
    intro x present
    apply near
    rw [mem_ball,dist_eq_norm]
    have shape : rayLength (F x) ≤ r := by
      rw [disk] at present
      exact present
    rw [← coord]
    exact ((norm_le_rayLength (F x)).trans shape).trans_lt (half_lt_self δPos)
  have justPoint : D.support ∩ homeomorphicClosedDisk C = {D.point v} := by
    ext x
    constructor
    · rintro ⟨⟨w,read⟩ | along,fitsDisk⟩
      · by_cases wIs : w = v
        · exact mem_singleton_iff.mpr (read.symm.trans (congrArg D.point wIs))
        · exact ((fits fitsDisk).2 (Or.inl ⟨w,wIs,read⟩)).elim
      · exact ((fits fitsDisk).2 (Or.inr along)).elim
    · rintro rfl
      exact ⟨Or.inl ⟨v,rfl⟩,interior_subset rootInside⟩
  let emptyDir (a : A) : Plane := none.elim a
  let emptyCut (a : A) : I := none.elim a
  refine ⟨⟨C,F,r,emptyDir,emptyCut,positive,fun a => none.elim a,fun a => none.elim a,
    fun _ hx => (fits hx).1,?_,rootInside,rootCoord,fun {a} => none.elim a,
    fun a => none.elim a,fun a => none.elim a,fun a => none.elim a,?_,?_⟩⟩
  · rw [disk]
    change F '' (F ⁻¹' {x : Plane | rayLength x ≤ r}) = _
    exact Set.image_preimage_eq _ F.surjective
  · rw [justPoint,image_singleton,rootCoord]
    ext x
    simp only [mem_singleton_iff,mem_insert_iff,mem_iUnion]
    exact ⟨Or.inl,fun h => h.elim id (fun ⟨a,_⟩ => none.elim a)⟩
  · have noRim : D.support ∩ frontier (homeomorphicClosedDisk C) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro x ⟨on,frontierOn⟩
      have atCentre : x = D.point v := mem_singleton_iff.mp (justPoint ▸
        (show x ∈ D.support ∩ homeomorphicClosedDisk C from
          ⟨on,(homeomorphicClosedDisk_isCompact C).isClosed.closure_subset frontierOn.1⟩))
      exact frontierOn.2 (atCentre.symm ▸ rootInside)
    rw [noRim]
    symm
    exact eq_empty_iff_forall_notMem.mpr (fun _ ⟨a,_⟩ => none.elim a)

/-- Every vertex of a finite plane drawing has an exact chart disk
inside any prescribed open neighbourhood, including isolated vertices
and leaves. -/
theorem exists_exactDrawingVertexDisk [Finite V] [Finite E] (D : PlaneDrawing G) (v : V)
    {U : Set Plane} (openU : IsOpen U) (inU : D.point v ∈ U) :
    Nonempty (ExactDrawingVertexDisk D v U) := by
  let A := {a : Dart E // (G.dartPair a).1 = v}
  by_cases incident : Nonempty A
  · obtain ⟨a⟩ := incident
    have chart :
        ∃ (F : Plane ≃ₜ Plane) (W : Set Plane) (direction : A → Plane) (c : A → I) (positive : ∀ i, 0 < c i),
          IsOpen W ∧ (0 : Plane) ∈ W ∧ W ⊆ F '' U ∧ F (D.point v) = 0 ∧
          Function.Injective direction ∧
          (∀ i, c i < half ∧ rayLength (direction i) = 1) ∧
          (∀ i (t : I), F (D.dartPath i.val (middleParameter 0 (c i) (positive i).le t)) =
            (t : ℝ) • direction i) ∧
          F '' D.support ∩ W = (⋃ i, segment ℝ (0 : Plane) (direction i)) ∩ W := by
      by_cases only : ∀ b : A, b = a
      · exact D.exists_leaf_radialChart v openU inU a only
      · push Not at only
        obtain ⟨b,different⟩ := only
        exact D.exists_vertexStar_radialChart v openU inU different
    obtain ⟨H,F,r,dir,cut,positive,rPos,subset,round,inside,root,dirs,properties,reader,before,support,rim⟩ :=
      D.exists_vertexDisk_exactRays_of_chart v chart
    have origin : (0 : Plane) ∈ ⋃ i, segment ℝ (0 : Plane) (r • dir i) :=
      mem_iUnion.mpr ⟨a,left_mem_segment ℝ _ _⟩
    exact ⟨⟨H,F,r,dir,cut,rPos,positive,fun i => (properties i).1,subset,round,inside,root,dirs,
      fun i => (properties i).2,reader,before,support.trans (insert_eq_of_mem origin).symm,rim⟩⟩
  · exact exists_exactDrawingVertexDisk_of_isolated D v openU inU (not_nonempty_iff.mp incident)

end PlanarHom.MultiGraph.PlaneDrawing
