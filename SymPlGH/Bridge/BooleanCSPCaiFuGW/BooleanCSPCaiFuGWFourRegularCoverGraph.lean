module

public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZBlockReplacementValue
public import PlanarHom.FisherLeafAttachments
public import PlanarHom.OccurrenceMatchings
public import PlanarHom.RankOne

/-!
# Four-regular cover graphs from matched cubic graphs

Each selected edge keeps its original occurrence. A parallel two-edge
path adds one incidence to each endpoint. Its private midpoint carries
a loop, forcing that vertex into every cover and giving it degree four.
-/

@[expose] public section

noncomputable section
open scoped Classical
open unitInterval

namespace SymPlGH.Bridge

open PlanarHom PlanarHom.MultiGraph

variable {V E : Type*} (G : MultiGraph V E) (matching : Finset E)

/-- The multigraph with a path of two edges through a new vertex added for each matching edge. -/
def addMatchingPaths :
    MultiGraph (V ⊕ ↥matching) (E ⊕ (↥matching × Bool)) where
  src
    | .inl edge => .inl (G.src edge)
    | .inr (edge, false) => .inl (G.src edge.val)
    | .inr (edge, true) => .inr edge
  dst
    | .inl edge => .inl (G.dst edge)
    | .inr (edge, false) => .inr edge
    | .inr (edge, true) => .inl (G.dst edge.val)

/-- The four-regular cover graph: the matching paths with indexed loops added. -/
def fourRegularCoverGraph :
    MultiGraph (V ⊕ ↥matching) ((E ⊕ (↥matching × Bool)) ⊕ ↥matching) :=
  (addMatchingPaths G matching).addIndexedLoops Sum.inr

private def matchingPathBase : E ⊕ (↥matching × Bool) → E
  | .inl edge => edge
  | .inr (edge, _) => edge.val

private def matchingPathParameter :
    E ⊕ (↥matching × Bool) → C(I, I × I)
  | .inl _ => RibbonDrawing.slice 0
  | .inr (_, side) => (RibbonDrawing.slice 1).comp (PlaneDrawing.halfParameter side)

private theorem matchingPathParameter_inside (edge : E ⊕ (↥matching × Bool))
    (t : I) (ht : Inside t) :
    Inside ((matchingPathParameter matching edge) t).1 := by
  rcases edge with edge | ⟨edge, side⟩
  · exact ht
  · exact PlaneDrawing.halfParameter_inside side ht

private def matchingPathsDrawing (drawing : RibbonDrawing G) :
    PlaneDrawing (addMatchingPaths G matching) where
  point := Sum.elim drawing.point
    (fun edge => drawing.band edge.val (PlaneDrawing.half, 1))
  point_injective := by
    intro p q h
    rcases p with p | p <;> rcases q with q | q
    · exact congrArg Sum.inl (drawing.point_injective h)
    · exact (drawing.band_avoids q.val _ PlaneDrawing.half_inside p h.symm).elim
    · exact (drawing.band_avoids p.val _ PlaneDrawing.half_inside q h).elim
    · apply congrArg Sum.inr
      apply Subtype.ext
      exact (drawing.band_injective p.val q.val _ _
        PlaneDrawing.half_inside PlaneDrawing.half_inside h).1
  curve edge := (drawing.band (matchingPathBase matching edge)).comp
    (matchingPathParameter matching edge)
  curve_zero := by
    rintro (edge | ⟨edge, side⟩)
    · exact drawing.band_zero edge 0
    · cases side
      · change drawing.band edge.val (PlaneDrawing.halfParameter false 0, 1) = _
        rw [PlaneDrawing.halfParameter_false_zero]
        exact drawing.band_zero edge.val 1
      · change drawing.band edge.val (PlaneDrawing.halfParameter true 0, 1) = _
        rw [PlaneDrawing.halfParameter_true_zero]
        rfl
  curve_one := by
    rintro (edge | ⟨edge, side⟩)
    · exact drawing.band_one edge 0
    · cases side
      · change drawing.band edge.val (PlaneDrawing.halfParameter false 1, 1) = _
        rw [PlaneDrawing.halfParameter_false_one]
        rfl
      · change drawing.band edge.val (PlaneDrawing.halfParameter true 1, 1) = _
        rw [PlaneDrawing.halfParameter_true_one]
        exact drawing.band_one edge.val 1
  interior_injective := by
    intro edge other s t hs ht h
    obtain ⟨hbase, hparam⟩ := drawing.band_injective _ _ _ _
      (matchingPathParameter_inside matching edge s hs)
      (matchingPathParameter_inside matching other t ht) h
    rcases edge with edge | ⟨edge, side⟩ <;> rcases other with other | ⟨other, next⟩
    · exact ⟨congrArg Sum.inl hbase, congrArg Prod.fst hparam⟩
    · have hheight : (0 : I) = 1 := congrArg Prod.snd hparam
      exact (zero_ne_one hheight).elim
    · have hheight : (1 : I) = 0 := congrArg Prod.snd hparam
      exact (one_ne_zero hheight).elim
    · have hedge : edge = other := Subtype.ext hbase
      obtain ⟨hside, htime⟩ := PlaneDrawing.halfParameter_injective hs ht
        (congrArg Prod.fst hparam)
      exact ⟨congrArg Sum.inr (Prod.ext hedge hside), htime⟩
  interior_avoids := by
    intro edge t ht vertex h
    have hinside := matchingPathParameter_inside matching edge t ht
    rcases vertex with vertex | midpoint
    · exact drawing.band_avoids _ _ hinside vertex h
    · have hparam := (drawing.band_injective _ _ _ _
        hinside PlaneDrawing.half_inside h).2
      rcases edge with edge | ⟨edge, side⟩
      · have hheight : (0 : I) = 1 := congrArg Prod.snd hparam
        exact zero_ne_one hheight
      · exact PlaneDrawing.halfParameter_ne_half side ht (congrArg Prod.fst hparam)

/-- The new path follows a second track along its own occurrence.
The private loops are attached after the paths have been drawn. -/
theorem fourRegularCoverGraph_planar [Finite V] [Finite E]
    (planar : G.Planar) : (fourRegularCoverGraph G matching).Planar := by
  obtain ⟨drawing⟩ := planar.exists_ribbonDrawing
  have hpaths : (addMatchingPaths G matching).Planar :=
    ⟨matchingPathsDrawing G matching drawing⟩
  exact hpaths.addIndexedLoops Sum.inr

private theorem degree_eq_endpointSum {W F : Type*} [Fintype F]
    (H : MultiGraph W F) (v : W) :
    H.degree v = ∑ edge : F,
      ((if H.src edge = v then 1 else 0) + (if H.dst edge = v then 1 else 0)) := by
  simp [MultiGraph.degree, Finset.sum_add_distrib]

/-- Each old vertex gains exactly the number of selected incidences. -/
theorem fourRegularCoverGraph_degree_old [Fintype E] (vertex : V) :
    (fourRegularCoverGraph G matching).degree (.inl vertex) =
      G.degree vertex + G.selectedDegree matching vertex := by
  rw [degree_eq_endpointSum, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_prod_type, degree_eq_endpointSum]
  simp only [fourRegularCoverGraph, addIndexedLoops, addMatchingPaths, Sum.elim_inl,
    Sum.elim_inr, Sum.inl.injEq, Sum.inr_ne_inl, ↓reduceIte,
    add_zero, zero_add, Fintype.sum_bool, Finset.sum_const_zero]
  rw [selectedDegree]
  congr 1
  calc
    _ = ∑ edge : ↥matching,
        ((if G.src edge.val = vertex then 1 else 0) +
          (if G.dst edge.val = vertex then 1 else 0)) := by
        apply Finset.sum_congr rfl
        intro edge _
        exact add_comm _ _
    _ = _ := Finset.sum_coe_sort matching
      (fun edge => (if G.src edge = vertex then 1 else 0) +
        (if G.dst edge = vertex then 1 else 0))

/-- Each private vertex is incident to the two halves and its own loop. -/
theorem fourRegularCoverGraph_degree_private [Fintype E] (vertex : ↥matching) :
    (fourRegularCoverGraph G matching).degree (.inr vertex) = 4 := by
  rw [degree_eq_endpointSum, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_prod_type]
  simp [fourRegularCoverGraph, addIndexedLoops, addMatchingPaths, Finset.sum_add_distrib]

/-- The cover of a cubic graph along a perfect matching is four-regular. -/
theorem fourRegularCoverGraph_regular [Fintype E]
    (cubic : ∀ vertex, G.degree vertex = 3) (perfect : G.PerfectMatching matching) :
    ∀ vertex, (fourRegularCoverGraph G matching).degree vertex = 4 := by
  rintro (vertex | vertex)
  · rw [fourRegularCoverGraph_degree_old, cubic, perfect]
  · exact fourRegularCoverGraph_degree_private G matching vertex

/-- Restriction to old vertices and extension by all midpoints are
inverse bijections on covers. This holds for every selection of edges. -/
def fourRegularCoverGraphCoverEquiv :
    {color : V → Bool // XzzGraphCover G color} ≃
      {color : V ⊕ ↥matching → Bool // XzzGraphCover (fourRegularCoverGraph G matching) color}
  where
  toFun cover := ⟨Sum.elim cover.val (fun _ => true), by
    rintro ((edge | ⟨edge, side⟩) | edge)
    · exact cover.property edge
    · cases side
      · exact Or.inr rfl
      · exact Or.inl rfl
    · exact Or.inl rfl⟩
  invFun cover := ⟨fun vertex => cover.val (.inl vertex),
    fun edge => cover.property (.inl (.inl edge))⟩
  left_inv _ := rfl
  right_inv cover := by
    apply Subtype.ext
    funext vertex
    rcases vertex with vertex | edge
    · rfl
    · have h := cover.property (.inr edge)
      change cover.val (.inr edge) = true ∨ cover.val (.inr edge) = true at h
      exact (h.elim id id).symm

end SymPlGH.Bridge
