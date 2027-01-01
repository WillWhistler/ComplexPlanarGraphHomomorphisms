module

public import SymPlGH.Problem.Masked.MaskedAnnulusLayer
public import SymPlGH.Problem.Ordered.OrderedCirclePlacement

/-!
# Adjoin an annulus to an ordered four-port drawing

Compress the entire old drawing into the inner disk and use the same
four circle directions for its terminals. The exterior layer uses a
fixed geometry, so it can be repeated with no extra choices about
the private vertices of the old drawing.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.TwoSorted.MaskedAnnulusLayer

open PlanarHom PlanarHom.MultiGraph PlanarHom.CirclePoleChart
open PlanarHom.RadialPottsAssemblyGeometry unitInterval

/-- The inner rim already belongs to the host. -/
inductive NewSite
  | outer (port : Fin 4)
  | radial (port : Fin 4)
  | sector (port : Fin 4)
  deriving DecidableEq, Fintype

/-- The layer vertex of a new site. -/
def NewSite.layerVertex : NewSite → Vertex
  | .outer i => .outer i
  | .radial i => .radial i
  | .sector i => .sector i

/-- The layer vertex map of new sites is injective. -/
theorem NewSite.layerVertex_injective : Function.Injective NewSite.layerVertex := by
  intro a b eq
  cases a <;> cases b <;> simp_all [NewSite.layerVertex]

variable {V E : Type} {G : MultiGraph V E} (ports : Fin 4 ↪ V)

/-- The inner rim is identified with the ordered host terminals. -/
def attachSite : Vertex → V ⊕ NewSite
  | .inner i => .inl (ports i)
  | .outer i => .inr (.outer i)
  | .radial i => .inr (.radial i)
  | .sector i => .inr (.sector i)

/-- The graph with the annulus added. -/
def augment (G : MultiGraph V E) : MultiGraph (V ⊕ NewSite) (E ⊕ Edge) where
  src := Sum.elim (Sum.inl ∘ G.src) (attachSite ports ∘ graph.src)
  dst := Sum.elim (Sum.inl ∘ G.dst) (attachSite ports ∘ graph.dst)

/-- The outer ports of the annulus. -/
def outerPorts (V : Type) : Fin 4 ↪ V ⊕ NewSite :=
  ⟨fun i => .inr (.outer i),fun _ _ h => NewSite.outer.inj (Sum.inr.inj h)⟩

private def radiusSq (p : Plane) : ℝ := p.1^2+p.2^2

private theorem newSite_bounds (v : NewSite) :
    (1/9 : ℝ) < radiusSq (point v.layerVertex) ∧ radiusSq (point v.layerVertex) ≤ 1 := by
  unfold radiusSq
  rw [point_sq]
  cases v <;> norm_num [NewSite.layerVertex]

private theorem newSite_ne_cutPole (v : NewSite) : point v.layerVertex ≠ cutPole := by
  cases v with
  | outer i => exact direction_ne_cutPole i
  | radial i =>
    intro eq
    have square := congrArg (fun p : Plane => p.1^2+p.2^2) eq
    rw [point_sq] at square
    norm_num [NewSite.layerVertex,cutPole] at square
  | sector i =>
    intro eq
    have square := congrArg (fun p : Plane => p.1^2+p.2^2) eq
    rw [point_sq] at square
    norm_num [NewSite.layerVertex,cutPole] at square

private theorem curve_inside_upper (D : CircleCutDiskDrawing (augment ports G))
    (strict : ∀ e t, Inside t → radiusSq (D.drawing.curve e t) < 1)
    (e : E ⊕ Edge) (t : I) (ht : Inside t) : 0 < (D.toUpperHalfPlane.curve e t).2 := by
  let p := D.drawing.curve e t
  have inside : p ≠ D.pole := by
    intro eq
    have small := strict e t ht
    change radiusSq p < 1 at small
    rw [eq,radiusSq,unit_sq D.pole_circle] at small
    exact (lt_irrefl (1 : ℝ)) small
  let q := rotate D.pole p
  have small : q.1^2+q.2^2 < 1 := by
    dsimp only [q]
    rw [rotate_norm_sq,unit_sq D.pole_circle,one_mul]
    exact strict e t ht
  rw [D.toUpperHalfPlane_curve]
  change 0 < (1-q.1^2-q.2^2) / inverseDen q
  exact div_pos (by linarith) (PlanarHom.PlanarityCircleCrossing.inverseDen_pos (rotate_ne_pole D.pole_circle inside))

/-- Surround an arbitrary actual four-port host by one fixed layer,
with the new outer terminals in the original cyclic order. -/
theorem exists_augment_ordered (D : OrderedPortDrawing G ports) :
    Nonempty (OrderedPortDrawing (augment ports G) (outerPorts V)) := by
  obtain ⟨H,vertices,curves,innerPorts⟩ := D.exists_placed_on_circle 0 cutPole
    (by norm_num : 0 < (1/3 : ℝ)) cutPole_circle direction direction_circle direction_ne_cutPole direction_height_order
  let sites : V ⊕ NewSite → Plane := Sum.elim H.point (point ∘ NewSite.layerVertex)
  have oldVertex (v : V) : radiusSq (H.point v) ≤ 1/9 := by
    have h := vertices v
    change rayLength (H.point v - 0) ≤ 1/3 at h
    rw [sub_zero] at h
    have square := pow_le_pow_left₀ (rayLength_nonneg _) h 2
    rw [rayLength_sq] at square
    norm_num at square
    exact square
  have oldCurve (e : E) (t : I) (ht : Inside t) : radiusSq (H.curve e t) < 1/9 := by
    have h := curves e t ht
    rw [sub_zero] at h
    have square := pow_lt_pow_left₀ h (rayLength_nonneg _) (by decide : (2 : ℕ) ≠ 0)
    rw [rayLength_sq] at square
    norm_num at square
    exact square
  have placed (v : Vertex) : sites (attachSite ports v) = point v := by
    cases v with
    | inner i =>
      change H.point (ports i) = _
      rw [innerPorts,inner_point_eq]
      simp [MultiGraph.placeInBall]
      rfl
    | outer _ => rfl
    | radial _ => rfl
    | sector _ => rfl
  let D₁ : PlaneDrawing (augment ports G) := {
    point := sites
    point_injective := by
      intro a b eq
      rcases a with a | a <;> rcases b with b | b
      · exact congrArg Sum.inl (H.point_injective eq)
      · have equal : radiusSq (H.point a) = radiusSq (point b.layerVertex) := congrArg radiusSq eq
        exact False.elim ((not_lt_of_ge (oldVertex a)) (equal.symm ▸ (newSite_bounds b).1))
      · have equal : radiusSq (point a.layerVertex) = radiusSq (H.point b) := congrArg radiusSq eq
        exact False.elim ((not_lt_of_ge (oldVertex b)) (equal ▸ (newSite_bounds a).1))
      · exact congrArg Sum.inr (NewSite.layerVertex_injective (drawing.point_injective eq))
    curve := Sum.elim H.curve curve
    curve_zero := by
      intro e
      rcases e with e | e
      · exact H.curve_zero e
      · exact (drawing.curve_zero e).trans (placed _).symm
    curve_one := by
      intro e
      rcases e with e | e
      · exact H.curve_one e
      · exact (drawing.curve_one e).trans (placed _).symm
    interior_injective := by
      intro e f s t hs ht eq
      rcases e with e | e <;> rcases f with f | f
      · obtain ⟨ef,st⟩ := H.interior_injective e f s t hs ht eq
        exact ⟨congrArg Sum.inl ef,st⟩
      · have equal : radiusSq (H.curve e s) = radiusSq (curve f t) := congrArg radiusSq eq
        have outside : 1/9 < radiusSq (curve f t) := (curve_in_annulus f t ht).1
        linarith [oldCurve e s hs,outside]
      · have equal : radiusSq (curve e s) = radiusSq (H.curve f t) := congrArg radiusSq eq
        have outside : 1/9 < radiusSq (curve e s) := (curve_in_annulus e s hs).1
        linarith [outside,oldCurve f t ht]
      · obtain ⟨ef,st⟩ := drawing.interior_injective e f s t hs ht eq
        exact ⟨congrArg Sum.inr ef,st⟩
    interior_avoids := by
      intro e t ht v eq
      rcases e with e | e <;> rcases v with v | v
      · exact H.interior_avoids e t ht v eq
      · have equal : radiusSq (H.curve e t) = radiusSq (point v.layerVertex) := congrArg radiusSq eq
        linarith [oldCurve e t ht,(newSite_bounds v).1]
      · have equal : radiusSq (curve e t) = radiusSq (H.point v) := congrArg radiusSq eq
        have outside : 1/9 < radiusSq (curve e t) := (curve_in_annulus e t ht).1
        linarith [outside,oldVertex v]
      · exact drawing.interior_avoids e t ht v.layerVertex eq }
  have pointDisk (v : V ⊕ NewSite) : radiusSq (D₁.point v) ≤ 1 := by
    rcases v with v | v
    · exact (oldVertex v).trans (by norm_num)
    · exact (newSite_bounds v).2
  have pointAvoid (v : V ⊕ NewSite) : D₁.point v ≠ cutPole := by
    rcases v with v | v
    · intro eq
      have small := oldVertex v
      change H.point v = cutPole at eq
      rw [eq,radiusSq,unit_sq cutPole_circle] at small
      norm_num at small
    · exact newSite_ne_cutPole v
  have insideDisk (e : E ⊕ Edge) (t : I) (ht : Inside t) : radiusSq (D₁.curve e t) < 1 := by
    rcases e with e | e
    · exact (oldCurve e t ht).trans (by norm_num)
    · exact (curve_in_annulus e t ht).2
  let cut := CircleCutDiskDrawing.ofStrictEdgeInterior D₁ cutPole cutPole_circle pointDisk pointAvoid insideDisk
  have outer (i : Fin 4) : cut.toUpperHalfPlane.point ((outerPorts V) i) = (height cutPole (direction i),0) :=
    cut.upperChart_boundary (direction_circle i) (direction_ne_cutPole i)
  refine ⟨⟨cut.toUpperHalfPlane,cut.toUpperHalfPlane_point_upper,curve_inside_upper ports cut insideDisk,
    fun i => congrArg Prod.snd (outer i),?_⟩⟩
  intro i j before
  change (cut.toUpperHalfPlane.point ((outerPorts V) i)).1 <
    (cut.toUpperHalfPlane.point ((outerPorts V) j)).1
  rw [outer i,outer j]
  exact direction_height_order before

end SymPlGH.TwoSorted.MaskedAnnulusLayer
