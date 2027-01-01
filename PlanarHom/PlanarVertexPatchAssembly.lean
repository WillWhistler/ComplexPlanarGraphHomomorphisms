module

public import PlanarHom.PlanarTrimmedPortSkeleton
public import Mathlib.Tactic

/-!
# Simultaneous assembly of vertex patches into a trimmed plane graph

Each original edge occurrence contributes its retained middle arc. At each
original vertex, a local patch may use its incident ports and new private
vertices. Patches are drawn inside disjoint vertex balls and agree exactly
with the trimmed middle arcs at the ports. The theorem constructs one plane
drawing of the entire assembled multigraph, including loops and repeated
incidences.
-/

@[expose] public section

noncomputable section
open Set unitInterval
namespace PlanarHom.MultiGraph

variable {V E : Type*} {G : MultiGraph V E}
namespace PlaneDrawing.Trimming
variable {d : PlaneDrawing G} {r : ℝ} (T : d.Trimming r)

/-- The half-edge occurrences incident at one original vertex. -/
def PortAt (v : V) := {p : E × Bool // T.portVertex p = v}

variable (W F : V → Type*)
variable (P : ∀ v, MultiGraph (T.PortAt v ⊕ W v) (F v))

/-- Include one patch vertex into the global port/private vertex type. -/
def embedPatchVertex (v : V) : T.PortAt v ⊕ W v → (E × Bool) ⊕ Σ v, W v
  | .inl p => .inl p.val
  | .inr w => .inr ⟨v,w⟩

/-- Every retained middle arc and every local patch edge is kept as a
separate edge occurrence. -/
def assembledGraph : MultiGraph ((E × Bool) ⊕ Σ v, W v) (E ⊕ Σ v, F v) where
  src
    | .inl e => .inl (e,false)
    | .inr ⟨v,f⟩ => embedPatchVertex T W v ((P v).src f)
  dst
    | .inl e => .inl (e,true)
    | .inr ⟨v,f⟩ => embedPatchVertex T W v ((P v).dst f)

section ClosedBalls

variable (hr0 : 0 < r)
  (hr : ∀ v p, p ∈ d.forbidden v → 4*r < dist p (d.point v))
  (PD : ∀ v, PlaneDrawing (P v))
  (hport : ∀ v (p : T.PortAt v), (PD v).point (.inl p) = T.port p.val)
  (hprivate : ∀ v w, dist ((PD v).point (.inr w)) (d.point v) ≤ r)
  (hcurve : ∀ v e t, Inside t → dist ((PD v).curve e t) (d.point v) ≤ r)

include hr0 hr PD hport hprivate hcurve

omit hcurve in private theorem port_ne_private (p : E × Bool) (v : V) (w : W v) :
    T.port p ≠ (PD v).point (.inr w) := by
  intro heq
  by_cases hv : T.portVertex p = v
  · have hp := hport v (⟨p,hv⟩ : T.PortAt v)
    have hloc : (PD v).point (.inl (⟨p,hv⟩ : T.PortAt v)) =
        (PD v).point (.inr w) := hp.trans heq
    cases (PD v).point_injective hloc
  · have hsep := d.radius_closedBalls_disjoint hr0 hr hv
    have hp : T.port p ∈ Metric.closedBall (d.point (T.portVertex p)) r := by
      simpa only [Metric.mem_closedBall] using (T.port_distance p).le
    have hw : T.port p ∈ Metric.closedBall (d.point v) r := by
      rw [heq]
      exact Metric.mem_closedBall.mpr (hprivate v w)
    exact (Set.disjoint_left.mp hsep hp hw).elim

omit hport hcurve in private theorem private_ne_private_of_ne {v w : V} (hvw : v ≠ w)
    (x : W v) (y : W w) :
    (PD v).point (.inr x) ≠ (PD w).point (.inr y) := by
  intro heq
  have hsep := d.radius_closedBalls_disjoint hr0 hr hvw
  have hx : (PD v).point (.inr x) ∈ Metric.closedBall (d.point v) r :=
    Metric.mem_closedBall.mpr (hprivate v x)
  have hy : (PD v).point (.inr x) ∈ Metric.closedBall (d.point w) r := by
    rw [heq]
    exact Metric.mem_closedBall.mpr (hprivate w y)
  exact (Set.disjoint_left.mp hsep hx hy).elim

/-- Assemble all local patches and trimmed host arcs into one literal
plane drawing. The resource hypotheses require exact port positions and
closed-ball containment of private vertices and open patch edges in their
respective vertex balls. -/
def assembledDrawingInClosedBalls : PlaneDrawing (T.assembledGraph W F P) where
  point
    | .inl p => T.port p
    | .inr ⟨v,w⟩ => (PD v).point (.inr w)
  point_injective := by
    intro a b h
    cases a with
    | inl p =>
      cases b with
      | inl q => exact congrArg Sum.inl (T.port_injective h)
      | inr q =>
        rcases q with ⟨v,w⟩
        exact False.elim (port_ne_private T W F P hr0 hr PD hport hprivate p v w h)
    | inr a =>
      rcases a with ⟨v,x⟩
      cases b with
      | inl p =>
        exact False.elim (port_ne_private T W F P hr0 hr PD hport hprivate p v x h.symm)
      | inr b =>
        rcases b with ⟨w,y⟩
        by_cases hvw : v = w
        · subst w
          have he := Sum.inr_injective ((PD v).point_injective h)
          exact congrArg Sum.inr (congrArg (Sigma.mk v) he)
        · exact False.elim (private_ne_private_of_ne T W F P hr0 hr PD hprivate hvw x y h)
  curve
    | .inl e => T.trimmedCurve e
    | .inr ⟨v,f⟩ => (PD v).curve f
  curve_zero := by
    rintro (e | ⟨v,f⟩)
    · exact T.trimmedCurve_zero e
    · have h := (PD v).curve_zero f
      cases hs : (P v).src f with
      | inl p =>
        rw [hs] at h
        simpa [assembledGraph, embedPatchVertex, hs] using h.trans (hport v p)
      | inr w =>
        rw [hs] at h
        simpa [assembledGraph, embedPatchVertex, hs] using h
  curve_one := by
    rintro (e | ⟨v,f⟩)
    · exact T.trimmedCurve_one e
    · have h := (PD v).curve_one f
      cases hs : (P v).dst f with
      | inl p =>
        rw [hs] at h
        simpa [assembledGraph, embedPatchVertex, hs] using h.trans (hport v p)
      | inr w =>
        rw [hs] at h
        simpa [assembledGraph, embedPatchVertex, hs] using h
  interior_injective := by
    intro e f s t hs ht heq
    cases e with
    | inl e =>
      cases f with
      | inl f =>
        obtain ⟨hef,hst⟩ := T.trimmedCurve_interior_injective e f s t heq
        exact ⟨congrArg Sum.inl hef,hst⟩
      | inr f =>
        rcases f with ⟨v,g⟩
        have hout := T.trimmedCurve_outside hr0 hr e s hs v
        have hin := hcurve v g t ht
        change T.trimmedCurve e s = (PD v).curve g t at heq
        rw [heq] at hout
        exact False.elim (by linarith)
    | inr e =>
      rcases e with ⟨v,g⟩
      cases f with
      | inl f =>
        have hout := T.trimmedCurve_outside hr0 hr f t ht v
        have hin := hcurve v g s hs
        change (PD v).curve g s = T.trimmedCurve f t at heq
        rw [← heq] at hout
        exact False.elim (by linarith)
      | inr f =>
        rcases f with ⟨w,h⟩
        change (PD v).curve g s = (PD w).curve h t at heq
        by_cases hvw : v = w
        · subst w
          obtain ⟨hgh,hst⟩ := (PD v).interior_injective g h s t hs ht heq
          exact ⟨congrArg Sum.inr (congrArg (Sigma.mk v) hgh),hst⟩
        · have hsep := d.radius_closedBalls_disjoint hr0 hr hvw
          have hv : (PD v).curve g s ∈ Metric.closedBall (d.point v) r :=
            Metric.mem_closedBall.mpr (hcurve v g s hs)
          have hw : (PD v).curve g s ∈ Metric.closedBall (d.point w) r := by
            rw [heq]
            exact Metric.mem_closedBall.mpr (hcurve w h t ht)
          exact False.elim (Set.disjoint_left.mp hsep hv hw)
  interior_avoids := by
    intro e t ht q heq
    cases e with
    | inl e =>
      cases q with
      | inl p =>
        change T.trimmedCurve e t = T.port p at heq
        exact (T.portSkeletonDrawing hr0 hr).interior_avoids e t ht p heq
      | inr q =>
        rcases q with ⟨v,w⟩
        change T.trimmedCurve e t = (PD v).point (.inr w) at heq
        have hout := T.trimmedCurve_outside hr0 hr e t ht v
        have hin := hprivate v w
        rw [heq] at hout
        linarith
    | inr e =>
      rcases e with ⟨v,g⟩
      cases q with
      | inl p =>
        change (PD v).curve g t = T.port p at heq
        by_cases hv : T.portVertex p = v
        · have hp := hport v (⟨p,hv⟩ : T.PortAt v)
          have hloc : (PD v).curve g t =
              (PD v).point (.inl (⟨p,hv⟩ : T.PortAt v)) := heq.trans hp.symm
          exact (PD v).interior_avoids g t ht _ hloc
        · have hsep := d.radius_closedBalls_disjoint hr0 hr (Ne.symm hv)
          have hx : (PD v).curve g t ∈ Metric.closedBall (d.point v) r :=
            Metric.mem_closedBall.mpr (hcurve v g t ht)
          have hy : (PD v).curve g t ∈
              Metric.closedBall (d.point (T.portVertex p)) r := by
            rw [heq]
            exact Metric.mem_closedBall.mpr (T.port_distance p).le
          exact (Set.disjoint_left.mp hsep hx hy).elim
      | inr q =>
        rcases q with ⟨w,x⟩
        change (PD v).curve g t = (PD w).point (.inr x) at heq
        by_cases hvw : v = w
        · subst w
          exact (PD v).interior_avoids g t ht (.inr x) heq
        · have hsep := d.radius_closedBalls_disjoint hr0 hr hvw
          have hx : (PD v).curve g t ∈ Metric.closedBall (d.point v) r :=
            Metric.mem_closedBall.mpr (hcurve v g t ht)
          have hy : (PD v).curve g t ∈ Metric.closedBall (d.point w) r := by
            rw [heq]
            exact Metric.mem_closedBall.mpr (hprivate w x)
          exact (Set.disjoint_left.mp hsep hx hy).elim

/-- Patches may touch their vertex spheres away from the named ports.
The open trimmed host arcs lie outside all of the closed balls. -/
theorem assembledGraph_planar_inClosedBalls : (T.assembledGraph W F P).Planar :=
  ⟨T.assembledDrawingInClosedBalls W F P hr0 hr PD hport hprivate hcurve⟩

end ClosedBalls

variable (hr0 : 0 < r)
  (hr : ∀ v p, p ∈ d.forbidden v → 4*r < dist p (d.point v))
  (PD : ∀ v, PlaneDrawing (P v))
  (hport : ∀ v (p : T.PortAt v), (PD v).point (.inl p) = T.port p.val)
  (hprivate : ∀ v w, dist ((PD v).point (.inr w)) (d.point v) < r)
  (hcurve : ∀ v e t, Inside t → dist ((PD v).curve e t) (d.point v) < r)

/-- Assemble local patches given strict interior bounds. -/
def assembledDrawing : PlaneDrawing (T.assembledGraph W F P) :=
  T.assembledDrawingInClosedBalls W F P hr0 hr PD hport
    (fun v w => (hprivate v w).le) (fun v e t ht => (hcurve v e t ht).le)

include hr0 hr PD hport hprivate hcurve in
/-- The simultaneous patch assembly preserves topological planarity. -/
theorem assembledGraph_planar : (T.assembledGraph W F P).Planar :=
  ⟨T.assembledDrawing W F P hr0 hr PD hport hprivate hcurve⟩

end PlaneDrawing.Trimming
end PlanarHom.MultiGraph
