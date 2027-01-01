module

public import PlanarHom.PlanarEmbedding

/-!
# Gluing drawings along a finite set of boundary vertices

An inside drawing has only boundary vertices. An outside drawing may also have
private vertices. When their edge interiors lie on opposite sides of a level
set, and the named boundary points agree, their union is an ordinary plane
drawing. The argument keeps edge occurrences, loops, and parallel edges.
-/

@[expose] public section

noncomputable section
open Set unitInterval

namespace PlanarHom.MultiGraph

variable {B W Ei Eo : Type*}
variable (Gi : MultiGraph B Ei) (Go : MultiGraph (B ⊕ W) Eo)

/-- The graph obtained by identifying the named ports of two pieces. -/
def glueAtBoundary : MultiGraph (B ⊕ W) (Ei ⊕ Eo) where
  src
    | .inl e => .inl (Gi.src e)
    | .inr e => Go.src e
  dst
    | .inl e => .inl (Gi.dst e)
    | .inr e => Go.dst e

namespace PlaneDrawing

/-- Geometric gluing along a level set. Strict separation is required only
for open edge interiors and private outside vertices; the edge endpoints may
lie on the level set. -/
def glueAtBoundary
    (di : PlaneDrawing Gi) (do_ : PlaneDrawing Go)
    (level : Plane → ℝ)
    (hport : ∀ b, di.point b = do_.point (.inl b))
    (hinside : ∀ e t, Inside t → level (di.curve e t) < 0)
    (houtside : ∀ e t, Inside t → 0 < level (do_.curve e t))
    (hprivate : ∀ w, 0 < level (do_.point (.inr w))) :
    PlaneDrawing (glueAtBoundary Gi Go) where
  point := do_.point
  point_injective := do_.point_injective
  curve
    | .inl e => di.curve e
    | .inr e => do_.curve e
  curve_zero := by
    intro e
    cases e with
    | inl e => simpa [MultiGraph.glueAtBoundary, hport] using di.curve_zero e
    | inr e => exact do_.curve_zero e
  curve_one := by
    intro e
    cases e with
    | inl e => simpa [MultiGraph.glueAtBoundary, hport] using di.curve_one e
    | inr e => exact do_.curve_one e
  interior_injective := by
    intro e f s t hs ht heq
    cases e with
    | inl e =>
      cases f with
      | inl f =>
        obtain ⟨hef, hst⟩ := di.interior_injective e f s t hs ht heq
        exact ⟨congrArg Sum.inl hef, hst⟩
      | inr f =>
        have hi := hinside e s hs
        have ho := houtside f t ht
        rw [heq] at hi
        exact (lt_asymm ho hi).elim
    | inr e =>
      cases f with
      | inl f =>
        have ho := houtside e s hs
        have hi := hinside f t ht
        rw [heq] at ho
        exact (lt_asymm ho hi).elim
      | inr f =>
        obtain ⟨hef, hst⟩ := do_.interior_injective e f s t hs ht heq
        exact ⟨congrArg Sum.inr hef, hst⟩
  interior_avoids := by
    intro e t ht v heq
    cases e with
    | inl e =>
      cases v with
      | inl b =>
        exact di.interior_avoids e t ht b (heq.trans (hport b).symm)
      | inr w =>
        have hi := hinside e t ht
        have ho := hprivate w
        rw [heq] at hi
        exact (lt_asymm ho hi).elim
    | inr e =>
      exact do_.interior_avoids e t ht v heq

/-- The same gluing data gives the public topological planarity predicate. -/
theorem planar_glueAtBoundary
    (di : PlaneDrawing Gi) (do_ : PlaneDrawing Go)
    (level : Plane → ℝ)
    (hport : ∀ b, di.point b = do_.point (.inl b))
    (hinside : ∀ e t, Inside t → level (di.curve e t) < 0)
    (houtside : ∀ e t, Inside t → 0 < level (do_.curve e t))
    (hprivate : ∀ w, 0 < level (do_.point (.inr w))) :
    (MultiGraph.glueAtBoundary Gi Go).Planar :=
  ⟨glueAtBoundary Gi Go di do_ level hport hinside houtside hprivate⟩

end PlaneDrawing
end PlanarHom.MultiGraph
