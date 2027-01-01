module

public import PlanarHom.PlaneDrawingBoundaryGluing

/-!
# Gluing two plane drawings with private vertices on both sides

The drawings share named boundary vertices. Each may also have private
vertices. A level function separates their private vertices and open edge
interiors, so the union is a genuine plane drawing with all edge occurrences.
-/

@[expose] public section

noncomputable section
open Set unitInterval
namespace PlanarHom.MultiGraph

variable {B Wi Wo Ei Eo : Type*}
variable (Gi : MultiGraph (B ⊕ Wi) Ei) (Go : MultiGraph (B ⊕ Wo) Eo)

def includeInside : B ⊕ Wi → B ⊕ (Wi ⊕ Wo)
  | .inl b => .inl b
  | .inr w => .inr (.inl w)

def includeOutside : B ⊕ Wo → B ⊕ (Wi ⊕ Wo)
  | .inl b => .inl b
  | .inr w => .inr (.inr w)

/-- Union of two graphs that identify exactly their named boundary vertices. -/
def glueTwoPrivateAtBoundary : MultiGraph (B ⊕ (Wi ⊕ Wo)) (Ei ⊕ Eo) where
  src := Sum.elim (includeInside ∘ Gi.src) (includeOutside ∘ Go.src)
  dst := Sum.elim (includeInside ∘ Gi.dst) (includeOutside ∘ Go.dst)

namespace PlaneDrawing

variable {Gi Go}

/-- Glue both drawings across a separating level set. -/
def glueTwoPrivateAtBoundary
    (di : PlaneDrawing Gi) (do_ : PlaneDrawing Go)
    (level : Plane → ℝ)
    (hport : ∀ b, di.point (.inl b) = do_.point (.inl b))
    (hinside : ∀ e t, Inside t → level (di.curve e t) < 0)
    (houtside : ∀ e t, Inside t → 0 < level (do_.curve e t))
    (hprivateInside : ∀ w, level (di.point (.inr w)) < 0)
    (hprivateOutside : ∀ w, 0 < level (do_.point (.inr w))) :
    PlaneDrawing (glueTwoPrivateAtBoundary Gi Go) where
  point
    | .inl b => di.point (.inl b)
    | .inr (.inl w) => di.point (.inr w)
    | .inr (.inr w) => do_.point (.inr w)
  point_injective := by
    intro v w h
    cases v with
    | inl b =>
      cases w with
      | inl b' => exact congrArg Sum.inl (Sum.inl_injective (di.point_injective h))
      | inr w =>
        cases w with
        | inl w => cases di.point_injective h
        | inr w =>
          have hb : do_.point (.inl b) = do_.point (.inr w) := (hport b).symm.trans h
          cases do_.point_injective hb
    | inr v =>
      cases v with
      | inl v =>
        cases w with
        | inl b => cases di.point_injective h
        | inr w =>
          cases w with
          | inl w => exact congrArg (fun x => Sum.inr (Sum.inl x)) (Sum.inr_injective (di.point_injective h))
          | inr w =>
            change di.point (.inr v) = do_.point (.inr w) at h
            have hi := hprivateInside v
            have ho := hprivateOutside w
            rw [h] at hi
            exact (lt_asymm ho hi).elim
      | inr v =>
        cases w with
        | inl b =>
          have hb : do_.point (.inr v) = do_.point (.inl b) := h.trans (hport b)
          cases do_.point_injective hb
        | inr w =>
          cases w with
          | inl w =>
            change do_.point (.inr v) = di.point (.inr w) at h
            have hi := hprivateInside w
            have ho := hprivateOutside v
            rw [h] at ho
            exact (lt_asymm ho hi).elim
          | inr w => exact congrArg (fun x => Sum.inr (Sum.inr x)) (Sum.inr_injective (do_.point_injective h))
  curve := Sum.elim di.curve do_.curve
  curve_zero := by
    rintro (e | e)
    · cases h : Gi.src e with
      | inl b => simpa [MultiGraph.glueTwoPrivateAtBoundary, includeInside, h] using di.curve_zero e
      | inr w => simpa [MultiGraph.glueTwoPrivateAtBoundary, includeInside, h] using di.curve_zero e
    · cases h : Go.src e with
      | inl b =>
        simpa [MultiGraph.glueTwoPrivateAtBoundary, includeOutside, h, hport] using do_.curve_zero e
      | inr w => simpa [MultiGraph.glueTwoPrivateAtBoundary, includeOutside, h] using do_.curve_zero e
  curve_one := by
    rintro (e | e)
    · cases h : Gi.dst e with
      | inl b => simpa [MultiGraph.glueTwoPrivateAtBoundary, includeInside, h] using di.curve_one e
      | inr w => simpa [MultiGraph.glueTwoPrivateAtBoundary, includeInside, h] using di.curve_one e
    · cases h : Go.dst e with
      | inl b =>
        simpa [MultiGraph.glueTwoPrivateAtBoundary, includeOutside, h, hport] using do_.curve_one e
      | inr w => simpa [MultiGraph.glueTwoPrivateAtBoundary, includeOutside, h] using do_.curve_one e
  interior_injective := by
    intro e f s t hs ht heq
    cases e with
    | inl e =>
      cases f with
      | inl f =>
        obtain ⟨hef, hst⟩ := di.interior_injective e f s t hs ht heq
        exact ⟨congrArg Sum.inl hef, hst⟩
      | inr f =>
        change di.curve e s = do_.curve f t at heq
        have hi := hinside e s hs
        have ho := houtside f t ht
        rw [heq] at hi
        exact (lt_asymm ho hi).elim
    | inr e =>
      cases f with
      | inl f =>
        change do_.curve e s = di.curve f t at heq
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
      | inl b => exact di.interior_avoids e t ht (.inl b) heq
      | inr v =>
        cases v with
        | inl w => exact di.interior_avoids e t ht (.inr w) heq
        | inr w =>
          change di.curve e t = do_.point (.inr w) at heq
          have hi := hinside e t ht
          have ho := hprivateOutside w
          rw [heq] at hi
          exact (lt_asymm ho hi).elim
    | inr e =>
      cases v with
      | inl b => exact do_.interior_avoids e t ht (.inl b) (heq.trans (hport b))
      | inr v =>
        cases v with
        | inl w =>
          change do_.curve e t = di.point (.inr w) at heq
          have hi := hprivateInside w
          have ho := houtside e t ht
          rw [heq] at ho
          exact (lt_asymm ho hi).elim
        | inr w => exact do_.interior_avoids e t ht (.inr w) heq

end PlaneDrawing
end PlanarHom.MultiGraph
