module

public import SymPlGH.Statement.PlanarCountingCore

@[expose] public section

/-
Adapted from `PlanarHom/PlanarEmbedding.lean` in the Apache-licensed
`planar-homomorphisms-lean` repository, commit
`9428e8f8abc4ce6ee4d6e3b484675afdd2330df8`.
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

/-!
# Subdivision of a plane multigraph

Every edge occurrence gets its own midpoint vertex. Each half-edge
follows one half of its original continuous curve. This includes
loops, parallel edges, and isolated vertices.
-/

namespace PlanarCounting.Statement

open unitInterval

noncomputable section

/-- Subdivide every edge occurrence once. -/
def MultiGraph.subdivide {V E : Type} (G : MultiGraph V E) :
    MultiGraph (V ⊕ E) (E × Bool) where
  src pair := if pair.2 then Sum.inr pair.1 else Sum.inl (G.src pair.1)
  dst pair := if pair.2 then Sum.inl (G.dst pair.1) else Sum.inr pair.1

namespace PlaneDrawing

/-- The midpoint `1/2` of the unit interval. -/
def half : I := ⟨1 / 2, by constructor <;> norm_num⟩

/-- The midpoint parameter lies in the interior of the unit interval. -/
@[simp] theorem half_inside : Inside half := by norm_num [Inside, half]

/-- The affine reparametrization of the unit interval onto its lower or upper half. -/
def halfParameter (side : Bool) : C(I, I) where
  toFun t := if side then
    ⟨(1 + (t : ℝ)) / 2, by constructor <;> linarith [t.2.1, t.2.2]⟩
    else ⟨(t : ℝ) / 2, by constructor <;> linarith [t.2.1, t.2.2]⟩
  continuous_toFun := by
    cases side <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop

/-- The first half-parameter map sends zero to zero. -/
@[simp] theorem halfParameter_false_zero : halfParameter false 0 = 0 := by
  apply Subtype.ext
  norm_num [halfParameter]

/-- The first half-parameter map sends one to the midpoint. -/
@[simp] theorem halfParameter_false_one : halfParameter false 1 = half := by
  apply Subtype.ext
  norm_num [halfParameter, half]

/-- The second half-parameter map sends zero to the midpoint. -/
@[simp] theorem halfParameter_true_zero : halfParameter true 0 = half := by
  apply Subtype.ext
  norm_num [halfParameter, half]

/-- The second half-parameter map sends one to one. -/
@[simp] theorem halfParameter_true_one : halfParameter true 1 = 1 := by
  apply Subtype.ext
  norm_num [halfParameter]

/-- Both half-parameter maps send interior parameters to interior parameters. -/
theorem halfParameter_inside (side : Bool) {t : I} (ht : Inside t) :
    Inside (halfParameter side t) := by
  rcases ht with ⟨ht0, ht1⟩
  cases side <;> dsimp [Inside, halfParameter] <;>
    constructor <;> linarith

/-- On interior parameters, the two half-parameter maps are jointly injective: equal images force
    the same half and the same parameter. -/
theorem halfParameter_injective {first second : Bool} {s t : I}
    (hs : Inside s) (ht : Inside t)
    (h : halfParameter first s = halfParameter second t) :
    first = second ∧ s = t := by
  have hh := congrArg (fun x : I => (x : ℝ)) h
  rcases hs with ⟨hs0, hs1⟩
  rcases ht with ⟨ht0, ht1⟩
  cases first <;> cases second <;> dsimp [halfParameter] at hh
  · exact ⟨rfl, Subtype.ext (by linarith)⟩
  · exfalso
    linarith
  · exfalso
    linarith
  · exact ⟨rfl, Subtype.ext (by linarith)⟩

/-- The half-parameter maps send interior parameters away from the midpoint. -/
theorem halfParameter_ne_half (side : Bool) {t : I} (ht : Inside t) :
    halfParameter side t ≠ half := by
  intro h
  have hh := congrArg (fun x : I => (x : ℝ)) h
  rcases ht with ⟨ht0, ht1⟩
  cases side <;> dsimp [halfParameter, half] at hh <;> linarith

/-- Restrict each original edge curve to its two half-intervals. -/
def subdivide {V E : Type} {G : MultiGraph V E}
    (drawing : PlaneDrawing G) : PlaneDrawing G.subdivide where
  point := Sum.elim drawing.point (fun edge => drawing.curve edge half)
  point_injective := by
    intro first second h
    cases first with
    | inl first =>
      cases second with
      | inl second =>
          exact congrArg Sum.inl (drawing.point_injective h)
      | inr second =>
          exact False.elim
            (drawing.interior_avoids second half half_inside first h.symm)
    | inr first =>
      cases second with
      | inl second =>
          exact False.elim
            (drawing.interior_avoids first half half_inside second h)
      | inr second =>
          exact congrArg Sum.inr
            (drawing.interior_injective first second half half
              half_inside half_inside h).1
  curve pair := (drawing.curve pair.1).comp (halfParameter pair.2)
  curve_zero := by
    rintro ⟨edge, side⟩
    cases side <;> simp [MultiGraph.subdivide, drawing.curve_zero]
  curve_one := by
    rintro ⟨edge, side⟩
    cases side <;> simp [MultiGraph.subdivide, drawing.curve_one]
  interior_injective := by
    rintro ⟨edge, side⟩ ⟨other, otherSide⟩ s t hs ht h
    obtain ⟨hedge, hparameter⟩ := drawing.interior_injective
      edge other _ _
      (halfParameter_inside side hs)
      (halfParameter_inside otherSide ht) h
    obtain ⟨hsides, hst⟩ := halfParameter_injective hs ht hparameter
    exact ⟨Prod.ext hedge hsides, hst⟩
  interior_avoids := by
    rintro ⟨edge, side⟩ t ht (vertex | other) h
    · exact drawing.interior_avoids edge _
        (halfParameter_inside side ht) vertex h
    · have heq := (drawing.interior_injective edge other _ half
        (halfParameter_inside side ht) half_inside h).2
      exact halfParameter_ne_half side ht heq

end PlaneDrawing

/-- Subdividing every edge of a plane multigraph at its midpoint gives a plane multigraph. -/
theorem MultiGraph.IsPlane.subdivide {V E : Type}
    {G : MultiGraph V E} (hplane : G.IsPlane) :
    G.subdivide.IsPlane := by
  obtain ⟨drawing⟩ := hplane
  exact ⟨drawing.subdivide⟩

end

end PlanarCounting.Statement
