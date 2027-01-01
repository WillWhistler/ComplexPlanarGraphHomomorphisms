module

public import PlanarHom.PlanarityLRHalfPlaneMatching
public import PlanarHom.PlaneDrawingLayeredMonotone

/-!
# Gluing a layered exterior tree to the computed LR matching

The outside graph may have arbitrarily many depth layers. Its boundary
vertices are the named LR contour ports; the depth, height and edge-order
conditions give a literal straight-line plane drawing. This isolates the
remaining DFS combinatorics from the geometric gluing argument.
-/

@[expose] public section

namespace PlanarHom.PlanarityLRRealization

open Complexity MultiGraph MultiGraph.Kasteleyn unitInterval
open PlanarityLRDirect PlanarityLRConstraints

noncomputable section

variable (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut)
  (base : Dart (Fin g.edges.length))

abbrev PlanarityLRLayeredTreeGluing.selectedBits := (decideAligned g).2
open PlanarityLRLayeredTreeGluing

/-- Glue any right-half-plane drawing of the computed matching to a monotone
layered exterior graph at the same named boundary coordinates. -/
def nonTreeMatchingWithLayeredExteriorFromDrawing
    (di : PlaneDrawing (nonTreeMatching g hg base))
    (portHeight : NonTreePort g hg base → ℝ)
    (hmatchingPort : ∀ p, di.point p = (0, portHeight p))
    (hmatchingRight : ∀ e t, Inside t → 0 < (di.curve e t).1)
    {W Eo : Type*} (Go : MultiGraph (NonTreePort g hg base ⊕ W) Eo)
    (depth : (NonTreePort g hg base ⊕ W) → ℕ)
    (height : (NonTreePort g hg base ⊕ W) → ℝ)
    (boundary : ℕ)
    (hstep : ∀ e, depth (Go.dst e) = depth (Go.src e) + 1)
    (hpoint : ∀ u v, depth u = depth v → height u = height v → u = v)
    (horder : ∀ e f, e ≠ f → depth (Go.src e) = depth (Go.src f) →
      (height (Go.src e) ≤ height (Go.src f) ∧
        height (Go.dst e) < height (Go.dst f)) ∨
      (height (Go.src f) ≤ height (Go.src e) ∧
        height (Go.dst f) < height (Go.dst e)))
    (hbound : ∀ e, depth (Go.dst e) ≤ boundary)
    (hportDepth : ∀ p, depth (.inl p) = boundary)
    (hportHeight : ∀ p, height (.inl p) = portHeight p)
    (hprivate : ∀ w, depth (.inr w) < boundary) :
    PlaneDrawing (MultiGraph.glueAtBoundary
      (nonTreeMatching g hg base) Go) := by
  let do_ := PlaneDrawing.layeredMonotoneDrawing Go depth height boundary
    hstep hpoint horder
  apply PlaneDrawing.glueAtBoundary
    (nonTreeMatching g hg base) Go di do_ (fun p => -p.1)
  · intro p
    calc
      di.point p = (0, portHeight p) := hmatchingPort p
      _ = do_.point (.inl p) := by
        simp [do_, hportDepth p, hportHeight p]
  · intro e t ht
    exact neg_lt_zero.mpr (hmatchingRight e t ht)
  · intro e t ht
    exact neg_pos.mpr
      (PlaneDrawing.layeredMonotoneDrawing_left Go depth height boundary
        hstep hpoint horder hbound e t ht)
  · intro w
    have hd : (depth (.inr w) : ℝ) < boundary := by
      exact_mod_cast hprivate w
    change 0 < -((depth (.inr w) : ℝ) - (boundary : ℝ))
    linarith

/-- A monotone layered exterior graph at the exact computed contour ports
glues to the accepted non-tree matching as a literal plane drawing. -/
def nonTreeMatchingWithLayeredExteriorDrawing
    (haccept : (decideAligned g).1 = true)
    {W Eo : Type*} (Go : MultiGraph (NonTreePort g hg base ⊕ W) Eo)
    (depth : (NonTreePort g hg base ⊕ W) → ℕ)
    (height : (NonTreePort g hg base ⊕ W) → ℝ)
    (boundary : ℕ)
    (hstep : ∀ e, depth (Go.dst e) = depth (Go.src e) + 1)
    (hpoint : ∀ u v, depth u = depth v → height u = height v → u = v)
    (horder : ∀ e f, e ≠ f → depth (Go.src e) = depth (Go.src f) →
      (height (Go.src e) ≤ height (Go.src f) ∧
        height (Go.dst e) < height (Go.dst f)) ∨
      (height (Go.src f) ≤ height (Go.src e) ∧
        height (Go.dst f) < height (Go.dst e)))
    (hbound : ∀ e, depth (Go.dst e) ≤ boundary)
    (hportDepth : ∀ p, depth (.inl p) = boundary)
    (hportHeight : ∀ p, height (.inl p) =
      componentPortHeight g hg (selectedBits g) base p.val)
    (hprivate : ∀ w, depth (.inr w) < boundary) :
    PlaneDrawing (MultiGraph.glueAtBoundary
      (nonTreeMatching g hg base) Go) := by
  exact nonTreeMatchingWithLayeredExteriorFromDrawing g hg base
    (nonTreeMatchingHalfPlaneDrawing g hg base haccept)
    (fun p => componentPortHeight g hg (selectedBits g) base p.val)
    (nonTreeMatchingHalfPlaneDrawing_point g hg base haccept)
    (nonTreeMatchingHalfPlaneDrawing_right g hg base haccept)
    Go depth height boundary hstep hpoint horder hbound
    hportDepth hportHeight hprivate

end
end PlanarHom.PlanarityLRRealization
