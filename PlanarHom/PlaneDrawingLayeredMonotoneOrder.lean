module

public import PlanarHom.PlaneDrawingLayeredMonotone

/-!
# Reducing layered edge order to distinct-source comparisons

When destinations uniquely identify edges, a common-source fan is ordered
automatically by its distinct destination heights. For different sources,
it suffices to prove preservation of their strict vertical order.
-/

@[expose] public section

namespace PlanarHom.MultiGraph.PlaneDrawing

variable {V E : Type*} (G : MultiGraph V E)

/-- The edge-order condition of `layeredMonotoneDrawing` follows from a
strict comparison only for edges with different sources. -/
theorem layeredOrder_of_strictSource
    (depth : V → ℕ) (height : V → ℝ)
    (hstep : ∀ e, depth (G.dst e) = depth (G.src e) + 1)
    (hpoint : ∀ u v, depth u = depth v → height u = height v → u = v)
    (hdst : Function.Injective G.dst)
    (hstrict : ∀ e f, depth (G.src e) = depth (G.src f) →
      G.src e ≠ G.src f →
      height (G.src e) < height (G.src f) →
      height (G.dst e) < height (G.dst f)) :
    ∀ e f, e ≠ f → depth (G.src e) = depth (G.src f) →
      (height (G.src e) ≤ height (G.src f) ∧
        height (G.dst e) < height (G.dst f)) ∨
      (height (G.src f) ≤ height (G.src e) ∧
        height (G.dst f) < height (G.dst e)) := by
  intro e f hef hdepth
  by_cases hsrc : G.src e = G.src f
  · have hdstNe : G.dst e ≠ G.dst f := hdst.ne hef
    have hheightNe : height (G.dst e) ≠ height (G.dst f) := by
      intro hh
      exact hdstNe (hpoint _ _ ((hstep e).trans
        (by rw [hdepth]; exact (hstep f).symm)) hh)
    rcases lt_or_gt_of_ne hheightNe with hlt | hgt
    · exact Or.inl ⟨by rw [hsrc], hlt⟩
    · exact Or.inr ⟨by rw [←hsrc], hgt⟩
  · have hheightNe : height (G.src e) ≠ height (G.src f) := by
      intro hh
      exact hsrc (hpoint _ _ hdepth hh)
    rcases lt_or_gt_of_ne hheightNe with hlt | hgt
    · exact Or.inl ⟨hlt.le, hstrict e f hdepth hsrc hlt⟩
    · exact Or.inr ⟨hgt.le,
        hstrict f e hdepth.symm (Ne.symm hsrc) hgt⟩

end PlanarHom.MultiGraph.PlaneDrawing
