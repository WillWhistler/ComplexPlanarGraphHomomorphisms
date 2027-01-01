module

public import PlanarHom.PlanarityLRNonTreePortEquiv

/-!
# Half-plane drawing of an accepted LR matching

The same computed contour order used for the disk drawing also gives literal
parabolic arches in the right half-plane. Their endpoints lie on its vertical
boundary, and every open edge interior lies strictly to the right.
-/

@[expose] public section

namespace PlanarHom.PlanarityLRRealization

open Complexity MultiGraph MultiGraph.Kasteleyn unitInterval
open PlanarityLRDirect PlanarityLRConstraints

noncomputable section

/-- A noninterleaving matching drawn by parabolic arches on one side of its
ordered port line. -/
def halfPlaneMatchingDrawing {V E : Type*} (G : MultiGraph V E)
    (height : V → ℝ) (hinj : Function.Injective height)
    (hends : ∀ e, G.src e ≠ G.dst e)
    (horder : ∀ e f, e ≠ f → Noninterleaving
      (min (height (G.src e)) (height (G.dst e)))
      (max (height (G.src e)) (height (G.dst e)))
      (min (height (G.src f)) (height (G.dst f)))
      (max (height (G.src f)) (height (G.dst f)))) : PlaneDrawing G where
  point v := (0, height v)
  point_injective := by
    intro u v h
    exact hinj (congrArg Prod.snd h)
  curve e := arch 0 (height (G.src e)) (height (G.dst e))
  curve_zero e := arch_zero _ _ _
  curve_one e := arch_one _ _ _
  interior_injective := by
    intro e f s t hs ht h
    by_cases hef : e = f
    · subst f
      exact ⟨rfl, arch_injective_of_ne _ _ _ (hinj.ne (hends e)) h⟩
    · exact (Set.disjoint_left.mp (arch_ranges_disjoint_unordered _ _ _ _ _
        (hinj.ne (hends e)) (hinj.ne (hends f)) (horder e f hef))
        ⟨s, rfl⟩ ⟨t, h.symm⟩).elim
  interior_avoids := by
    intro e t ht v h
    have hi := arch_right_of_ne 0 _ _ (hinj.ne (hends e)) t ht
    have hx := congrArg Prod.fst h
    exact (ne_of_gt hi) hx

variable (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut)
  (base : Dart (Fin g.edges.length))

abbrev PlanarityLRHalfPlaneMatching.selectedBits := (decideAligned g).2
open PlanarityLRHalfPlaneMatching

/-- The accepted computed component matching in the right half-plane. -/
def nonTreeMatchingHalfPlaneDrawing
    (haccept : (decideAligned g).1 = true) :
    PlaneDrawing (nonTreeMatching g hg base) := by
  let height : NonTreePort g hg base → ℝ :=
    fun p => componentPortHeight g hg (selectedBits g) base p.val
  have hinj := componentPortHeight_injective g hg (selectedBits g) base
  have hLR := (decideAligned_sound g haccept).1
  have halign := (decideAligned_sound g haccept).2
  have horder : ∀ e f : NonTreeOccurrence g hg base, e ≠ f →
      Noninterleaving
        (min (height ((nonTreeMatching g hg base).src e))
          (height ((nonTreeMatching g hg base).dst e)))
        (max (height ((nonTreeMatching g hg base).src e))
          (height ((nonTreeMatching g hg base).dst e)))
        (min (height ((nonTreeMatching g hg base).src f))
          (height ((nonTreeMatching g hg base).dst f)))
        (max (height ((nonTreeMatching g hg base).src f))
          (height ((nonTreeMatching g hg base).dst f))) := by
    intro e f hef
    exact componentOccurrenceHeights_noninterleaving
      g hg (selectedBits g) hLR halign base e.val f.val
      e.property f.property (by intro h; exact hef (Subtype.ext h))
  exact halfPlaneMatchingDrawing (nonTreeMatching g hg base)
    height hinj (nonTreeMatching_nonloop g hg base) horder

theorem nonTreeMatchingHalfPlaneDrawing_point
    (haccept : (decideAligned g).1 = true)
    (p : NonTreePort g hg base) :
    (nonTreeMatchingHalfPlaneDrawing g hg base haccept).point p =
      (0, componentPortHeight g hg (selectedBits g) base p.val) := by
  rfl

theorem nonTreeMatchingHalfPlaneDrawing_right
    (haccept : (decideAligned g).1 = true)
    (e : NonTreeOccurrence g hg base) (t : I) (ht : Inside t) :
    0 < ((nonTreeMatchingHalfPlaneDrawing g hg base haccept).curve e t).1 := by
  change 0 < (arch 0
    (componentPortHeight g hg (selectedBits g) base
      ((nonTreeMatching g hg base).src e).val)
    (componentPortHeight g hg (selectedBits g) base
      ((nonTreeMatching g hg base).dst e).val) t).1
  exact arch_right_of_ne 0 _ _
    ((componentPortHeight_injective g hg (selectedBits g) base).ne
      (nonTreeMatching_nonloop g hg base e)) t ht

end
end PlanarHom.PlanarityLRRealization
