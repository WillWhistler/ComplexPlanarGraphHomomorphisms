module

public import PlanarHom.PlanarityLRFullContourHeights
public import PlanarHom.PlanarityLRHalfPlaneMatching

/-!
# The accepted matching at full contour rank heights

The non-tree occurrence matching has the same literal half-plane arch drawing
when named ports sit at their ranks in the unfiltered DFS contour. Selected
tree darts leave gaps among these heights, where exterior tree vertices can
be placed without changing the boundary-port order.
-/

@[expose] public section

namespace PlanarHom.PlanarityLRRealization

open Complexity MultiGraph MultiGraph.Kasteleyn unitInterval
open PlanarityLRDirect PlanarityLRConstraints

noncomputable section

variable (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut)
  (base : Dart (Fin g.edges.length))

abbrev PlanarityLRFullContourMatching.selectedBits := (decideAligned g).2
open PlanarityLRFullContourMatching

/-- The accepted non-tree matching with boundary points at full contour
ranks, including gaps occupied by selected-tree darts. -/
def nonTreeMatchingFullHeightDrawing
    (haccept : (decideAligned g).1 = true) :
    PlaneDrawing (nonTreeMatching g hg base) := by
  let height : NonTreePort g hg base → ℝ :=
    fun p => componentFullHeight g hg (selectedBits g) base p.val
  have hinj : Function.Injective height :=
    componentFullHeight_onPorts_injective g hg (selectedBits g) base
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
    exact componentOccurrenceFullHeights_noninterleaving
      g hg (selectedBits g) hLR halign base e.val f.val
      e.property f.property (by intro h; exact hef (Subtype.ext h))
  exact halfPlaneMatchingDrawing (nonTreeMatching g hg base)
    height hinj (nonTreeMatching_nonloop g hg base) horder

theorem nonTreeMatchingFullHeightDrawing_point
    (haccept : (decideAligned g).1 = true)
    (p : NonTreePort g hg base) :
    (nonTreeMatchingFullHeightDrawing g hg base haccept).point p =
      (0, componentFullHeight g hg (selectedBits g) base p.val) := rfl

theorem nonTreeMatchingFullHeightDrawing_right
    (haccept : (decideAligned g).1 = true)
    (e : NonTreeOccurrence g hg base) (t : I) (ht : Inside t) :
    0 < ((nonTreeMatchingFullHeightDrawing g hg base haccept).curve e t).1 := by
  change 0 < (arch 0
    (componentFullHeight g hg (selectedBits g) base
      ((nonTreeMatching g hg base).src e).val)
    (componentFullHeight g hg (selectedBits g) base
      ((nonTreeMatching g hg base).dst e).val) t).1
  have hinj : Function.Injective (fun p : NonTreePort g hg base =>
      componentFullHeight g hg (selectedBits g) base p.val) :=
    componentFullHeight_onPorts_injective g hg (selectedBits g) base
  exact arch_right_of_ne 0 _ _
    (hinj.ne (nonTreeMatching_nonloop g hg base e)) t ht

end
end PlanarHom.PlanarityLRRealization
