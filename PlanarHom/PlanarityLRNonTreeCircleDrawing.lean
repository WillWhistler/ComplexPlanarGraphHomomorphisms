module

public import PlanarHom.PlanarityLRComponentPortHeights

/-!
# Circle drawing of the computed non-tree matching

For an accepted LR computation, every non-tree occurrence in one DFS
component joins two ports of its finite contour word. The computed port
heights are injective and pairwise noninterleaving, so the explicit disk
arches form an ordinary plane drawing of the matching.
-/

@[expose] public section

namespace PlanarHom.PlanarityLRRealization

open Complexity MultiGraph MultiGraph.Kasteleyn
open PlanarityLRDirect PlanarityLRConstraints
open RadialPottsAssemblyGeometry

noncomputable section

variable (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut)
  (base : Dart (Fin g.edges.length))

abbrev PlanarityLRNonTreeCircleDrawing.selectedBits := (decideAligned g).2
open PlanarityLRNonTreeCircleDrawing

/-- The contour ports that are endpoints of non-tree occurrences. -/
abbrev NonTreePort :=
  {a : Dart (Fin g.edges.length) //
    a ∈ componentPortWord g hg (selectedBits g) base}

/-- One edge occurrence is retained for each matched pair in the component. -/
abbrev NonTreeOccurrence :=
  {e : Fin g.edges.length //
    typedOutward g e ∈ componentPortWord g hg (selectedBits g) base}

/-- The graph on the finite contour ports before its tree is restored. -/
def nonTreeMatching :
    MultiGraph (NonTreePort g hg base) (NonTreeOccurrence g hg base) where
  src e := ⟨typedOutward g e.val, e.property⟩
  dst e := ⟨reversePerm _ (typedOutward g e.val),
    componentPortWord_reverse_mem g hg (selectedBits g) base e.property⟩

/-- Every selected edge joins distinct dart ports, including loops. -/
theorem nonTreeMatching_nonloop
    (e : NonTreeOccurrence g hg base) :
    (nonTreeMatching g hg base).src e ≠
      (nonTreeMatching g hg base).dst e := by
  intro heq
  have h := congrArg Subtype.val heq
  change typedOutward g e.val =
    reversePerm _ (typedOutward g e.val) at h
  have hside := congrArg Prod.snd h
  change (typedOutward g e.val).2 =
    (!(typedOutward g e.val).2) at hside
  cases hb : (typedOutward g e.val).2 <;> simp [hb] at hside

/-- The accepted LR matching has a literal disk-arch plane drawing. -/
def nonTreeMatchingDrawing
    (haccept : (decideAligned g).1 = true) :
    PlaneDrawing (nonTreeMatching g hg base) := by
  let height : NonTreePort g hg base → ℝ :=
    fun p => componentPortHeight g hg (selectedBits g) base p.val
  have hinj : Function.Injective height :=
    componentPortHeight_injective g hg (selectedBits g) base
  have hends := nonTreeMatching_nonloop g hg base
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
  exact circleDrawing (nonTreeMatching g hg base)
    height hinj hends horder

end
end PlanarHom.PlanarityLRRealization
