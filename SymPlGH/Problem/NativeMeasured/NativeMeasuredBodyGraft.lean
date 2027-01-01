module

public import SymPlGH.Problem.Native.NativeBodyGraft
public import SymPlGH.Problem.Native.NativeBodyWordGrouping
public import SymPlGH.Problem.Native.NativeNumberedBodyCap
public import SymPlGH.Problem.Numbered.NumberedBodyOwnerSites

/-!
# Pay the original measured forest grafts on the signed contour

The numbered child position determines both signed mate ports.
Grouping the original contour exposes the seam without changing
its payment. Each priced child introduces only its original owner
and its current transport across the retained suffix.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeBodyPort

open PlanarHom MultiGraph Kasteleyn PlanarityLRRealization PlanarHom.MultiGraph.PlaneDrawing SymPlGH.PlaneDrawing

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I U E : Type} [Fintype I] [DecidableEq I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  (old : E → NativeSourceOneSegment sources one)

local notation "Port" => NativeBodyPort R embed I

/-- The original connector occurrence on the measured contour. -/
def dartPort (d : Dart E) : Port := directed (old d.1).val.packet d.2

local notation "Word" => word (dartPort old)

variable {V : Type} {G : MultiGraph V E} [DecidableEq E]
  {D : PlaneDrawing G} {U₀ : V → Set Plane} {W₀ : E → Set Plane}
  {plate : ∀ v, ExactDrawingVertexDisk D v (U₀ v)} {strip : ∀ e, ExactDrawingEdgeStrip plate e (W₀ e)}
  {number : E ↪ ℕ} {rotation : RotationRows G} {T part : SelectedSubgraph G}
  {initial final : List (Dart E)} {edits : List BodyEdit}

end SymPlGH.TwoSorted.NativeBodyPort
