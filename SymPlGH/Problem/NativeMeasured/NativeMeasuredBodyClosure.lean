module

public import SymPlGH.Problem.NativeMeasured.NativeMeasuredBodyGraft

/-!
# Sew the measured signed body and close its numbered residual caps

The opened tree and its residual cap list use the same original
ports. The final rectangle retains the ordered exterior leads and
both passage squares, with one field payment for each recorded edit.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeBodyPort

open PlanarHom MultiGraph BodyContour Kasteleyn PlanarityLRRealization PlanarHom.MultiGraph.PlaneDrawing SymPlGH.PlaneDrawing

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I U V E B : Type} [Fintype I] [DecidableEq I] [DecidableEq E] [DecidableEq B] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  (old : E → NativeSourceOneSegment sources one)

local notation "Port" => NativeBodyPort R embed I
local notation "Darts" => word (dartPort old)

variable (endpoint : B → Dart E)

local notation "Boundary" => dartPort old ∘ endpoint
local notation "Contour" => word (contourPort old (Boundary))

variable {G : MultiGraph V E} {D : PlaneDrawing G} {U₀ : V → Set Plane} {W₀ : E → Set Plane}
  {plate : ∀ v, ExactDrawingVertexDisk D v (U₀ v)} {strip : ∀ e, ExactDrawingEdgeStrip plate e (W₀ e)}
  {number : E ↪ ℕ} {rotation : RotationRows G} {T part : SelectedSubgraph G}
  {initial final : List (Dart E)} {graftEdits capEdits : List BodyEdit} {W : BodyContour E B}

end SymPlGH.TwoSorted.NativeBodyPort
