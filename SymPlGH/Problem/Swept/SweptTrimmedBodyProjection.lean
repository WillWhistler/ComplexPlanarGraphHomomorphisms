module

public import SymPlGH.Problem.Swept.SweptWindowSeparatedBody
public import SymPlGH.Problem.Swept.SweptCellBodyComponent

/-!
# Original component addresses on a trimmed swept drawing

Separating contacts leaves the old component graph unchanged.
An old midpoint and each of its trimmed rim terminals have
the same original component. Interior old vertices keep their names.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PlaneDrawing

open Set unitInterval Kasteleyn
open scoped Classical

variable {V E : Type} {G : MultiGraph V E} (D : PlaneDrawing G) (W : Plane ≃ₜ Plane)
  (clear : ∀ e t, Inside t → D.curve e t ∉ frontier (homeomorphicClosedDisk W))
  (row : D.SweptWindowRimRow W)

local notation "augmented" => D.sweptWindowAugmentedDrawing W clear row
local notation "rim" => SelectedSubgraph.edges (D.sweptWindowRim W clear row)
local notation "oldBody" => D.sweptRegionBody W
local notation "oldRoom" => interior (homeomorphicClosedDisk W)
local notation "oldRim" => frontier (homeomorphicClosedDisk W)

/-- Each trimmed occurrence is the same original inboard wire piece. -/
def sweptTrimmedEdge (a : D.SweptWindowEdge W) : {e // e ∉ rim} :=
  ⟨.inl a,fun ⟨_,same⟩ => Sum.inr_ne_inl same⟩

/-- The retained wires have exactly the old occurrence names. -/
def sweptTrimmedEdgeEquiv : D.SweptWindowEdge W ≃ {e // e ∉ rim} :=
  Equiv.ofBijective (D.sweptTrimmedEdge W clear row)
    ⟨fun _ _ same => Sum.inl.inj (congrArg Subtype.val same),by
      rintro ⟨a | a,kept⟩
      · exact ⟨a,Subtype.ext rfl⟩
      · exact (kept ⟨a,rfl⟩).elim⟩

/-- The trimmed edge equivalence is the trimmed edge map. -/
@[simp] theorem sweptTrimmedEdgeEquiv_apply (a : D.SweptWindowEdge W) :
    D.sweptTrimmedEdgeEquiv W clear row a = D.sweptTrimmedEdge W clear row a := rfl

end PlanarHom.MultiGraph.PlaneDrawing
