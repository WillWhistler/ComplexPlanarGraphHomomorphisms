module

public import SymPlGH.Problem.Swept.SweptCellOriginalPieces
public import PlanarHom.PlanarityLRRealizationGermPieces

/-!
# Original endpoint occurrences at swept cuts

Every old dart that leaves the interior goes to its original
rim contact. A midpoint subdivision names both exposed occurrences
of a wire that runs through the cell, including a loop at one contact.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PlaneDrawing

open Set unitInterval Kasteleyn

variable {V E : Type} {G : MultiGraph V E} (D : PlaneDrawing G) (C : Plane ≃ₜ Plane)

/-- An original end occurrence, carrying the orientation from
its interior midpoint towards the original cut contact. -/
abbrev SweptCutPort := {a : Dart (E × Bool) //
  (G.subdivide.dartPair a).1 ∈ (D.sweptRegionBody C).vertices ∧
    D.subdivide.point (G.subdivide.dartPair (a.1,!a.2)).1 ∈ frontier (homeomorphicClosedDisk C)}

/-- The outgoing darts of a swept cut port. -/
def sweptCutOutgoing : D.SweptCutPort C ↪ Dart (E × Bool) :=
  ⟨Subtype.val, Subtype.val_injective⟩

/-- The literal endpoint name of an original edge occurrence. -/
def sweptOldEnd (G : MultiGraph V E) (e : E) (towardTarget : Bool) : V :=
  if towardTarget then G.dst e else G.src e

/-- Recover the orientation and original boundary point of a cut
port. The original midpoint is never a cut contact. -/
theorem SweptCutPort.read (clear : ∀ e t, Inside t → D.curve e t ∉ frontier (homeomorphicClosedDisk C))
    (p : D.SweptCutPort C) :
    p.val.2 = p.val.1.2 ∧
    D.curve p.val.1.1 half ∈ interior (homeomorphicClosedDisk C) ∧
    D.point (sweptOldEnd G p.val.1.1 p.val.1.2) ∈ frontier (homeomorphicClosedDisk C) := by
  obtain ⟨⟨⟨e,b⟩,s⟩,tail,head⟩ := p
  change s = b ∧ D.curve e half ∈ interior (homeomorphicClosedDisk C) ∧
    D.point (sweptOldEnd G e b) ∈ frontier (homeomorphicClosedDisk C)
  cases b <;> cases s
  · exact ⟨rfl,tail,head⟩
  · exact (clear e half half_inside head).elim
  · exact (clear e half half_inside head).elim
  · exact ⟨rfl,tail,head⟩

end PlanarHom.MultiGraph.PlaneDrawing
