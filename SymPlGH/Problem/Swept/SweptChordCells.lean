module

public import SymPlGH.Problem.RedexDiskCrosscutGluing
public import SymPlGH.Problem.ProperDiskArcSides
public import SymPlGH.Problem.CompactCollarWindow
public import SymPlGH.Problem.RoundLegCrossing
public import SymPlGH.Problem.ProperArcFamilyIsotopy

/-!
# The closed cells cut out by a finite round chord family

At a point of the complement, the discarded caps are the maximal
closed sides opposite that point. Their exact simultaneous excision
gives the cell, including its surviving original rim intervals.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set unitInterval

/-- The selected sides are maximal for containment in the original roster. -/
def MaximalSweptSide {A X : Type*} (side : A → Set X) :=
  {i : A // ∀ k, side i ⊆ side k → side k ⊆ side i}

instance {A X : Type*} [Finite A] (side : A → Set X) : Finite (MaximalSweptSide side) :=
  Finite.of_injective (fun i : MaximalSweptSide side => i.val) (fun _ _ => Subtype.ext)

end PlanarHom.MultiGraph
