module

public import SymPlGH.Problem.Placed.PlacedBodyAttachRead
public import SymPlGH.Problem.Body.BodySpanningForest

/-!
# A connected selected tree has an exact opened contraction

The expression uses one initial owner and one branch contraction
per selected edge. Its read is the original finite contraction
on precisely those edges, with all other port names held fixed.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set Kasteleyn SymPlGH.Source
open scoped Classical BigOperators

variable {V E : Type} {G : MultiGraph V E}

/-- The selected tree consisting of one original owner. -/
def SelectedSubgraph.singletonOwner (root : V) : SelectedSubgraph G :=
  ⟨{root},∅,fun _ h => (notMem_empty _ h).elim,fun _ h => (notMem_empty _ h).elim⟩

/-- One-node and rooted one-edge contractions of the actual
selected old tree. The expression never closes a residual edge. -/
inductive OpenedTreeExpression : SelectedSubgraph G → Type
  | site (root : V) : OpenedTreeExpression (SelectedSubgraph.singletonOwner root)
  | attach {S : SelectedSubgraph G} (prior : OpenedTreeExpression S) (d : Dart E)
      (tail : (G.dartPair d).1 ∈ S.vertices) (head : (G.dartPair d).2 ∉ S.vertices) :
      OpenedTreeExpression (S.attachOccurrence d.1)

namespace PlacedBodyCoordinates

variable {B K : Type*} (F : PlacedBodyCoordinates (B := B) (K := K) G)

/-- At a sole owner every coordinate is exposed. -/
def singletonOwnerRead (root : V) (pins : F.OpenAssignment (SelectedSubgraph.singletonOwner root)) : K :=
  F.tensor root (fun ⟨p,owned⟩ => pins ⟨p,⟨owned,by
    cases p with
    | inl d => exact notMem_empty d.1
    | inr _ => trivial⟩⟩)

end PlacedBodyCoordinates

namespace OpenedTreeExpression

variable {B K : Type*} (F : PlacedBodyCoordinates (B := B) (K := K) G)

/-- Read the one coordinate of each connecting edge at the
stage when its actual head is attached. -/
def read [CommSemiring K] : {S : SelectedSubgraph G} → OpenedTreeExpression S → F.OpenAssignment S → K
  | _, .site root, pins => F.singletonOwnerRead root pins
  | _, @attach _ _ _ priorSelection prior d _ head, pins =>
    let _ := F.edgeFinite d.1
    ∑ colour : F.edgeIndex d.1, read prior (F.oldPortsAtAttach priorSelection d pins colour) *
      F.tensor (G.dartPair d).2 (F.headPortsAtAttach priorSelection d head pins colour)

end OpenedTreeExpression
end PlanarHom.MultiGraph
