module

public import SymPlGH.Problem.Checkerboard.CheckerboardDoubledFaceCopies
public import SymPlGH.Bridge.RotationWheel
public import PlanarHom.PlaneDrawingSelectedSubgraphGeometry

/-!
# Separate the black boundary and the retained physical skeleton

In the doubled wheel, keep the white-side copies and their spokes
as the original connected skeleton. The black-side copies and
selected rim edges form the closed curves. The unused black spokes
run from the skeleton to their exact named boundary ports.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Bridge.RotationWheel
open Classical

open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization
open PlanarHom.ParallelSource (blackFaceCopy whiteFaceCopy blackFaceCopyDart whiteFaceCopyDart)

variable {V E : Type} [Fintype E] [DecidableEq (Dart E)] {G : MultiGraph V E}
variable (R : RotationRows G) (black : Dart E → Bool)

abbrev CheckerboardDoubledSubgraphs.doubled := ParallelSource.rows R 2
open CheckerboardDoubledSubgraphs
abbrev Wheel := graph (doubled R)
abbrev CheckerboardDoubledSubgraphs.B := blackFaceCopyDart black
abbrev CheckerboardDoubledSubgraphs.W := whiteFaceCopyDart black

/-- The retained skeleton uses the other original edge copy and
literal spokes to the original vertices. -/
def checkerboardRetainedSkeleton : SelectedSubgraph (Wheel R) where
  vertices := {w | (∃ v : V, w = .inr v) ∨ ∃ a : Dart E, w = .inl (W black a)}
  edges := {f | (∃ e : E, f = .inl (e,whiteFaceCopy black e)) ∨
    ∃ a : Dart E, f = .inr (.inr (W black a))}
  source_mem := by
    rintro _ (⟨e,rfl⟩ | ⟨a,rfl⟩)
    · exact Or.inr ⟨(e,true),rfl⟩
    · exact Or.inl ⟨(G.dartPair a).1,by rcases a with ⟨e,b⟩; cases b <;> rfl⟩
  target_mem := by
    rintro _ (⟨e,rfl⟩ | ⟨a,rfl⟩)
    · exact Or.inr ⟨(e,false),rfl⟩
    · exact Or.inr ⟨a,rfl⟩

variable (contrasts : ∀ a : Dart E, black (a.1,!a.2) = !black a)
variable (faces : ∀ a : Dart E, black ((R.rotation * reversePerm E) a) = black a)

/-- The closed black paths retain exactly the original black band
copies and the black turns in the original cyclic rows. -/
def checkerboardBlackCurves : SelectedSubgraph (Wheel R) where
  vertices := {w | ∃ a : Dart E, w = .inl (B black a)}
  edges := {f | (∃ e : E, f = .inl (e,blackFaceCopy black e)) ∨
    ∃ a : Dart E, black (reversePerm E a) = true ∧ f = .inr (.inl (B black a))}
  source_mem := by
    rintro _ (⟨e,rfl⟩ | ⟨a,_,rfl⟩)
    · exact ⟨(e,true),rfl⟩
    · exact ⟨a,rfl⟩
  target_mem := by
    rintro _ (⟨e,rfl⟩ | ⟨a,selected,rfl⟩)
    · exact ⟨(e,false),rfl⟩
    · exact ⟨R.rotation a,congrArg Sum.inl (ParallelSource.doubledRotation_blackCorner black contrasts R faces a selected)⟩

end SymPlGH.Bridge.RotationWheel
