module

public import PlanarHom.PlaneDrawingPaddedTreePorts
public import PlanarHom.PlanarSeparatedTreeQuotient

/-!
# Incidence after collapsing padded port paths

The padded exterior tree and an inside graph share named boundary ports.
Collapsing every port path onto its original host removes the path edges.
The retained inside and original tree edge occurrences have exactly the
incidence of the unpadded graph, including loops and parallel edges.
-/

@[expose] public section

namespace PlanarHom.MultiGraph

variable {B V Ei Et : Type*}

/-- The original host represented by a vertex of the padded graph. -/
def paddedTreeOwner (host : B → V) (depth : V → ℕ) (boundary : ℕ) :
    B ⊕ (V ⊕ paddedLegNode host depth boundary) → V
  | .inl p => host p
  | .inr (.inl v) => v
  | .inr (.inr pk) => host pk.val.1

/-- The edges that survive the contraction: one inside occurrence or one
original tree occurrence, never an auxiliary port-path edge. -/
def paddedTreeRetainedEdge (host : B → V) (depth : V → ℕ)
    (boundary : ℕ) :
    Ei ⊕ Et → Ei ⊕ (Et ⊕ paddedLegEdge host depth boundary)
  | .inl e => .inl e
  | .inr e => .inr (.inl e)

theorem paddedTreeRetainedEdge_injective
    (host : B → V) (depth : V → ℕ) (boundary : ℕ) :
    Function.Injective (paddedTreeRetainedEdge
      (Ei := Ei) (Et := Et) host depth boundary) := by
  intro e f h
  cases e <;> cases f <;> cases h <;> rfl

/-- The exact multigraph obtained after suppressing all padded legs. -/
def attachInsideToTree (M : MultiGraph B Ei) (T : MultiGraph V Et)
    (host : B → V) : MultiGraph V (Ei ⊕ Et) where
  src
    | .inl e => host (M.src e)
    | .inr e => T.src e
  dst
    | .inl e => host (M.dst e)
    | .inr e => T.dst e

theorem paddedTreeOwner_surjective
    (host : B → V) (depth : V → ℕ) (boundary : ℕ) :
    Function.Surjective (paddedTreeOwner host depth boundary) := by
  intro v
  exact ⟨.inr (.inl v), rfl⟩

/-- Every auxiliary edge stays in one host fiber, regardless of the length
of its path to the common boundary. -/
theorem paddedTreeOwner_leg_src
    (T : MultiGraph V Et) (host : B → V) (depth : V → ℕ)
    (boundary : ℕ) (pk : paddedLegEdge host depth boundary) :
    paddedTreeOwner host depth boundary
        ((paddedTreePorts T host depth boundary).src (.inr pk)) =
      host pk.val.1 := by
  rcases pk with ⟨⟨p, k⟩, hk⟩
  by_cases hs : k = depth (host p)
  · simp [paddedTreePorts, paddedTreeOwner, hs]
  · simp [paddedTreePorts, paddedTreeOwner, hs]

theorem paddedTreeOwner_leg_dst
    (T : MultiGraph V Et) (host : B → V) (depth : V → ℕ)
    (boundary : ℕ) (pk : paddedLegEdge host depth boundary) :
    paddedTreeOwner host depth boundary
        ((paddedTreePorts T host depth boundary).dst (.inr pk)) =
      host pk.val.1 := by
  rcases pk with ⟨⟨p, k⟩, hk⟩
  by_cases hd : k + 1 = boundary
  · simp [paddedTreePorts, paddedTreeOwner, hd]
  · simp [paddedTreePorts, paddedTreeOwner, hd]

/-- Collapsing the port legs gives precisely the graph with the original
tree edges and the inside edges attached at their hosts. -/
theorem paddedTreePorts_quotientGraph_eq
    (M : MultiGraph B Ei) (T : MultiGraph V Et)
    (host : B → V) (depth : V → ℕ) (boundary : ℕ) :
    (glueAtBoundary M (paddedTreePorts T host depth boundary)).quotientGraph
        (paddedTreeOwner host depth boundary)
        (paddedTreeRetainedEdge host depth boundary) =
      attachInsideToTree M T host := by
  apply congrArg₂ MultiGraph.mk
  · funext e
    cases e <;> rfl
  · funext e
    cases e <;> rfl

end PlanarHom.MultiGraph
