module

public import SymPlGH.Source.TwoMatchingConnectedEndpoints
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Combinatorics.SimpleGraph.Trails
public import SymPlGH.Source.Fixed.FixedPairingCurveArcCorrectionNormalization

/-!
# Boundary ends of one connected fixed-pairing curve

The actual edge and local-mate involutions on a complete curve
component form a connected graph of degree at most two. The generic
connected-matching bound therefore limits its boundary ends to two.
Together with the evenness of the boundary count, every
component touching the boundary has exactly two ends.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Diagram
open SymPlGH.Source.MarkedCurve
open scoped Classical

variable {code : ShapeCode} (hwell : code.WellFormed)
    (pairing : FixedPortPairing code)
    (start : Fin code.flag_count)

/-- The edge pairing of flags, restricted to a curve component. -/
noncomputable def componentEdge :
    CurveComponentFlags pairing start →
      CurveComponentFlags pairing start :=
  fun flag =>
    ⟨code.pairing flag.val,
      (curveConnected_edge_iff hwell pairing start flag.val).2
        flag.property⟩

/-- The port mate of flags, restricted to a curve component. -/
noncomputable def componentMate :
    CurveComponentFlags pairing start →
      CurveComponentFlags pairing start :=
  fun flag =>
    ⟨pairing.mateFlag hwell flag.val,
      pairing.mateFlag_preserves_component hwell start flag.val
        flag.property⟩

/-- The component edge map is an involution. -/
theorem componentEdge_involutive :
    Function.Involutive (componentEdge hwell pairing start) := by
  intro flag
  apply Subtype.ext
  exact hwell.pairing_involutive flag.val

/-- The component mate map is an involution. -/
theorem componentMate_involutive :
    Function.Involutive (componentMate hwell pairing start) := by
  intro flag
  apply Subtype.ext
  exact pairing.mateFlag_involutive hwell flag.val

/-- The component edge map has no fixed points. -/
theorem componentEdge_free :
    ∀ flag, componentEdge hwell pairing start flag ≠ flag := by
  intro flag h
  exact hwell.pairing_fixedPointFree flag.val
    (congrArg Subtype.val h)

/-- The graph on the flags of a curve component whose edges are the edge pairs and the port mates. -/
noncomputable def componentGraph :
    SimpleGraph (CurveComponentFlags pairing start) :=
  twoMatchingGraph
    (componentEdge hwell pairing start)
    (componentMate hwell pairing start)
    (componentEdge_involutive hwell pairing start)
    (componentMate_involutive hwell pairing start)
    (componentEdge_free hwell pairing start)

private theorem curveWalk_componentGraph_reachable
    {first last : Fin code.flag_count}
    (hfirst : CurveConnected pairing start first)
    (walk : Walk (CurveMove pairing) first last) :
    ∃ hlast : CurveConnected pairing start last,
      (componentGraph hwell pairing start).Reachable
        ⟨first, hfirst⟩ ⟨last, hlast⟩ := by
  induction walk with
  | refl =>
      exact ⟨hfirst, SimpleGraph.Reachable.refl _⟩
  | @cons first middle last move remaining ih =>
      have hmiddle : CurveConnected pairing start middle := by
        cases move with
        | edge =>
            exact (curveConnected_edge_iff hwell pairing start first).2 hfirst
        | through vertex port =>
            exact (curveConnected_mate_iff pairing start vertex port).2 hfirst
      have hadj :
          (componentGraph hwell pairing start).Adj
            ⟨first, hfirst⟩ ⟨middle, hmiddle⟩ := by
        cases move with
        | edge =>
            change (⟨code.pairing first, hmiddle⟩ :
                CurveComponentFlags pairing start) =
              componentEdge hwell pairing start ⟨first, hfirst⟩ ∨ _
            exact Or.inl (Subtype.ext rfl)
        | through vertex port =>
            change _ ∨
              ((⟨code.portFlag vertex (pairing.mate vertex port),
                hmiddle⟩ : CurveComponentFlags pairing start) =
                  componentMate hwell pairing start
                    ⟨code.portFlag vertex port, hfirst⟩ ∧
                (⟨code.portFlag vertex (pairing.mate vertex port),
                  hmiddle⟩ : CurveComponentFlags pairing start) ≠
                    ⟨code.portFlag vertex port, hfirst⟩)
            right
            constructor
            · apply Subtype.ext
              exact (pairing.mateFlag_portFlag hwell vertex port).symm
            · intro heq
              exact pairing.mate_fixedPointFree vertex port
                (hwell.portFlag_injective vertex
                  (congrArg Subtype.val heq))
      obtain ⟨hlast, hreach⟩ := ih hmiddle
      exact ⟨hlast, hadj.reachable.trans hreach⟩

/-- The simple graph of physical and local matched moves is connected
on each complete component. This is about the component's actual
flags, not about a drawing or an ambient planar map. -/
theorem componentGraph_connected :
    (componentGraph hwell pairing start).Connected := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable
    (componentGraph hwell pairing start)).2
  let root : CurveComponentFlags pairing start :=
    ⟨start, curveConnected_refl pairing start⟩
  refine ⟨root, ?_⟩
  rintro ⟨flag, hflag⟩
  obtain ⟨walk⟩ := hflag
  obtain ⟨hlast, hreach⟩ :=
    curveWalk_componentGraph_reachable hwell pairing start
      (curveConnected_refl pairing start) walk
  exact hreach

include hwell

end SymPlGH.Source
