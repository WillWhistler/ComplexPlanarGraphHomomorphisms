module

public import SymPlGH.Source.MarkedCurvePotential
public import SymPlGH.Source.Fixed.FixedPairingCurveWalk
/-!
# Components of the paired-port curve graph

Following edges and fixed vertex pairings partitions the flags of a shape
into curves. For one component, each matched pair of ordered ports is
recorded exactly once, using its numerically smaller port as the slot
representative. This constructs the reference marking used by the local
crossing-parity theorem directly from the finite shape tables.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Diagram
open SymPlGH.Source.MarkedCurve
open scoped Classical

/-- Connectivity by a finite succession of edge and paired-port moves. -/
def CurveConnected {code : ShapeCode}
    (pairing : FixedPortPairing code)
    (first last : Fin code.flag_count) : Prop :=
  Reachable (Step := CurveMove pairing) first last

/-- Regard the paired-port move graph as an undirected marked-step system.
The crossing bit here is identically zero; this structure supplies path
reversal for component arguments. -/
def curveMoveSystem {code : ShapeCode}
    (hwell : code.WellFormed)
    (pairing : FixedPortPairing code) :
    ReversibleCrossing (CurveMove pairing) where
  reverse := fun move => move.reverse hwell
  crosses := fun _ => false
  crosses_reverse := by intros; rfl

/-- Every flag is curve-connected to itself. -/
theorem curveConnected_refl {code : ShapeCode}
    (pairing : FixedPortPairing code)
    (flag : Fin code.flag_count) :
    CurveConnected pairing flag flag :=
  ⟨Walk.refl flag⟩

/-- Curve connectivity is symmetric. -/
theorem curveConnected_symm {code : ShapeCode}
    (hwell : code.WellFormed)
    (pairing : FixedPortPairing code)
    {first last : Fin code.flag_count}
    (h : CurveConnected pairing first last) :
    CurveConnected pairing last first := by
  obtain ⟨walk⟩ := h
  exact ⟨walk.reverse (curveMoveSystem hwell pairing)⟩

/-- Curve connectivity is transitive. -/
theorem curveConnected_trans {code : ShapeCode}
    (pairing : FixedPortPairing code)
    {first middle last : Fin code.flag_count}
    (hfirst : CurveConnected pairing first middle)
    (hlast : CurveConnected pairing middle last) :
    CurveConnected pairing first last := by
  obtain ⟨firstWalk⟩ := hfirst
  obtain ⟨lastWalk⟩ := hlast
  exact ⟨firstWalk.append lastWalk⟩

/-- Curve connected flags reach the same flags. -/
theorem curveConnected_iff_of_connected {code : ShapeCode}
    (hwell : code.WellFormed)
    (pairing : FixedPortPairing code)
    {first second target : Fin code.flag_count}
    (h : CurveConnected pairing first second) :
    CurveConnected pairing first target ↔
      CurveConnected pairing second target := by
  constructor
  · intro htarget
    exact curveConnected_trans pairing
      (curveConnected_symm hwell pairing h) htarget
  · intro htarget
    exact curveConnected_trans pairing h htarget

/-- Both ordered-port ends of one local pass lie in the same curve. -/
theorem curveConnected_mate_iff {code : ShapeCode}
    (pairing : FixedPortPairing code)
    (start : Fin code.flag_count)
    (vertex : Fin code.vertexCount)
    (port : Fin (code.arity vertex)) :
    CurveConnected pairing start
        (code.portFlag vertex (pairing.mate vertex port)) ↔
      CurveConnected pairing start (code.portFlag vertex port) := by
  constructor
  · rintro ⟨walk⟩
    have hback : Walk (CurveMove pairing)
        (code.portFlag vertex (pairing.mate vertex port))
        (code.portFlag vertex port) := by
      simpa only [pairing.mate_involutive] using
        (Walk.cons (CurveMove.through (pairing := pairing)
          vertex (pairing.mate vertex port))
          (Walk.refl _))
    exact ⟨walk.append hback⟩
  · rintro ⟨walk⟩
    exact ⟨walk.append
      (Walk.cons (CurveMove.through (pairing := pairing)
        vertex port) (Walk.refl _))⟩

/-- Crossing an ordinary edge stays in the same curve component. -/
theorem curveConnected_edge_iff {code : ShapeCode}
    (hwell : code.WellFormed)
    (pairing : FixedPortPairing code)
    (start flag : Fin code.flag_count) :
    CurveConnected pairing start (code.pairing flag) ↔
      CurveConnected pairing start flag := by
  constructor
  · rintro ⟨walk⟩
    have hback : Walk (CurveMove pairing)
        (code.pairing flag) flag := by
      exact Eq.mp
        (congrArg (Walk (CurveMove pairing) (code.pairing flag))
          (hwell.pairing_involutive flag))
        (Walk.cons (CurveMove.edge (pairing := pairing)
          (code.pairing flag)) (Walk.refl _))
    exact ⟨walk.append hback⟩
  · rintro ⟨walk⟩
    exact ⟨walk.append
      (Walk.cons (CurveMove.edge (pairing := pairing) flag)
        (Walk.refl _))⟩

/-- The smaller numeric port is the canonical representative of a
matched local pass. -/
def FixedPortPairing.canonicalPort
    {code : ShapeCode} (pairing : FixedPortPairing code)
    (vertex : Fin code.vertexCount)
    (port : Fin (code.arity vertex)) :
    Fin (code.arity vertex) :=
  if port.val < (pairing.mate vertex port).val then port
  else pairing.mate vertex port

end SymPlGH.Source
