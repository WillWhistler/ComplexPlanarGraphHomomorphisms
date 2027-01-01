module

public import SymPlGH.Diagram.Code
public import SymPlGH.Source.MarkedCurveParity

/-!
# Local curve passes in an ordered-port shape code

A fixed-pairing signature pairs ports at each vertex. This module
translates those pairings to a partial involution on the shape's actual
flag table: vertex flags have one through-partner, while boundary flags
have none. Together with the shape's edge pairing, this is the finite
alternating graph whose connected components are curves. Its local
crossing predicate uses the actual clockwise port order.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Diagram

/-- A fixed matching of ordered ports at every vertex of a shape code. -/
structure FixedPortPairing (code : ShapeCode) where
  mate : (vertex : Fin code.vertexCount) →
    Fin (code.arity vertex) → Fin (code.arity vertex)
  mate_involutive :
    ∀ vertex port, mate vertex (mate vertex port) = port
  mate_fixedPointFree :
    ∀ vertex port, mate vertex port ≠ port

end SymPlGH.Source

namespace SymPlGH.Diagram.ShapeCode

open SymPlGH.Source

/-- Recover the ordered port occupied by an attached flag. -/
noncomputable def portOfFlag (code : ShapeCode)
    (hwell : code.WellFormed)
    (vertex : Fin code.vertexCount)
    (flag : Fin code.flag_count)
    (hattach : code.attach flag = Sum.inl vertex) :
    Fin (code.arity vertex) :=
  Classical.choose (hwell.portFlag_complete vertex flag hattach)

/-- The port flag of the port of a vertex flag is that flag. -/
theorem portFlag_portOfFlag (code : ShapeCode)
    (hwell : code.WellFormed)
    (vertex : Fin code.vertexCount)
    (flag : Fin code.flag_count)
    (hattach : code.attach flag = Sum.inl vertex) :
    code.portFlag vertex
      (code.portOfFlag hwell vertex flag hattach) = flag :=
  Classical.choose_spec (hwell.portFlag_complete vertex flag hattach)

/-- The port of the flag of a port is that port. -/
theorem portOfFlag_portFlag (code : ShapeCode)
    (hwell : code.WellFormed)
    (vertex : Fin code.vertexCount)
    (port : Fin (code.arity vertex)) :
    code.portOfFlag hwell vertex (code.portFlag vertex port)
      (hwell.attach_portFlag vertex port) = port := by
  apply hwell.portFlag_injective vertex
  exact code.portFlag_portOfFlag hwell vertex
    (code.portFlag vertex port) (hwell.attach_portFlag vertex port)

end SymPlGH.Diagram.ShapeCode

namespace SymPlGH.Source

open SymPlGH.Diagram

/-- Two chords in a linearised clockwise port order interleave. -/
def PortPairsInterleave (firstA secondA firstB secondB : ℕ) : Prop :=
  let lowA := min firstA secondA
  let highA := max firstA secondA
  let lowB := min firstB secondB
  let highB := max firstB secondB
  (lowA < lowB ∧ lowB < highA ∧ highA < highB) ∨
    (lowB < lowA ∧ lowA < highB ∧ highB < highA)

/-- Whether two port pairs interleave is decidable. -/
instance instDecidablePortPairsInterleave
    (firstA secondA firstB secondB : ℕ) :
    Decidable (PortPairsInterleave
      firstA secondA firstB secondB) := by
  unfold PortPairsInterleave
  infer_instance

/-- Reversing the traversal of the first chord preserves whether it
crosses the second chord. -/
theorem portPairsInterleave_swap_first
    (firstA secondA firstB secondB : ℕ) :
    PortPairsInterleave firstA secondA firstB secondB ↔
      PortPairsInterleave secondA firstA firstB secondB := by
  simp [PortPairsInterleave, min_comm, max_comm]

/-- The transverse-crossing test at one actual vertex, computed from
the two matched ordered-port pairs. -/
def FixedPortPairing.CrossesAt
    {code : ShapeCode} (pairing : FixedPortPairing code)
    (vertex : Fin code.vertexCount)
    (first second : Fin (code.arity vertex)) : Prop :=
  PortPairsInterleave first.val (pairing.mate vertex first).val
    second.val (pairing.mate vertex second).val

/-- Whether two curve passes cross at a vertex is decidable. -/
instance instDecidableCrossesAt
    {code : ShapeCode} (pairing : FixedPortPairing code)
    (vertex : Fin code.vertexCount)
    (first second : Fin (code.arity vertex)) :
    Decidable (pairing.CrossesAt vertex first second) := by
  unfold FixedPortPairing.CrossesAt
  infer_instance

end SymPlGH.Source
