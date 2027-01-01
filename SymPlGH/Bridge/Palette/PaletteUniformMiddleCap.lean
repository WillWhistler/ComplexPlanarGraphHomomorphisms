module

public import SymPlGH.Bridge.Palette.PaletteFlagGadgetBoundaryRemoval
public import SymPlGH.Bridge.Palette.PaletteAlternatingMiddleFold
public import SymPlGH.Bridge.Palette.PaletteBoundaryJuxtaposition
public import SymPlGH.Diagram.OrderedGadgetRectangularVertical

/-!
# A binary cap attached to a homogeneous-shore boundary

The rectangular gluing operation closes two adjacent middle
pairs from the centre outwards and proves planarity and an exact
contraction law. Its standard palette certificate expects opposite
input/output shores, whereas a one-vertex corolla has one shore on all
of its boundary legs. Here a uniform-shore certificate tracks the
same physical gluing when a supplied binary cap has the opposite
boundary shore. The cap is an actual supplied palette diagram.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget

variable {F : Type} [Field F] {d : ℕ}
variable {palette : Palette F d}

/-- The first `outer + interface` legs lie on `side`, while the
second interface block lies on the opposite shore. -/
def uniformMiddleColour (side : Bool) (outer interface : ℕ)
    (port : Fin (outer + interface + interface)) : Bool :=
  if port.val < outer + interface then side else !side

/-- The certificate for a homogeneous host boundary and an actual
opposite-shore interface resource. -/
def PaletteFlagGadget.IsUniformMiddle
    {outer interface : ℕ}
    {gadget : OrderedGadget F d
      (outer + interface + interface)}
    (cert : PaletteFlagGadget palette gadget)
    (side : Bool) : Prop :=
  cert.typedColour = uniformMiddleColour side outer interface

/-- The two middle ports of a uniform certificate have opposite colours. -/
theorem PaletteFlagGadget.uniformMiddle_opposite
    {outer interface : ℕ}
    {gadget : OrderedGadget F d
      (outer + (interface + 1) + (interface + 1))}
    (cert : PaletteFlagGadget palette gadget)
    (side : Bool) (hpattern : cert.IsUniformMiddle side) :
    cert.typedColour (middleLeftIndex outer 0 interface) ≠
      cert.typedColour (middleRightIndex outer 0 interface) := by
  rw [hpattern]
  have hfirst : outer + interface <
      outer + (interface + 1) := by omega
  have hnot : ¬outer + interface + 1 <
      outer + (interface + 1) := by omega
  simp [uniformMiddleColour, middleLeftIndex,
    middleRightIndex, hfirst, hnot]

/-- One actual adjacent closure preserves the homogeneous interface
pattern with one fewer paired port. -/
def PaletteFlagGadget.uniformMiddleStep
    {outer interface : ℕ}
    {gadget : OrderedGadget F d
      (outer + (interface + 1) + (interface + 1))}
    (cert : PaletteFlagGadget palette gadget)
    (side : Bool) (hpattern : cert.IsUniformMiddle side) :
    PaletteFlagGadget palette
      (gadget.middleStep outer 0 interface) := by
  let first := middleLeftIndex outer 0 interface
  let second := middleRightIndex outer 0 interface
  let closed := cert.closePair first second
    (middleLeftIndex_ne_rightIndex outer 0 interface)
    (cert.uniformMiddle_opposite side hpattern)
  exact closed.castPortCount (by omega)

/-- The compressed boundary word after one middle closure is again
homogeneous on the host block and opposite on the remaining cap block. -/
theorem PaletteFlagGadget.uniformMiddleStep_isUniformMiddle
    {outer interface : ℕ}
    {gadget : OrderedGadget F d
      (outer + (interface + 1) + (interface + 1))}
    (cert : PaletteFlagGadget palette gadget)
    (side : Bool) (hpattern : cert.IsUniformMiddle side) :
    (cert.uniformMiddleStep side hpattern).IsUniformMiddle side := by
  funext port
  have hopposite := cert.uniformMiddle_opposite side hpattern
  have hposition : outer + interface + 1 <
      outer + (interface + 1) + (interface + 1) := by omega
  have hcolour := cert.typedColour_closeAdjacent
    (outer + interface) hposition hopposite
    (Fin.cast (show
      outer + interface + interface =
        (outer + (interface + 1) + (interface + 1)) - 2
      by omega) port)
  change (cert.uniformMiddleStep side hpattern).typedColour port =
    uniformMiddleColour side outer interface port
  let closed := cert.closePair
    (middleLeftIndex outer 0 interface)
    (middleRightIndex outer 0 interface)
    (middleLeftIndex_ne_rightIndex outer 0 interface)
    hopposite
  have hcast :
      (cert.uniformMiddleStep side hpattern).typedColour port =
        closed.typedColour (Fin.cast (show
          outer + interface + interface =
            (outer + (interface + 1) + (interface + 1)) - 2
          by omega) port) := by
    change (closed.castPortCount (by omega)).typedColour port = _
    exact congrFun
      (PaletteFlagGadget.typedColour_castPortCount_general
        closed (by omega)) port
  have hclosed : closed.typedColour (Fin.cast (show
      outer + interface + interface =
        (outer + (interface + 1) + (interface + 1)) - 2
      by omega) port) =
      cert.typedColour ⟨if port.val < outer + interface then
        port.val else port.val + 2, by split_ifs <;> omega⟩ := by
    simpa only [closed, middleLeftIndex, middleRightIndex,
      Fin.val_cast] using hcolour
  rw [hcast, hclosed, hpattern]
  simp only [uniformMiddleColour]
  by_cases hbefore : port.val < outer + interface
  · have hold : port.val < outer + (interface + 1) := by omega
    simp [hbefore, hold]
  · have hold : ¬port.val + 2 < outer + (interface + 1) := by omega
    simp [hbefore, hold]

/-- Propagate the homogeneous-shore certificate through all adjacent
middle closures. This follows the same physical `middleFold` as the
ordered gadget, with no standard rectangular-boundary assumption. -/
def PaletteFlagGadget.uniformMiddleFold
    (outer : ℕ) (side : Bool) :
    (interface : ℕ) →
    {gadget : OrderedGadget F d
      (outer + interface + interface)} →
    (cert : PaletteFlagGadget palette gadget) →
    cert.IsUniformMiddle side →
    PaletteFlagGadget palette
      (gadget.middleFold outer 0 interface)
  | 0, _, cert, _ => cert.castPortCount (by omega)
  | interface + 1, _, cert, hpattern =>
      uniformMiddleFold outer side interface
        (cert.uniformMiddleStep side hpattern)
        (cert.uniformMiddleStep_isUniformMiddle side hpattern)

/-- The uniform middle fold has constant colour. -/
theorem PaletteFlagGadget.uniformMiddleFold_typedColour
    (outer interface : ℕ) (side : Bool)
    {gadget : OrderedGadget F d
      (outer + interface + interface)}
    (cert : PaletteFlagGadget palette gadget)
    (hpattern : cert.IsUniformMiddle side) :
    (cert.uniformMiddleFold outer side interface hpattern).typedColour =
      fun _ : Fin (outer + 0) => side := by
  induction interface with
  | zero =>
      funext port
      change (cert.castPortCount (by omega)).typedColour port = side
      rw [PaletteFlagGadget.typedColour_castPortCount_general]
      have hword := congrFun hpattern
        (Fin.cast (show outer + 0 =
          outer + 0 + 0 by omega) port)
      simp [uniformMiddleColour] at hword
      exact hword
  | succ interface ih =>
      change
        ((cert.uniformMiddleStep side hpattern).uniformMiddleFold
          outer side interface
          (cert.uniformMiddleStep_isUniformMiddle side hpattern)).typedColour =
        fun _ : Fin (outer + 0) => side
      exact ih (cert.uniformMiddleStep side hpattern)
        (cert.uniformMiddleStep_isUniformMiddle side hpattern)

namespace PaletteFormalBoundary

/-- Attach an actual binary palette cap to the last two ports of a
homogeneous-shore host. Both cap boundary ports have the opposite
shore; this supplied resource is essential. -/
def attachOppositeBinaryCapLast
    (outer : ℕ) (side : Bool)
    (host : PaletteFormalBoundary palette
      (fun _ : Fin (outer + 2) => side))
    (cap : PaletteFormalBoundary palette
      (fun _ : Fin 2 => !side)) :
    PaletteFormalBoundary palette
      (fun _ : Fin outer => side) := by
  let joined := host.gadget.juxtapose cap.gadget
  let joinedCert := host.cert.juxtapose cap.cert
  have hjoined : joinedCert.typedColour =
      Fin.append (fun _ : Fin (outer + 2) => side)
        (fun _ : Fin 2 => !side) := by
    rw [PaletteFlagGadget.typedColour_juxtapose,
      host.word, cap.word]
  have hpattern : joinedCert.IsUniformMiddle side := by
    funext port
    refine Fin.addCases (fun old => ?_) (fun old => ?_) port
    · rw [hjoined, Fin.append_left]
      simp [uniformMiddleColour]
    · rw [hjoined, Fin.append_right]
      simp [uniformMiddleColour]
  let folded := joined.middleFold outer 0 2
  let foldedCert := joinedCert.uniformMiddleFold outer side 2 hpattern
  refine {
    gadget := folded.castPortCount (by omega)
    planar := ?_
    cert := foldedCert.castPortCount (by omega)
    word := ?_ }
  · apply OrderedGadget.castPortCount_isComponentwiseOuterPlane
    exact OrderedGadget.middleFold_isComponentwiseOuterPlane_all
      outer 0 2 joined
      (OrderedGadget.juxtapose_isComponentwiseOuterPlane
        host.gadget cap.gadget host.planar cap.planar)
  · rw [PaletteFlagGadget.typedColour_castPortCount_general,
      PaletteFlagGadget.uniformMiddleFold_typedColour]
    rfl

/-- Exact evaluation of the actual two-port cap attachment. The
interface assignment on the host is reversed by the planar nesting,
as in the library's rectangular operator convention. -/
theorem sourceValue_attachOppositeBinaryCapLast
    (outer : ℕ) (side : Bool)
    (host : PaletteFormalBoundary palette
      (fun _ : Fin (outer + 2) => side))
    (cap : PaletteFormalBoundary palette
      (fun _ : Fin 2 => !side))
    (assignment : Fin outer → Domain d) :
    (attachOppositeBinaryCapLast outer side host cap).sourceValue
        assignment =
      ∑ middle : Fin 2 → Domain d,
        host.sourceValue
          (rectangularOperatorAssignment outer 2 middle assignment) *
        cap.sourceValue
          (rectangularOperatorAssignment 2 0 Fin.elim0 middle) := by
  have hvalue :=
    OrderedGadget.evaluate_rectangularVerticalCompose_operator
      host.gadget cap.gadget
      (Fin.elim0 : Fin 0 → Domain d) assignment
  have hjoinedCast :
      (host.gadget.juxtapose cap.gadget).castPortCount
        (by omega : (outer + 2) + 2 = outer + 2 + 2 + 0) =
          host.gadget.juxtapose cap.gadget := by
    have heq :
        (by omega : (outer + 2) + 2 = outer + 2 + 2 + 0) =
          (rfl : (outer + 2) + 2 = outer + 2 + 2 + 0) :=
      Subsingleton.elim _ _
    rw [heq]
    rfl
  simp only [OrderedGadget.rectangularVerticalCompose] at hvalue
  rw [hjoinedCast] at hvalue
  have houter :
      rectangularOperatorAssignment outer 0
        (Fin.elim0 : Fin 0 → Domain d) assignment =
      assignment ∘ Fin.cast (show outer + 0 = outer by omega) := by
    funext port
    refine Fin.addCases (fun i => ?_) (fun i => ?_) port
    · change Fin.append assignment
        ((Fin.elim0 : Fin 0 → Domain d) ∘ Fin.revPerm)
          (Fin.castAdd 0 i) =
          assignment (Fin.cast (show outer + 0 = outer by omega)
            (Fin.castAdd 0 i))
      rw [Fin.append_left]
      rfl
    · exact Fin.elim0 i
  rw [houter] at hvalue
  simpa only [PaletteFormalBoundary.sourceValue,
    attachOppositeBinaryCapLast,
    OrderedGadget.evaluate_castPortCount]
    using hvalue

end PaletteFormalBoundary

end SymPlGH.Bridge
