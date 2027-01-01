module

public import SymPlGH.Diagram.CodeClosedEdgeCutWellFormed
public import SymPlGH.Diagram.CodeFlagColour

/-!
# Alternating flag colours on a closed-edge cut

Cutting an old edge replaces it with two exposed legs. Both new boundary
flags receive the colour opposite their old partners. This retains the
full flag-colour certificate, including the distinction between the
selected endpoint and its mate.
-/

@[expose] public section

namespace SymPlGH.Diagram.ShapeCode

/-- Extend an alternating colouring across a cut edge. -/
def cutEdgeFlagColour (code : ShapeCode)
    (selected : Fin code.flag_count)
    (colour : Fin code.flag_count → Bool) :
    Fin (code.cutEdge selected).flag_count → Bool :=
  Fin.addCases colour
    (fun fresh =>
      if fresh = 0 then !colour selected
      else !colour (code.pairing selected))

/-- The old flags keep their colours. -/
@[simp] theorem cutEdgeFlagColour_old (code : ShapeCode)
    (selected : Fin code.flag_count)
    (colour : Fin code.flag_count → Bool)
    (flag : Fin code.flag_count) :
    cutEdgeFlagColour code selected colour
      (Fin.castAdd 2 flag) = colour flag := by
  simp [cutEdgeFlagColour]

/-- The first fresh flag has the opposite colour of the cut flag. -/
@[simp] theorem cutEdgeFlagColour_fresh_zero (code : ShapeCode)
    (selected : Fin code.flag_count)
    (colour : Fin code.flag_count → Bool) :
    cutEdgeFlagColour code selected colour
      (Fin.natAdd code.flag_count (0 : Fin 2)) =
        !colour selected := by
  simp [cutEdgeFlagColour]

/-- The second fresh flag has the opposite colour of the partner of the cut flag. -/
@[simp] theorem cutEdgeFlagColour_fresh_one (code : ShapeCode)
    (selected : Fin code.flag_count)
    (colour : Fin code.flag_count → Bool) :
    cutEdgeFlagColour code selected colour
      (Fin.natAdd code.flag_count (1 : Fin 2)) =
        !colour (code.pairing selected) := by
  simp [cutEdgeFlagColour]

/-- The colour word on the two new boundary flags is the complement of
the two old endpoint colours, in selected/mate order. -/
theorem cutEdge_boundaryFlagColour
    (code : ShapeCode) (selected : Fin code.flag_count)
    (colour : Fin code.flag_count → Bool)
    (oldBoundaryColour : Fin code.boundaryCount → Bool)
    (hold : code.BoundaryFlagColour colour oldBoundaryColour) :
    (code.cutEdge selected).BoundaryFlagColour
      (cutEdgeFlagColour code selected colour)
      (Fin.addCases oldBoundaryColour
        (fun fresh =>
          if fresh = 0 then !colour selected
          else !colour (code.pairing selected))) := by
  intro boundary
  refine Fin.addCases (fun old => ?_) (fun fresh => ?_) boundary
  · simpa using hold old
  · fin_cases fresh <;> simp

/-- Existing vertex ports retain their colours after cutting an edge. -/
theorem cutEdge_vertexFlagColour
    (code : ShapeCode) (selected : Fin code.flag_count)
    (colour : Fin code.flag_count → Bool)
    (vertexColour : Fin code.vertexCount → Bool)
    (hold : code.VertexFlagColour colour vertexColour) :
    (code.cutEdge selected).VertexFlagColour
      (cutEdgeFlagColour code selected colour) vertexColour := by
  intro vertex port
  change cutEdgeFlagColour code selected colour
    (Fin.castAdd 2 (code.portFlag vertex port)) = vertexColour vertex
  simpa using hold vertex port

/-- Alternation survives the local pairing rewrite, even if an old
endpoint was a boundary flag. -/
theorem cutEdge_alternatingFlagColour
    (code : ShapeCode) (hwell : code.WellFormed)
    (selected : Fin code.flag_count)
    (colour : Fin code.flag_count → Bool)
    (hold : code.AlternatingFlagColour colour) :
    (code.cutEdge selected).AlternatingFlagColour
      (cutEdgeFlagColour code selected colour) := by
  intro flag
  refine Fin.addCases (fun old => ?_) (fun fresh => ?_) flag
  · by_cases hselected : old = selected
    · subst old
      simp [cutEdge, cutEdgePairing, cutEdgeFlagColour]
    · by_cases hmate : old = code.pairing selected
      · subst old
        simp [cutEdge, cutEdgePairing, cutEdgeFlagColour,
          hwell.pairing_fixedPointFree selected]
      · simp [cutEdge, cutEdgePairing, cutEdgeFlagColour,
          hselected, hmate, hold old]
  · fin_cases fresh <;>
      simp [cutEdge, cutEdgePairing, cutEdgeFlagColour]

end SymPlGH.Diagram.ShapeCode
