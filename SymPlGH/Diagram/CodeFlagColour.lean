module

public import SymPlGH.Diagram.CodeGlue
public import SymPlGH.Diagram.CodeOperations

@[expose] public section

namespace SymPlGH.Diagram.HalfEdge

universe u

variable {R : Type u} {d : ℕ} {Boundary : Type}
variable [Fintype Boundary] [DecidableEq Boundary]

/-- Rewiring two exposed endpoints of opposite colours retains alternation,
even when either far endpoint is itself an external boundary flag. -/
theorem alternating_rewire
    (diagram : HalfEdge R d Boundary)
    (first second : Boundary) (_hdistinct : first ≠ second)
    (hopen : diagram.pairing (diagram.boundaryFlag first) ≠
      diagram.boundaryFlag second)
    (colour : diagram.Flag → Bool)
    (halt : ∀ flag, colour (diagram.pairing flag) ≠ colour flag)
    (hinterface : colour (diagram.boundaryFlag first) ≠
      colour (diagram.boundaryFlag second))
    (flag : SurvivingFlag diagram first second) :
    colour ((rewire hopen flag).val) ≠ colour flag.val := by
  classical
  have hchain : ∀ a b c e : Bool,
      a ≠ b → b ≠ c → c ≠ e → a ≠ e := by decide
  unfold rewire
  split
  · rename_i hfirst
    have hleft : colour flag.val ≠
        colour (diagram.boundaryFlag first) := by
      simpa only [hfirst] using (halt flag.val).symm
    have hright := halt (diagram.boundaryFlag second)
    exact (hchain _ _ _ _ hleft hinterface hright.symm).symm
  · split
    · rename_i hfirst hsecond
      have hleft : colour flag.val ≠
          colour (diagram.boundaryFlag second) := by
        simpa only [hsecond] using (halt flag.val).symm
      have hright := halt (diagram.boundaryFlag first)
      exact (hchain _ _ _ _ hleft hinterface.symm hright.symm).symm
    · exact halt flag.val

end SymPlGH.Diagram.HalfEdge

/-!
# Colours on all diagram flags

A colour on every flag handles both vertex-to-boundary legs and free
boundary-to-boundary strands. The latter are essential for identity
operators in a bipartite planar gadget category.
-/

namespace SymPlGH.Diagram.ShapeCode

/-- An alternating two-colouring of the endpoints of every edge. -/
def AlternatingFlagColour (code : ShapeCode)
    (colour : Fin code.flag_count → Bool) : Prop :=
  ∀ flag, colour (code.pairing flag) ≠ colour flag

/-- The colour of a vertex is the common colour of all its ports. -/
def VertexFlagColour (code : ShapeCode)
    (colour : Fin code.flag_count → Bool)
    (vertexColour : Fin code.vertexCount → Bool) : Prop :=
  ∀ vertex port, colour (code.portFlag vertex port) = vertexColour vertex

/-- The colour carried by each exposed boundary endpoint. -/
def BoundaryFlagColour (code : ShapeCode)
    (colour : Fin code.flag_count → Bool)
    (boundaryColour : Fin code.boundaryCount → Bool) : Prop :=
  ∀ boundary, colour (code.boundaryFlag boundary) = boundaryColour boundary

/-- Combine flag colours on the two disjoint components. -/
def disjointUnionFlagColour (first second : ShapeCode)
    (firstColour : Fin first.flag_count → Bool)
    (secondColour : Fin second.flag_count → Bool) :
    Fin (first.disjointUnion second).flag_count → Bool :=
  Fin.addCases firstColour secondColour

/-- Combining alternating diagrams leaves every edge within its original
component. -/
theorem AlternatingFlagColour.disjointUnion
    (first second : ShapeCode)
    (firstColour : Fin first.flag_count → Bool)
    (secondColour : Fin second.flag_count → Bool)
    (hfirst : first.AlternatingFlagColour firstColour)
    (hsecond : second.AlternatingFlagColour secondColour) :
    (first.disjointUnion second).AlternatingFlagColour
      (disjointUnionFlagColour first second firstColour secondColour) := by
  intro flag
  refine Fin.addCases (fun old => ?_) (fun old => ?_) flag
  · simpa [disjointUnionFlagColour,
        ShapeCode.disjointUnion_pairing_castAdd] using hfirst old
  · simpa [disjointUnionFlagColour,
        ShapeCode.disjointUnion_pairing_natAdd] using hsecond old

/-- The vertex colours of a disjoint union are the concatenation of the
two vertex-colour tables. -/
theorem VertexFlagColour.disjointUnion
    (first second : ShapeCode)
    (firstColour : Fin first.flag_count → Bool)
    (secondColour : Fin second.flag_count → Bool)
    (first_vertex : Fin first.vertexCount → Bool)
    (second_vertex : Fin second.vertexCount → Bool)
    (hfirst : first.VertexFlagColour firstColour first_vertex)
    (hsecond : second.VertexFlagColour secondColour second_vertex) :
    (first.disjointUnion second).VertexFlagColour
      (disjointUnionFlagColour first second firstColour secondColour)
      (Fin.addCases first_vertex second_vertex) := by
  intro vertex
  refine Fin.addCases (fun old port => ?_) (fun old port => ?_) vertex
  · simpa [disjointUnionFlagColour,
        ShapeCode.disjointUnion_portFlag_castAdd] using
      hfirst old (ShapeCode.leftPort first second old port)
  · simpa [disjointUnionFlagColour,
        ShapeCode.disjointUnion_portFlag_natAdd] using
      hsecond old (ShapeCode.rightPort first second old port)

/-- Boundary colours concatenate in the same order as boundary flags. -/
theorem BoundaryFlagColour.disjointUnion
    (first second : ShapeCode)
    (firstColour : Fin first.flag_count → Bool)
    (secondColour : Fin second.flag_count → Bool)
    (firstBoundary : Fin first.boundaryCount → Bool)
    (secondBoundary : Fin second.boundaryCount → Bool)
    (hfirst : first.BoundaryFlagColour firstColour firstBoundary)
    (hsecond : second.BoundaryFlagColour secondColour secondBoundary) :
    (first.disjointUnion second).BoundaryFlagColour
      (disjointUnionFlagColour first second firstColour secondColour)
      (Fin.addCases firstBoundary secondBoundary) := by
  intro boundary
  refine Fin.addCases (fun old => ?_) (fun old => ?_) boundary
  · simpa [disjointUnionFlagColour,
        ShapeCode.disjointUnion_boundaryFlag_castAdd] using hfirst old
  · simpa [disjointUnionFlagColour,
        ShapeCode.disjointUnion_boundaryFlag_natAdd] using hsecond old

open SymPlGH.Encoding.FinRemoval

/-- Restrict a flag colouring to the flags surviving one boundary glue. -/
def survivingFlagColour
    (code : ShapeCode) (hwell : code.WellFormed)
    (first second : Fin code.boundaryCount) (hdistinct : first ≠ second)
    (colour : Fin code.flag_count → Bool) :
    Fin (code.gluePair hwell first second hdistinct).flag_count → Bool :=
  fun flag => colour
    ((code.survivingFlagEquiv hwell first second hdistinct).symm flag).val

/-- A pair glue preserves an alternating colouring when its selected
boundary endpoints have opposite colours. This covers both the rewiring
and the boundary-to-boundary circle branch. -/
theorem AlternatingFlagColour.gluePair
    (code : ShapeCode) (hwell : code.WellFormed)
    (first second : Fin code.boundaryCount) (hdistinct : first ≠ second)
    (colour : Fin code.flag_count → Bool)
    (halt : code.AlternatingFlagColour colour)
    (hinterface : colour (code.boundaryFlag first) ≠
      colour (code.boundaryFlag second)) :
    (code.gluePair hwell first second hdistinct).AlternatingFlagColour
      (survivingFlagColour code hwell first second hdistinct colour) := by
  intro flag
  change
    colour ((code.survivingFlagEquiv hwell first second hdistinct).symm
      ((code.gluePair hwell first second hdistinct).pairing flag)).val ≠
    colour ((code.survivingFlagEquiv hwell first second hdistinct).symm flag).val
  let old := (code.survivingFlagEquiv hwell first second hdistinct).symm flag
  by_cases hclosed : code.pairing (code.boundaryFlag first) =
      code.boundaryFlag second
  · simpa only [gluePair, dite_eq_left hclosed,
        Equiv.symm_apply_apply] using halt old.val
  · simpa only [gluePair, dite_eq_right hclosed,
        Equiv.symm_apply_apply] using
      HalfEdge.alternating_rewire
        (code.structuralDiagram hwell) first second hdistinct hclosed
        colour halt hinterface old

/-- Vertex-port colours survive a glue unchanged. -/
theorem VertexFlagColour.gluePair
    (code : ShapeCode) (hwell : code.WellFormed)
    (first second : Fin code.boundaryCount) (hdistinct : first ≠ second)
    (colour : Fin code.flag_count → Bool)
    (vertexColour : Fin code.vertexCount → Bool)
    (hvertex : code.VertexFlagColour colour vertexColour) :
    (code.gluePair hwell first second hdistinct).VertexFlagColour
      (survivingFlagColour code hwell first second hdistinct colour)
      vertexColour := by
  intro vertex port
  change colour ((code.survivingFlagEquiv hwell first second hdistinct).symm
    ((code.gluePair hwell first second hdistinct).portFlag vertex port)).val =
    vertexColour vertex
  by_cases hclosed : code.pairing (code.boundaryFlag first) =
      code.boundaryFlag second
  · simp only [dite_eq_left hclosed,
        Equiv.symm_apply_apply]
    change colour (code.portFlag vertex port) = vertexColour vertex
    exact hvertex vertex port
  · simp only [dite_eq_right hclosed,
        Equiv.symm_apply_apply]
    change colour (code.portFlag vertex port) = vertexColour vertex
    exact hvertex vertex port

/-- Each unglued boundary endpoint keeps its old colour. -/
theorem BoundaryFlagColour.gluePair
    (code : ShapeCode) (hwell : code.WellFormed)
    (first second : Fin code.boundaryCount) (hdistinct : first ≠ second)
    (colour : Fin code.flag_count → Bool)
    (boundaryColour : Fin code.boundaryCount → Bool)
    (hboundary : code.BoundaryFlagColour colour boundaryColour) :
    (code.gluePair hwell first second hdistinct).BoundaryFlagColour
      (survivingFlagColour code hwell first second hdistinct colour)
      (fun boundary => boundaryColour
        ((removeTwoEquivOfDistinct first second hdistinct).symm boundary).val) := by
  intro boundary
  change colour ((code.survivingFlagEquiv hwell first second hdistinct).symm
    ((code.gluePair hwell first second hdistinct).boundaryFlag boundary)).val = _
  simp only [Equiv.symm_apply_apply]
  change colour (code.boundaryFlag
    ((removeTwoEquivOfDistinct first second hdistinct).symm boundary).val) = _
  exact hboundary _

end SymPlGH.Diagram.ShapeCode
