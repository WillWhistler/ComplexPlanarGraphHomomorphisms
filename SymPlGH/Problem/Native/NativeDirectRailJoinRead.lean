module

public import SymPlGH.Problem.Native.NativeDirectRailSeam
public import SymPlGH.Problem.Marked.MarkedBoundarySeamAssembly

/-!
# The numbered result of a native interval join

The direct rail seam and the placed interval join identify
the same shared ports. The incidence chart retains both
the exterior word and the literal concatenated mark rows.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSeamGraph

open PlanarHom.MultiGraph
open PlanarCounting.Statement (toPlanarHomGraph)
open scoped Classical

variable {l r a b c : ℕ} {P : Presentation l r} {R : ResiduePalette P}
    {u : Fin (a+b) → Bool} {v : Fin (c+b) → Bool}
    (G : ResidueBoundaryGadget R u) (H : ResidueBoundaryGadget R v)
    (matched : ∀ j : Fin b, u (Fin.natAdd a j) = v (Fin.natAdd c j))

abbrev NativeDirectRailJoinRead.A := directRailSeam G H matched
open NativeDirectRailJoinRead
abbrev NativeDirectRailJoinRead.O := G.markedSeamOccurrence H matched
abbrev E_nativeDirectRailJoinRead := directRailSeamIncidence G H matched

/-- The retained ports of both pieces in the physical order
of the joined diagram. -/
def directRailSeamExterior : Fin (a+c) ↪ (A G H matched).Vertex :=
  ⟨Sum.inl ∘ Sum.inl,Sum.inl_injective.comp Sum.inl_injective⟩

/-- The actual direct-seam drawing, in the named exterior order. -/
def directRailSeamOrderedDrawing :
    SymPlGH.OrderedPortDrawing (A G H matched).graph (directRailSeamExterior G H matched) :=
  (G.markedSeamDrawing H).transport (E_nativeDirectRailJoinRead G H matched).symm

variable (law : G.MarkedSeamLaw H)

abbrev NativeDirectRailJoinRead.J := G.joinMarkedSeam H matched law

/-- Identify the directed native incidence graph with the actual
placed and numbered join, including each original edge occurrence. -/
def directRailSeamJoinNumbering : IncidenceEquiv (A G H matched).graph
    (toPlanarHomGraph ((J G H matched law).input.graph.val.toGraph
      (Classical.choose (J G H matched law).input.graph.property))) :=
  (E_nativeDirectRailJoinRead G H matched).trans (O G H matched).numbering

/-- A seam vertex numbered as a left vertex of the joined gadget carries the marked seam left rows
    as its left marks. -/
theorem directRailSeam_joinNumbering_leftWord
    (x : (A G H matched).Vertex) {i : Fin (J G H matched law).input.graph.val.leftVertices}
    (read : (directRailSeamJoinNumbering G H matched law).vertex x = .inl i) :
    (J G H matched law).input.leftMarks i =
      G.markedSeamLeftRows H ((E_nativeDirectRailJoinRead G H matched).vertex x) := by
  change (O G H matched).vertexNumber ((E_nativeDirectRailJoinRead G H matched).vertex x) = .inl i at read
  change G.markedSeamLeftRows H ((O G H matched).vertexNumber.symm (.inl i)) = _
  rw [← read,Equiv.symm_apply_apply]

/-- A seam vertex numbered as a right vertex of the joined gadget carries the marked seam right
    rows as its right marks. -/
theorem directRailSeam_joinNumbering_rightWord
    (x : (A G H matched).Vertex) {i : Fin (J G H matched law).input.graph.val.rightVertices}
    (read : (directRailSeamJoinNumbering G H matched law).vertex x = .inr i) :
    (J G H matched law).input.rightMarks i =
      G.markedSeamRightRows H ((E_nativeDirectRailJoinRead G H matched).vertex x) := by
  change (O G H matched).vertexNumber ((E_nativeDirectRailJoinRead G H matched).vertex x) = .inr i at read
  change G.markedSeamRightRows H ((O G H matched).vertexNumber.symm (.inr i)) = _
  rw [← read,Equiv.symm_apply_apply]

end SymPlGH.TwoSorted.NativeSeamGraph
