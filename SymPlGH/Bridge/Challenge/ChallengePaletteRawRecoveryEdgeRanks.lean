module

public import SymPlGH.Bridge.Challenge.ChallengePaletteRawRecoverySidePorts
public import SymPlGH.Complexity.Structured.FramedListEnumerate

/-!
# Ranking false-side physical ports

The recovery edge names are ordered by the false-side ports. This module
numbers the supplied false-side frames with a standard TM2 and proves that
the ranks fill the full semantic edge-count range, with no repetitions. The
identification of each rank with `ShapeCode.leftEdgeNumbering` is a further
order-equivalence theorem.
-/

@[expose] public section

namespace SymPlGH.Bridge
open SymPlGH
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Diagram

/-- Attach consecutive zero-based ranks to the false-side physical frames. -/
def numberedFalsePortFrames
    (code : LabelledCode (fun _ => Bool × ℕ)) :
    List (ℕ × (ℕ × (ℕ × ℕ))) :=
  (orderedSidePhysicalPortFrames false code).mapIdx
    fun edge frame => (edge, frame)

/-- The rank assignment from exact raw-backed labelled-code bytes. -/
noncomputable def numberedFalsePortFramesProgram :
    Program (LabelledCode (fun _ => Bool × ℕ))
      (List (ℕ × (ℕ × (ℕ × ℕ))))
      closedLabelledRawBackedBitEncoding
      (listBitEncoding (prodBitEncoding natBitEncoding
        (prodBitEncoding natBitEncoding
          (prodBitEncoding natBitEncoding natBitEncoding)))) :=
  ((enumerateFramedList (prodBitEncoding natBitEncoding
      (prodBitEncoding natBitEncoding natBitEncoding))).comp
    (sidePortFramesCodeProgram false)).transport
      numberedFalsePortFrames
      (fun code => by
        exact enumerateFramedList_run _ _)

/-- The program numbers the left port frames. -/
@[simp] theorem numberedFalsePortFramesProgram_run
    (code : LabelledCode (fun _ => Bool × ℕ)) :
    numberedFalsePortFramesProgram.run code =
      numberedFalsePortFrames code := rfl

/-- Side-frame counts are the arity sums over vertices of that side. -/
theorem orderedSidePhysicalPortFrames_length_sum (side : Bool)
    (code : LabelledCode (fun _ => Bool × ℕ)) :
    (orderedSidePhysicalPortFrames side code).length =
      ∑ vertex : Fin code.shape.vertexCount,
        if labelledVertexSide code vertex = side then
          code.shape.arity vertex else 0 := by
  simp [orderedSidePhysicalPortFrames, sidePhysicalPortFrames_eq_filter,
    orderedPhysicalPortFrames_eq_ofFn, List.filter_flatten,
    List.length_flatten, List.map_ofFn, labelledVertexSide]
  rw [← Fin.sum_ofFn]
  congr 1
  apply List.ofFn_inj.mpr
  funext vertex
  dsimp only [Function.comp_apply]
  let row : List (ℕ × (ℕ × ℕ)) :=
    List.ofFn fun port : Fin (code.shape.arity vertex) =>
      (vertex.val, (port.val, (code.shape.portFlag vertex port).val))
  let tag (frame : ℕ × (ℕ × ℕ)) : Bool :=
    ((if h : frame.1 < code.shape.vertexCount then
        some (code.signatureCode ⟨frame.1, h⟩)
      else none).getD (false, 0)).1
  change (row.filter fun frame => tag frame == side).length =
    if (code.signatureCode vertex).1 = side then
      code.shape.arity vertex else 0
  have hpred : ∀ frame ∈ row,
      (tag frame == side) = ((code.signatureCode vertex).1 == side) := by
    intro frame hframe
    obtain ⟨port, rfl⟩ := List.mem_ofFn.mp hframe
    simp [tag]
  rw [List.filter_congr hpred]
  by_cases hside : (code.signatureCode vertex).1 = side
  · simp [hside, row]
  · simp [hside]

/-- The false-side list has exactly one entry per semantic edge name. -/
theorem orderedFalsePortFrames_length_edgeCount
    (code : LabelledCode (fun _ => Bool × ℕ)) :
    (orderedSidePhysicalPortFrames false code).length =
      code.shape.bipartiteEdgeCount (labelledVertexSide code) := by
  rw [orderedSidePhysicalPortFrames_length_sum]
  simp only [ShapeCode.bipartiteEdgeCount, ShapeCode.SidePort,
    Fintype.card_sigma, Fintype.card_fin]
  rw [← Finset.sum_filter]
  rw [← Finset.sum_subtype_eq_sum_filter
    (s := Finset.univ)
    (p := fun vertex : Fin code.shape.vertexCount =>
      labelledVertexSide code vertex = false)
    (f := code.shape.arity)]
  simp

end SymPlGH.Bridge
