module

public import SymPlGH.Bridge.Gadget.GadgetCircleExtractor
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.FramedListSplitAt

/-!
# Physical marker budget for free-circle recovery

For a canonical input, every final free circle is paid for by one of a
fixed number of markers per original foreign vertex. We expand the
costed foreign-vertex driver by a fixed factor and later take
only the number of markers read from the final binary circle counter.
No binary-to-unary conversion of an unrestricted natural is asserted.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Encoding

/-- Replace each physical unit marker by a fixed block of unit markers. -/
noncomputable def expandUnitMarkersProgram (bound : ℕ) :
    Program (List Unit) (List Unit)
      (listBitEncoding unitBitEncoding)
      (listBitEncoding unitBitEncoding) :=
  (flattenFramedList unitBitEncoding).comp
    (mapFramedList
      (constant unitBitEncoding
        (listBitEncoding unitBitEncoding)
        (List.replicate bound ())))

/-- The expansion program replaces each marker by `bound` markers. -/
@[simp]
theorem expandUnitMarkersProgram_run
    (bound : ℕ) (markers : List Unit) :
    (expandUnitMarkersProgram bound).run markers =
      (markers.map (fun _ => List.replicate bound ())).flatten :=
  rfl

/-- Expanding markers by a bound multiplies their number by the bound. -/
theorem expandUnitMarkersProgram_length
    (bound : ℕ) (markers : List Unit) :
    ((expandUnitMarkersProgram bound).run markers).length =
      bound * markers.length := by
  rw [expandUnitMarkersProgram_run]
  induction markers with
  | nil => simp
  | cons marker rest ih =>
      simp only [List.map_cons, List.flatten_cons,
        List.length_append, List.length_replicate,
        List.length_cons]
      rw [ih]
      rw [Nat.mul_succ]
      omega

/-- Project the exact physical foreign-marker driver from the costed
complete fold input assembler. -/
noncomputable def positiveHostMarkerProgram
    {d : ℕ} (P : Presentation d)
    (newLeft newRight : List (Statement.Signature P.K d)) :
    Program (PositiveClosedPaletteHost P newLeft newRight)
      (List Unit)
      (positiveClosedPaletteHostBitEncoding P newLeft newRight)
      (listBitEncoding unitBitEncoding) :=
  (projectSecond
    (guardedFactorStateBitEncoding P newLeft newRight)
    (listBitEncoding unitBitEncoding)).comp
      (positiveFactorFoldInputProgram P newLeft newRight)

/-- The host marker program lists the foreign markers of the host. -/
@[simp]
theorem positiveHostMarkerProgram_run
    {d : ℕ} (P : Presentation d)
    (newLeft newRight : List (Statement.Signature P.K d))
    (input : PositiveClosedPaletteHost P newLeft newRight) :
    (positiveHostMarkerProgram P newLeft newRight).run input =
      (foreignMarkerProgram P.palette).run input.val.code :=
  rfl

/-- A costed marker budget with exactly `bound` frames per foreign
vertex in the original host. -/
noncomputable def positiveHostCircleBudgetProgram
    {d : ℕ} (P : Presentation d)
    (newLeft newRight : List (Statement.Signature P.K d))
    (bound : ℕ) :
    Program (PositiveClosedPaletteHost P newLeft newRight)
      (List Unit)
      (positiveClosedPaletteHostBitEncoding P newLeft newRight)
      (listBitEncoding unitBitEncoding) :=
  (expandUnitMarkersProgram bound).comp
    (positiveHostMarkerProgram P newLeft newRight)

/-- The circle budget of a positive host has length `bound` times the number of foreign vertices of
    its code. -/
theorem positiveHostCircleBudgetProgram_length
    {d : ℕ} (P : Presentation d)
    (newLeft newRight : List (Statement.Signature P.K d))
    (bound : ℕ)
    (input : PositiveClosedPaletteHost P newLeft newRight) :
    ((positiveHostCircleBudgetProgram
      P newLeft newRight bound).run input).length =
        bound * foreignVertexCount P.palette input.val.code := by
  rw [positiveHostCircleBudgetProgram, Program.comp_run,
    expandUnitMarkersProgram_length,
    positiveHostMarkerProgram_run,
    foreignMarkerProgram_length]

end SymPlGH.Bridge
