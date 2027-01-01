module

public import SymPlGH.Complexity.Structured.PhysicalMonomialBudget
public import SymPlGH.Complexity.Structured.UnaryRange

/-!
# Source-paid ellipsoid clock

A fixed monomial in the complete framed source size is printed in
unary and reinterpreted as a physical list of unit clock ticks. The
printer is parametric in the source encoding so a later enlarged
initial ellipsoid can use the same machine with a larger certified
clock threshold.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH

/-- A source budget assembled by four unary squarings after a
small physical monomial budget. The fixed coefficient is printed
from the constant two, so the machine never needs a large literal
unary constant. -/
noncomputable def rationalNormalizedEllipsoidClockCountProgram
    {α : Type} (encoding : BitEncoding α) :
    Program α ℕ encoding unaryNatBitEncoding := by
  let base := physicalMonomialBudget encoding 2 4
  let square := mulUnary.comp (base.fanout base)
  let fourth := mulUnary.comp (square.fanout square)
  let eighth := mulUnary.comp (fourth.fanout fourth)
  exact mulUnary.comp (eighth.fanout eighth)

/-- The count program computes `2 ^ 16 (s + 1) ^ 64` in unary. -/
@[simp] theorem rationalNormalizedEllipsoidClockCountProgram_run
    {α : Type} (encoding : BitEncoding α)
    (source : α) :
    (rationalNormalizedEllipsoidClockCountProgram encoding).run
        source =
      (2 ^ 16) * (encoding.size source + 1) ^ 64 := by
  simp only [rationalNormalizedEllipsoidClockCountProgram,
    Program.comp_run, Program.fanout_run,
    mulUnary_run, physicalMonomialBudget_run]
  ring

/-- Print a fixed polynomial number of clock markers from any
canonical encoded source. -/
noncomputable def rationalNormalizedEllipsoidClockProgram
    {α : Type} (encoding : BitEncoding α) :
    Program α (List Unit) encoding
      (listBitEncoding unitBitEncoding) :=
  unaryMarkers.comp
    (rationalNormalizedEllipsoidClockCountProgram encoding)

/-- The clock program prints `2 ^ 16 (s + 1) ^ 64` unit ticks. -/
@[simp] theorem rationalNormalizedEllipsoidClockProgram_run
    {α : Type} (encoding : BitEncoding α)
    (source : α) :
    (rationalNormalizedEllipsoidClockProgram encoding).run
        source =
      List.replicate
        ((2 ^ 16) * (encoding.size source + 1) ^ 64)
        () := by
  change unaryMarkers.run
    ((rationalNormalizedEllipsoidClockCountProgram
      encoding).run source) = _
  have hmarkers (count : ℕ) :
      unaryMarkers.run count =
        List.replicate count () := rfl
  rw [hmarkers]
  rw [rationalNormalizedEllipsoidClockCountProgram_run]

/-- The clock has `2 ^ 16 (s + 1) ^ 64` ticks, where `s` is the encoded size of the source. -/
@[simp] theorem rationalNormalizedEllipsoidClockProgram_length
    {α : Type} (encoding : BitEncoding α)
    (source : α) :
    ((rationalNormalizedEllipsoidClockProgram encoding).run
      source).length =
        (2 ^ 16) * (encoding.size source + 1) ^ 64 := by
  simp

end SymPlGH.Complexity.Structured
