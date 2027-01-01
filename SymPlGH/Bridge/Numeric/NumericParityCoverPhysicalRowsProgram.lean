module

public import SymPlGH.Bridge.Numeric.NumericMapReachabilityQuerySize
public import SymPlGH.Complexity.Structured.FramedListZipDefault
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.FramedListSingleton
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.Natural

/-!
# Costed parity-cover tables from physical successor rows

The input contains three framed numeric rows, one entry per physical flag:
an attachment tag, an edge partner, and an effective local mate. Even
attachment tags denote internal vertices; odd tags denote the boundary.
The machine emits both complete successor rows of the parity double cover.
This module makes no claim that the effective mate row has been generated
from vertex-local mate presentations; that compilation is separate.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev NumericParityCoverPhysicalRowsProgram.N := natBitEncoding
open NumericParityCoverPhysicalRowsProgram
abbrev NumericParityCoverPhysicalRowsProgram.Row := listBitEncoding N
abbrev NumericParityCoverPhysicalRowsProgram.NN := prodBitEncoding N N
abbrev NumericParityCoverPhysicalRowsProgram.RowPair := prodBitEncoding Row Row
abbrev NumericParityCoverPhysicalRowsProgram.Input := prodBitEncoding Row RowPair

/-- Emit the two parity states over a physical successor, preserving
the cover bit. -/
noncomputable def numericParityPreserveBlockProgram :
    Program ℕ (List ℕ) N Row := by
  let twice : Program ℕ ℕ N N :=
    add.comp ((Program.identity N).fanout (Program.identity N))
  let odd : Program ℕ ℕ N N := successor.comp twice
  let pair : Program ℕ (ℕ × ℕ) N NN := twice.fanout odd
  exact (appendFramedList N).comp
    (((singletonFramedList N).parallel
      (singletonFramedList N)).comp pair)

/-- The preserve block keeps the two flags of a port in order. -/
@[simp] theorem numericParityPreserveBlockProgram_run
    (next : ℕ) :
    numericParityPreserveBlockProgram.run next =
      [2 * next, 2 * next + 1] := by
  simp [numericParityPreserveBlockProgram, Nat.two_mul]

/-- Emit the two parity states over a local mate at an internal vertex,
flipping the cover bit. -/
noncomputable def numericParityFlipBlockProgram :
    Program ℕ (List ℕ) N Row := by
  let twice : Program ℕ ℕ N N :=
    add.comp ((Program.identity N).fanout (Program.identity N))
  let odd : Program ℕ ℕ N N := successor.comp twice
  let pair : Program ℕ (ℕ × ℕ) N NN := odd.fanout twice
  exact (appendFramedList N).comp
    (((singletonFramedList N).parallel
      (singletonFramedList N)).comp pair)

/-- The flip block exchanges the two flags of a port. -/
@[simp] theorem numericParityFlipBlockProgram_run
    (next : ℕ) :
    numericParityFlipBlockProgram.run next =
      [2 * next + 1, 2 * next] := by
  simp [numericParityFlipBlockProgram, Nat.two_mul]

/-- A local-mate block flips the bit at an internal vertex and preserves
it at a boundary attachment. -/
noncomputable def numericParityMateBlockProgram :
    Program (ℕ × ℕ) (List ℕ) NN Row := by
  let mate : Program _ _ NN N := projectFirst N N
  let attach : Program _ _ NN N := projectSecond N N
  let boundary : Program _ _ NN boolBitEncoding :=
    parity.comp attach
  let keep : Program _ _ NN Row :=
    numericParityPreserveBlockProgram.comp mate
  let flip : Program _ _ NN Row :=
    numericParityFlipBlockProgram.comp mate
  exact (selectByBool Row).comp
    (boundary.fanout (keep.fanout flip))

/-- The mate block orders the flags of the mate according to the parity of the attachment. -/
@[simp] theorem numericParityMateBlockProgram_run
    (mate attach : ℕ) :
    numericParityMateBlockProgram.run (mate, attach) =
      if attach % 2 = 1 then
        [2 * mate, 2 * mate + 1]
      else [2 * mate + 1, 2 * mate] := by
  simp [numericParityMateBlockProgram]

/-- Total numeric table producer. A short attachment row defaults to
the even tag zero; the equality theorem uses matched row lengths. -/
noncomputable def numericParityCoverPhysicalRowsProgram :
    Program (List ℕ × (List ℕ × List ℕ))
      (List ℕ × List ℕ) Input RowPair := by
  let attach : Program _ _ Input Row := projectFirst Row RowPair
  let edge : Program _ _ Input Row :=
    (projectFirst Row Row).comp (projectSecond Row RowPair)
  let mate : Program _ _ Input Row :=
    (projectSecond Row Row).comp (projectSecond Row RowPair)
  let rotated : Program _ _ Input Row :=
    (flattenFramedList N).comp
      ((mapFramedList numericParityMateBlockProgram).comp
        ((zipFramedListsWithDefault N N 0).comp
          (mate.fanout attach)))
  let paired : Program _ _ Input Row :=
    (flattenFramedList N).comp
      ((mapFramedList numericParityPreserveBlockProgram).comp edge)
  exact rotated.fanout paired

end SymPlGH.Bridge
