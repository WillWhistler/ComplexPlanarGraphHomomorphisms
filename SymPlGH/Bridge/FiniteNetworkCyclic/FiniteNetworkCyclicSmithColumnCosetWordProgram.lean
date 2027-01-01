module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithColumnCosetTransport
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithVariableScaleProgram
public import SymPlGH.Complexity.Structured.FramedListSet
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.NaturalDivision

/-!
# Source-paid inverse column shear on one printed cyclic word

The fixed modulus is compiled into the program. The scalar and both
column indices are binary source fields. The printer updates one
existing framed entry and never creates entries from a declared
dimension; this matters when the surrounding coset word is malformed.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity SymPlGH.Complexity.Structured

abbrev FiniteNetworkCyclicSmithColumnCosetWordProgram.N := natBitEncoding
open FiniteNetworkCyclicSmithColumnCosetWordProgram
abbrev FiniteNetworkCyclicSmithColumnCosetWordProgram.NL := listBitEncoding N
abbrev FiniteNetworkCyclicSmithColumnCosetWordProgram.Control := prodBitEncoding (prodBitEncoding N N) N
abbrev FiniteNetworkCyclicSmithColumnCosetWordProgram.Input := prodBitEncoding Control NL

/-- Update the source entry by the inverse shear, using only physical
entries in the supplied row. An out-of-range source is unchanged. -/
def columnBackwardFramedWord
    (modulus scalar source target : ℕ)
    (word : List ℕ) : List ℕ :=
  word.set source
    ((word[source]?.getD 0 + modulus -
      scalar * (word[target]?.getD 0) % modulus) % modulus)

/-- Transporting a word back along a column operation keeps its length. -/
@[simp] theorem columnBackwardFramedWord_length
    (modulus scalar source target : ℕ)
    (word : List ℕ) :
    (columnBackwardFramedWord modulus scalar source target word).length =
      word.length := by
  simp [columnBackwardFramedWord]

/-- Fixed-modulus subtraction of one source-paid product residue
from one source-paid current coordinate. -/
noncomputable def cyclicColumnBackwardResidueProgram
    (modulus : ℕ) :
    Program (ℕ × (ℕ × ℕ)) ℕ
      (prodBitEncoding N (prodBitEncoding N N)) N := by
  let In := prodBitEncoding N (prodBitEncoding N N)
  let scalar : Program _ ℕ In N :=
    projectFirst N (prodBitEncoding N N)
  let pair : Program _ (ℕ × ℕ) In (prodBitEncoding N N) :=
    projectSecond N (prodBitEncoding N N)
  let current : Program _ ℕ In N :=
    (projectFirst N N).comp pair
  let targetValue : Program _ ℕ In N :=
    (projectSecond N N).comp pair
  let product : Program _ ℕ In N :=
    (cyclicVariableProductResidueProgram modulus).comp
      (scalar.fanout targetValue)
  let plusModulus : Program _ ℕ In N :=
    add.comp (current.fanout (constant In N modulus))
  let difference : Program _ ℕ In N :=
    subtract.comp (plusModulus.fanout product)
  exact (projectSecond N N).comp
    (naturalDivMod.comp
      (difference.fanout (constant In N modulus)))

/-- The backward residue program undoes the column operation on one entry. -/
@[simp] theorem cyclicColumnBackwardResidueProgram_run
    (modulus scalar current targetValue : ℕ) :
    (cyclicColumnBackwardResidueProgram modulus).run
      (scalar, (current, targetValue)) =
        (current + modulus - scalar * targetValue % modulus) % modulus := by
  simp [cyclicColumnBackwardResidueProgram]

/-- Standard source-paid TM2 for an inverse shear on one framed
numeric word. Its output length is the input row length on every word. -/
noncomputable def cyclicColumnBackwardFramedWordProgram
    (modulus : ℕ) :
    Program (((ℕ × ℕ) × ℕ) × List ℕ) (List ℕ)
      Input NL := by
  let control : Program _ ((ℕ × ℕ) × ℕ) Input Control :=
    projectFirst Control NL
  let word : Program _ (List ℕ) Input NL :=
    projectSecond Control NL
  let scalarSource : Program _ (ℕ × ℕ) Input
      (prodBitEncoding N N) :=
    (projectFirst (prodBitEncoding N N) N).comp control
  let scalar : Program _ ℕ Input N :=
    (projectFirst N N).comp scalarSource
  let source : Program _ ℕ Input N :=
    (projectSecond N N).comp scalarSource
  let target : Program _ ℕ Input N :=
    (projectSecond (prodBitEncoding N N) N).comp control
  let current : Program _ ℕ Input N :=
    (selectFramedListGetD N 0).comp (source.fanout word)
  let targetValue : Program _ ℕ Input N :=
    (selectFramedListGetD N 0).comp (target.fanout word)
  let replacement : Program _ ℕ Input N :=
    (cyclicColumnBackwardResidueProgram modulus).comp
      (scalar.fanout (current.fanout targetValue))
  exact (setFramedList N).comp
    ((source.fanout replacement).fanout word)

/-- The backward framed word program transports a word back along a column operation. -/
@[simp] theorem cyclicColumnBackwardFramedWordProgram_run
    (modulus scalar source target : ℕ)
    (word : List ℕ) :
    (cyclicColumnBackwardFramedWordProgram modulus).run
      (((scalar, source), target), word) =
        columnBackwardFramedWord modulus scalar source target word := by
  simp [cyclicColumnBackwardFramedWordProgram,
    columnBackwardFramedWord]

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
