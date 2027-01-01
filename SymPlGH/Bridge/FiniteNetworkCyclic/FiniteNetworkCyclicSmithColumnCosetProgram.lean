module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithColumnCosetWordProgram
public import SymPlGH.Complexity.Structured.RetainedWordRow

/-!
# Source-paid inverse column shear on printed cyclic cosets

The offset and generator rows supply every output coordinate frame.
The binary dimension field is retained, so malformed words cannot
force a dimension-sized output from a short input.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity SymPlGH.Complexity.Structured

abbrev FiniteNetworkCyclicSmithColumnCosetProgram.N := natBitEncoding
open FiniteNetworkCyclicSmithColumnCosetProgram
abbrev FiniteNetworkCyclicSmithColumnCosetProgram.NL := listBitEncoding N
abbrev FiniteNetworkCyclicSmithColumnCosetProgram.NLL := listBitEncoding NL
abbrev FiniteNetworkCyclicSmithColumnCosetProgram.Control := prodBitEncoding (prodBitEncoding N N) N
noncomputable abbrev FiniteNetworkCyclicSmithColumnCosetProgram.Input :=
  prodBitEncoding Control cosetEncoding

/-- Apply the inverse shear to every existing printed row, leaving
the dimension and number of generators unchanged. -/
def columnBackwardFramedCoset
    (modulus scalar source target : ℕ)
    (coset : CosetWord) : CosetWord :=
  (coset.1,
    (columnBackwardFramedWord modulus scalar source target coset.2.1,
      coset.2.2.map
        (columnBackwardFramedWord modulus scalar source target)))

/-- Transporting a coset back along a column operation keeps the offset length. -/
@[simp] theorem columnBackwardFramedCoset_offset_length
    (modulus scalar source target : ℕ)
    (coset : CosetWord) :
    (columnBackwardFramedCoset modulus scalar source target coset).2.1.length =
      coset.2.1.length := by
  simp [columnBackwardFramedCoset]

/-- Transporting a coset back along a column operation keeps the number of generators. -/
@[simp] theorem columnBackwardFramedCoset_generator_count
    (modulus scalar source target : ℕ)
    (coset : CosetWord) :
    (columnBackwardFramedCoset modulus scalar source target coset).2.2.length =
      coset.2.2.length := by
  simp [columnBackwardFramedCoset]

/-- A standard TM2 maps the word printer over the offset and each
generator frame. All three operation controls are binary source fields. -/
noncomputable def cyclicColumnBackwardCosetProgram
    (modulus : ℕ) :
    Program (((ℕ × ℕ) × ℕ) × CosetWord) CosetWord
      Input cosetEncoding := by
  let control : Program _ ((ℕ × ℕ) × ℕ) Input Control :=
    projectFirst Control cosetEncoding
  let coset : Program _ CosetWord Input cosetEncoding :=
    projectSecond Control cosetEncoding
  let dimension : Program _ ℕ Input N :=
    (projectFirst N (prodBitEncoding NL NLL)).comp coset
  let pair : Program _ (List ℕ × List (List ℕ)) Input
      (prodBitEncoding NL NLL) :=
    (projectSecond N (prodBitEncoding NL NLL)).comp coset
  let offset : Program _ (List ℕ) Input NL :=
    (projectFirst NL NLL).comp pair
  let generators : Program _ (List (List ℕ)) Input NLL :=
    (projectSecond NL NLL).comp pair
  let changedOffset : Program _ (List ℕ) Input NL :=
    (cyclicColumnBackwardFramedWordProgram modulus).comp
      (control.fanout offset)
  let changedGenerators : Program _ (List (List ℕ)) Input NLL :=
    (retainedWordRow
      (cyclicColumnBackwardFramedWordProgram modulus)).comp
        (control.fanout generators)
  exact dimension.fanout
    (changedOffset.fanout changedGenerators)

/-- The backward column coset program transports a coset back along a column operation. -/
@[simp] theorem cyclicColumnBackwardCosetProgram_run
    (modulus scalar source target : ℕ)
    (coset : CosetWord) :
    (cyclicColumnBackwardCosetProgram modulus).run
      (((scalar, source), target), coset) =
        columnBackwardFramedCoset modulus scalar source target coset := by
  simp [cyclicColumnBackwardCosetProgram,
    columnBackwardFramedCoset]

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
