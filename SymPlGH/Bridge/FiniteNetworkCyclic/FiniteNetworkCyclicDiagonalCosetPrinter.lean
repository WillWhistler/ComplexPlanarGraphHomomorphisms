module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicDiagonalCosetWord
public import SymPlGH.Complexity.Structured.UnaryRange
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.UnaryConversion
public import SymPlGH.Complexity.Structured.UnaryBoundedConversion
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# Source-paid diagonal coset printer

The input is a framed list of already selected scalar offsets and
kernel generators for one fixed modulus. Its frame pays for all rows
and columns of the printed public coset word.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity SymPlGH.Complexity.Structured

abbrev FiniteNetworkCyclicDiagonalCosetPrinter.N := natBitEncoding
open FiniteNetworkCyclicDiagonalCosetPrinter
abbrev FiniteNetworkCyclicDiagonalCosetPrinter.NL := listBitEncoding N
abbrev FiniteNetworkCyclicDiagonalCosetPrinter.NLL := listBitEncoding NL
abbrev F_finiteNetworkCyclicDiagonalCosetPrinter (modulus : ℕ) := finBitEncoding modulus
abbrev FiniteNetworkCyclicDiagonalCosetPrinter.Pair (modulus : ℕ) :=
  prodBitEncoding (F_finiteNetworkCyclicDiagonalCosetPrinter modulus) (F_finiteNetworkCyclicDiagonalCosetPrinter modulus)
abbrev FiniteNetworkCyclicDiagonalCosetPrinter.Pairs (modulus : ℕ) :=
  listBitEncoding (Pair modulus)
abbrev FiniteNetworkCyclicDiagonalCosetPrinter.Indexed := prodBitEncoding N N

/-- The literal public coset word from a framed table of successful
scalar offset/generator pairs. -/
def diagonalCosetPairsWord
    (modulus : ℕ) (pairs : List (Fin modulus × Fin modulus)) :
    CosetWord :=
  let count := pairs.length
  (count,
    (pairs.map fun pair => pair.1.val,
      List.ofFn fun row : Fin count =>
        (List.range count).map fun column =>
          if row.val = column then pairs[row.val].2.val else 0))

noncomputable def finValueProgram (modulus : ℕ) :
    Program (Fin modulus) ℕ (F_finiteNetworkCyclicDiagonalCosetPrinter modulus) N :=
  ofFiniteDomain (F_finiteNetworkCyclicDiagonalCosetPrinter modulus) N Fin.val

noncomputable def FiniteNetworkCyclicDiagonalCosetPrinter.offsetProgram (modulus : ℕ) :
    Program (Fin modulus × Fin modulus) ℕ (Pair modulus) N :=
  (finValueProgram modulus).comp
    (projectFirst (F_finiteNetworkCyclicDiagonalCosetPrinter modulus) (F_finiteNetworkCyclicDiagonalCosetPrinter modulus))

noncomputable def generatorProgram (modulus : ℕ) :
    Program (Fin modulus × Fin modulus) ℕ (Pair modulus) N :=
  (finValueProgram modulus).comp
    (projectSecond (F_finiteNetworkCyclicDiagonalCosetPrinter modulus) (F_finiteNetworkCyclicDiagonalCosetPrinter modulus))

noncomputable def diagonalGeneratorCellProgram :
    Program ((ℕ × ℕ) × ℕ) ℕ
      (prodBitEncoding Indexed N) N := by
  let indexed : Program _ (ℕ × ℕ)
      (prodBitEncoding Indexed N) Indexed :=
    projectFirst Indexed N
  let column : Program _ ℕ
      (prodBitEncoding Indexed N) N :=
    projectSecond Indexed N
  let row : Program _ ℕ
      (prodBitEncoding Indexed N) N :=
    (projectFirst N N).comp indexed
  let generator : Program _ ℕ
      (prodBitEncoding Indexed N) N :=
    (projectSecond N N).comp indexed
  let matchRow : Program _ Bool
      (prodBitEncoding Indexed N) boolBitEncoding :=
    equal.comp (row.fanout column)
  exact (selectByBool N).comp
    (matchRow.fanout
      (generator.fanout
        (constant (prodBitEncoding Indexed N) N 0)))

@[simp] theorem diagonalGeneratorCellProgram_run
    (row generator column : ℕ) :
    diagonalGeneratorCellProgram.run ((row, generator), column) =
      if row = column then generator else 0 := by
  simp [diagonalGeneratorCellProgram]

/-- Standard TM2 printer from physically framed scalar lookup outputs.
The nested framed rows and fixed-modulus residues give polynomial
output bits with no supplied size cap. -/
noncomputable def diagonalCosetPairsProgram (modulus : ℕ) :
    Program (List (Fin modulus × Fin modulus)) CosetWord
      (Pairs modulus) cosetEncoding := by
  let length : Program _ ℕ (Pairs modulus) N :=
    unaryToBinary.comp (framedListLengthUnary (Pair modulus))
  let indices : Program _ (List ℕ) (Pairs modulus) NL :=
    unaryRange.comp (framedListLengthUnary (Pair modulus))
  let offsets : Program _ (List ℕ) (Pairs modulus) NL :=
    mapFramedList (offsetProgram modulus)
  let generators : Program _ (List ℕ) (Pairs modulus) NL :=
    mapFramedList (generatorProgram modulus)
  let indexed : Program _ (List (ℕ × ℕ))
      (Pairs modulus) (listBitEncoding Indexed) :=
    (enumerateFramedList N).comp generators
  let row : Program (List ℕ × (ℕ × ℕ)) (List ℕ)
      (prodBitEncoding NL Indexed) NL :=
    (retainedWordRow diagonalGeneratorCellProgram).comp
      (swapProduct NL Indexed)
  let rows : Program _ (List (List ℕ))
      (Pairs modulus) NLL :=
    (retainedWordRow row).comp
      (indices.fanout indexed)
  exact length.fanout (offsets.fanout rows)

/-- The diagonal coset program computes the coset of the diagonal pairs. -/
@[simp] theorem diagonalCosetPairsProgram_run
    (modulus : ℕ) (pairs : List (Fin modulus × Fin modulus)) :
    (diagonalCosetPairsProgram modulus).run pairs =
      diagonalCosetPairsWord modulus pairs := by
  simp [diagonalCosetPairsProgram, diagonalCosetPairsWord,
    offsetProgram, generatorProgram, finValueProgram,
    List.mapIdx_eq_ofFn]
  funext row
  simp [diagonalGeneratorCellProgram_run]

/-- On a coordinate-indexed scalar lookup table, the physical printer
emits the same bounded coset word used by the exactness theorem. -/
theorem diagonalCosetPairsWord_ofFn
    (modulus count : ℕ)
    (offsets generators : Fin count → Fin modulus) :
    diagonalCosetPairsWord modulus
        (List.ofFn fun coordinate : Fin count =>
          (offsets coordinate, generators coordinate)) =
      diagonalCosetWord modulus count offsets generators := by
  apply Prod.ext
  · simp [diagonalCosetPairsWord, diagonalCosetWord]
  · apply Prod.ext
    · simp [diagonalCosetPairsWord, diagonalCosetWord,
        List.map_ofFn, Function.comp_def]
    · apply List.ext_getElem
      · simp [diagonalCosetPairsWord, diagonalCosetWord]
      · intro index hleft hright
        apply List.ext_getElem
        · simp [diagonalCosetPairsWord, diagonalCosetWord,
            diagonalGeneratorWord]
        · intro column hcolumnLeft hcolumnRight
          simp [diagonalCosetPairsWord, diagonalCosetWord,
            diagonalGeneratorWord, List.getElem_ofFn,
            List.getElem_map, List.getElem_range,
            Fin.ext_iff]
          by_cases h : index = column <;> simp [h, eq_comm]

/-- Every physically printed pair list yields a canonical bounded
coset word, including the empty list. -/
theorem diagonalCosetPairsWord_valid
    (modulus : ℕ) (hpositive : 0 < modulus)
    (pairs : List (Fin modulus × Fin modulus)) :
    CosetValid modulus (diagonalCosetPairsWord modulus pairs) := by
  let offsets : Fin pairs.length → Fin modulus := fun coordinate =>
    pairs[coordinate.val].1
  let generators : Fin pairs.length → Fin modulus := fun coordinate =>
    pairs[coordinate.val].2
  have hpairs :
      (List.ofFn fun coordinate : Fin pairs.length =>
        (offsets coordinate, generators coordinate)) = pairs := by
    change (List.ofFn fun coordinate : Fin pairs.length =>
      pairs[coordinate.val]) = pairs
    exact List.ofFn_getElem
  rw [← hpairs, diagonalCosetPairsWord_ofFn]
  exact diagonalCosetWord_valid modulus pairs.length hpositive
    offsets generators

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
