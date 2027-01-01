module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithKernelCount
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicDiagonalCosetWord
public import SymPlGH.Complexity.Structured.FramedListEnumerate

/-!
# Counting the kernel of a physically diagonal printed coset

The public Smith coset format is a list of generator vectors, with no
diagonal guarantee. This module reads the same-index entries using a
standard-TM2 framed-list program. For a coset printed by the diagonal
scalar solver, those entries give its actual generator-kernel count.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open scoped Classical BigOperators

abbrev FiniteNetworkCyclicSmithPrintedDiagonalCount.N := natBitEncoding
open FiniteNetworkCyclicSmithPrintedDiagonalCount
abbrev FiniteNetworkCyclicSmithPrintedDiagonalCount.LN := listBitEncoding N
abbrev FiniteNetworkCyclicSmithPrintedDiagonalCount.LLN := listBitEncoding LN

/-- Read row `i` at column `i` for every physically framed generator
row. The index comes from the frame position, not a claimed length. -/
noncomputable def cosetGeneratorDiagonalProgram :
    Program CosetWord (List ℕ) cosetEncoding LN := by
  let tail : Program _ (List ℕ × List (List ℕ)) cosetEncoding
      (prodBitEncoding LN LLN) :=
    projectSecond N (prodBitEncoding LN LLN)
  let generators : Program _ (List (List ℕ)) cosetEncoding LLN :=
    (projectSecond LN LLN).comp tail
  exact (mapFramedList (selectFramedListGetD N 0)).comp
    ((enumerateFramedList LN).comp generators)

/-- The diagonal program reads the diagonal entries of the generators. -/
@[simp] theorem cosetGeneratorDiagonalProgram_run
    (coset : CosetWord) :
    cosetGeneratorDiagonalProgram.run coset =
      coset.2.2.mapIdx fun index row =>
        row[index]?.getD 0 := by
  simp [cosetGeneratorDiagonalProgram, List.mapIdx_eq_ofFn]
  funext index
  simp

/-- The concrete scalar-solver coset has precisely its printed
generator scalar on each same-index diagonal entry. -/
@[simp] theorem cosetGeneratorDiagonalProgram_diagonalCosetWord
    (modulus count : ℕ)
    (offsets generators : Fin count → Fin modulus) :
    cosetGeneratorDiagonalProgram.run
        (diagonalCosetWord modulus count offsets generators) =
      List.ofFn fun i : Fin count => (generators i).val := by
  simp [cosetGeneratorDiagonalProgram_run,
    diagonalCosetWord, diagonalGeneratorWord,
    List.mapIdx_eq_ofFn]

/-- The complete source-paid count program for a printed coset.
Its exactness is asserted only when the same-index row is a checked
diagonal factorization of the printed generator homomorphism. -/
noncomputable def cosetPrintedDiagonalKernelCountProgram
    (modulus : ℕ) [NeZero modulus] :
    Program CosetWord ℕ cosetEncoding N :=
  cosetKernelCountFromDiagonalProgram modulus
    cosetGeneratorDiagonalProgram

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
