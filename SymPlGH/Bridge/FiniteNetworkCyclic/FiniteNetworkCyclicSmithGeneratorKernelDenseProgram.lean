module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithGeneratorKernelDenseSystem
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.UnaryRange
public import SymPlGH.Complexity.Structured.UnaryBoundedConversion

/-!
# Source-paid transposition of a printed generator list

The list of generators pays for the variable dimension and inner
coefficient scans. The printed offset pays for the ambient rows. On a
valid coset, those physical lengths agree with the declared width.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity SymPlGH.Complexity.Structured

abbrev N_finiteNetworkCyclicSmithGeneratorKernelDenseProgram := natBitEncoding
abbrev NL_finiteNetworkCyclicSmithGeneratorKernelDenseProgram := listBitEncoding N_finiteNetworkCyclicSmithGeneratorKernelDenseProgram
abbrev FiniteNetworkCyclicSmithGeneratorKernelDenseProgram.NLL := listBitEncoding NL_finiteNetworkCyclicSmithGeneratorKernelDenseProgram
open FiniteNetworkCyclicSmithGeneratorKernelDenseProgram
abbrev Row_finiteNetworkCyclicSmithGeneratorKernelDenseProgram := prodBitEncoding NL_finiteNetworkCyclicSmithGeneratorKernelDenseProgram N_finiteNetworkCyclicSmithGeneratorKernelDenseProgram
abbrev Rows_finiteNetworkCyclicSmithGeneratorKernelDenseProgram := listBitEncoding Row_finiteNetworkCyclicSmithGeneratorKernelDenseProgram
noncomputable abbrev FiniteNetworkCyclicSmithGeneratorKernelDenseProgram.DenseEncoding :=
  prodBitEncoding unaryNatBitEncoding Rows_finiteNetworkCyclicSmithGeneratorKernelDenseProgram

/-- Read and reduce one generator entry at one ambient coordinate. -/
noncomputable def cosetGeneratorKernelCellProgram
    (modulus : ℕ) :
    Program (ℕ × List ℕ) ℕ (prodBitEncoding N_finiteNetworkCyclicSmithGeneratorKernelDenseProgram NL_finiteNetworkCyclicSmithGeneratorKernelDenseProgram) N_finiteNetworkCyclicSmithGeneratorKernelDenseProgram := by
  let I := prodBitEncoding N_finiteNetworkCyclicSmithGeneratorKernelDenseProgram NL_finiteNetworkCyclicSmithGeneratorKernelDenseProgram
  let entry : Program _ ℕ I N_finiteNetworkCyclicSmithGeneratorKernelDenseProgram :=
    selectFramedListGetD N_finiteNetworkCyclicSmithGeneratorKernelDenseProgram 0
  exact (projectSecond N_finiteNetworkCyclicSmithGeneratorKernelDenseProgram N_finiteNetworkCyclicSmithGeneratorKernelDenseProgram).comp
    (naturalDivMod.comp
      (entry.fanout (constant I N_finiteNetworkCyclicSmithGeneratorKernelDenseProgram modulus)))

/-- The kernel cell program reads a generator coordinate. -/
@[simp] theorem cosetGeneratorKernelCellProgram_run
    (modulus coordinate : ℕ) (generator : List ℕ) :
    (cosetGeneratorKernelCellProgram modulus).run
      (coordinate, generator) =
        generator.getD coordinate 0 % modulus := by
  simp [cosetGeneratorKernelCellProgram]

/-- Read every printed generator at one fixed ambient coordinate. -/
noncomputable def cosetGeneratorKernelRowProgram
    (modulus : ℕ) :
    Program (List (List ℕ) × ℕ) (List ℕ × ℕ)
      (prodBitEncoding NLL N_finiteNetworkCyclicSmithGeneratorKernelDenseProgram) Row_finiteNetworkCyclicSmithGeneratorKernelDenseProgram := by
  let I := prodBitEncoding NLL N_finiteNetworkCyclicSmithGeneratorKernelDenseProgram
  let coefficients : Program _ (List ℕ) I NL_finiteNetworkCyclicSmithGeneratorKernelDenseProgram :=
    (retainedWordRow
      (cosetGeneratorKernelCellProgram modulus)).comp
      (swapProduct NLL N_finiteNetworkCyclicSmithGeneratorKernelDenseProgram)
  exact coefficients.fanout (constant I N_finiteNetworkCyclicSmithGeneratorKernelDenseProgram 0)

/-- The kernel row program lists a coordinate of every generator. -/
@[simp] theorem cosetGeneratorKernelRowProgram_run
    (modulus coordinate : ℕ) (generators : List (List ℕ)) :
    (cosetGeneratorKernelRowProgram modulus).run
      (generators, coordinate) =
        (generators.map (fun generator =>
          generator.getD coordinate 0 % modulus), 0) := by
  simp [cosetGeneratorKernelRowProgram,
    retainedWordRow_run]

/-- A standard-TM2 transposition of the physical printed generator
matrix. The generated dense width is unary and paid by the framed
generator list; the row indices come from the framed offset. -/
noncomputable def cosetGeneratorKernelDenseSystemProgram
    (modulus : ℕ) :
    Program CosetWord DenseSystemWord cosetEncoding
      DenseEncoding := by
  let I := cosetEncoding
  let tail : Program _ (List ℕ × List (List ℕ)) I
      (prodBitEncoding NL_finiteNetworkCyclicSmithGeneratorKernelDenseProgram NLL) :=
    projectSecond N_finiteNetworkCyclicSmithGeneratorKernelDenseProgram (prodBitEncoding NL_finiteNetworkCyclicSmithGeneratorKernelDenseProgram NLL)
  let offset : Program _ (List ℕ) I NL_finiteNetworkCyclicSmithGeneratorKernelDenseProgram :=
    (projectFirst NL_finiteNetworkCyclicSmithGeneratorKernelDenseProgram NLL).comp tail
  let generators : Program _ (List (List ℕ)) I NLL :=
    (projectSecond NL_finiteNetworkCyclicSmithGeneratorKernelDenseProgram NLL).comp tail
  let width : Program _ ℕ I unaryNatBitEncoding :=
    (framedListLengthUnary NL_finiteNetworkCyclicSmithGeneratorKernelDenseProgram).comp generators
  let coordinates : Program _ (List ℕ) I NL_finiteNetworkCyclicSmithGeneratorKernelDenseProgram :=
    unaryRange.comp ((framedListLengthUnary N_finiteNetworkCyclicSmithGeneratorKernelDenseProgram).comp offset)
  let rows : Program _ (List (List ℕ × ℕ)) I Rows_finiteNetworkCyclicSmithGeneratorKernelDenseProgram :=
    (retainedWordRow
      (cosetGeneratorKernelRowProgram modulus)).comp
      (generators.fanout coordinates)
  exact width.fanout rows

/-- The kernel system program writes the homogeneous system of the generators. -/
@[simp] theorem cosetGeneratorKernelDenseSystemProgram_run
    (modulus : ℕ) (coset : CosetWord) :
    (cosetGeneratorKernelDenseSystemProgram modulus).run coset =
      (coset.2.2.length,
        (List.range coset.2.1.length).map fun coordinate =>
          (coset.2.2.map fun generator =>
            generator.getD coordinate 0 % modulus, 0)) := by
  simp [cosetGeneratorKernelDenseSystemProgram,
    retainedWordRow_run]

/-- When the offset pays for the declared ambient width, the physical
transposition is exactly the homogeneous generator-kernel system.
This allows the same composite-modulus word to be read modulo every
prime-power factor without first rewriting its numeric entries. -/
theorem cosetGeneratorKernelDenseSystemProgram_exact
    (modulus : ℕ) (coset : CosetWord)
    (hwidth : coset.2.1.length = coset.1) :
    (cosetGeneratorKernelDenseSystemProgram modulus).run coset =
      cosetGeneratorKernelDenseSystem modulus coset := by
  rw [cosetGeneratorKernelDenseSystemProgram_run]
  rw [hwidth]
  apply Prod.ext
  · rfl
  · apply List.ext_getElem
    · simp [cosetGeneratorKernelDenseSystem]
    · intro index hleft hright
      simp [cosetGeneratorKernelDenseSystem,
        List.getElem_ofFn]
      apply List.ext_getElem
      · simp
      · intro generator hmap hofFn
        simp [List.getElem_ofFn]

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
