module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicCosetWordPairProgram
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.FramedListCartesian

/-!
# Complete source-paid Smith generator-pair indices

The program reads the physically framed generator list in a printed
coset. It enumerates its physical positions and takes their cartesian
square, in left-major order. The pair count is quadratic in the
printed generator count and every index is in range.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev FiniteNetworkCyclicCosetAllPairIndicesProgram.N := natBitEncoding
open FiniteNetworkCyclicCosetAllPairIndicesProgram
abbrev FiniteNetworkCyclicCosetAllPairIndicesProgram.LN := listBitEncoding N
abbrev FiniteNetworkCyclicCosetAllPairIndicesProgram.LLN := listBitEncoding LN
abbrev FiniteNetworkCyclicCosetAllPairIndicesProgram.Pair := prodBitEncoding N N
abbrev FiniteNetworkCyclicCosetAllPairIndicesProgram.LP := listBitEncoding Pair

/-- Zero-based physical positions of a framed generator-word list. -/
noncomputable def generatorWordIndicesProgram :
    Program (List (List ℕ)) (List ℕ) LLN LN :=
  (mapFramedList (projectFirst N LN)).comp
    (enumerateFramedList LN)

/-- The indices program lists the indices of the generators. -/
@[simp] theorem generatorWordIndicesProgram_run
    (generators : List (List ℕ)) :
    generatorWordIndicesProgram.run generators =
      List.range generators.length := by
  simp [generatorWordIndicesProgram, List.mapIdx_eq_ofFn]
  apply List.ext_getElem
  · simp
  · intro index hfirst hsecond
    simp

/-- The complete square of printed generator indices. -/
noncomputable def cosetAllGeneratorPairsProgram :
    Program CosetWord (List (ℕ × ℕ)) cosetEncoding LP := by
  let tail : Program _ (List ℕ × List (List ℕ)) cosetEncoding
      (prodBitEncoding LN LLN) :=
    projectSecond N (prodBitEncoding LN LLN)
  let generators : Program _ (List (List ℕ)) cosetEncoding LLN :=
    (projectSecond LN LLN).comp tail
  let indices := generatorWordIndicesProgram.comp generators
  exact (cartesianFramedList N N).comp
    (indices.fanout indices)

/-- The generator pairs program lists all pairs of generator indices. -/
@[simp] theorem cosetAllGeneratorPairsProgram_run
    (coset : CosetWord) :
    cosetAllGeneratorPairsProgram.run coset =
      (List.range coset.2.2.length).flatMap fun first =>
        (List.range coset.2.2.length).map fun second =>
          (first, second) := by
  simp [cosetAllGeneratorPairsProgram]

/-- A coset with `k` generators has `k ^ 2` generator pairs. -/
@[simp] theorem cosetAllGeneratorPairsProgram_length
    (coset : CosetWord) :
    (cosetAllGeneratorPairsProgram.run coset).length =
      coset.2.2.length ^ 2 := by
  simp [cosetAllGeneratorPairsProgram_run,
    List.length_flatMap, pow_two]

/-- The typed square in the same left-major order as the numeric
machine. -/
def allTypedGeneratorPairs (coset : CosetWord) :
    List (Fin coset.2.2.length × Fin coset.2.2.length) :=
  (List.finRange coset.2.2.length).flatMap fun first =>
    (List.finRange coset.2.2.length).map fun second =>
      (first, second)

/-- The generator pair program lists the numeric indices of all typed generator pairs of the coset. -/
theorem cosetAllGeneratorPairsProgram_eq_typed
    (coset : CosetWord) :
    cosetAllGeneratorPairsProgram.run coset =
      (allTypedGeneratorPairs coset).map fun pair =>
        (pair.1.val, pair.2.val) := by
  rw [cosetAllGeneratorPairsProgram_run]
  simp only [allTypedGeneratorPairs,
    List.map_flatMap, List.map_map,
    Function.comp_def]
  conv_lhs => rw [← List.map_coe_finRange_eq_range]
  rw [List.flatMap_map]
  congr 1
  funext first
  rw [List.map_map]
  rfl

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
