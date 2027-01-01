module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithDenseClearStepInvariant
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithColumnCosetProgramExact

/-!
# Coset transcript for one dense clearing column

The source contains both the complete dense matrix and a framed
coset. The scalar read from the matrix controls both the coefficient
update and the inverse-shear coset writer. Valid cosets are compared
with the old coset through the exact membership theorem.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity SymPlGH.Complexity.Structured

abbrev N_finiteNetworkCyclicSmithDenseClearColumnCosetStep := natBitEncoding
abbrev NL_finiteNetworkCyclicSmithDenseClearColumnCosetStep := listBitEncoding N_finiteNetworkCyclicSmithDenseClearColumnCosetStep
abbrev Row_finiteNetworkCyclicSmithDenseClearColumnCosetStep := prodBitEncoding NL_finiteNetworkCyclicSmithDenseClearColumnCosetStep N_finiteNetworkCyclicSmithDenseClearColumnCosetStep
abbrev Rows_finiteNetworkCyclicSmithDenseClearColumnCosetStep := listBitEncoding Row_finiteNetworkCyclicSmithDenseClearColumnCosetStep
abbrev FiniteNetworkCyclicSmithDenseClearColumnCosetStep.Control := prodBitEncoding N_finiteNetworkCyclicSmithDenseClearColumnCosetStep N_finiteNetworkCyclicSmithDenseClearColumnCosetStep
open FiniteNetworkCyclicSmithDenseClearColumnCosetStep
noncomputable abbrev FiniteNetworkCyclicSmithDenseClearColumnCosetStep.DenseEncoding :=
  prodBitEncoding unaryNatBitEncoding Rows_finiteNetworkCyclicSmithDenseClearColumnCosetStep
noncomputable abbrev FiniteNetworkCyclicSmithDenseClearColumnCosetStep.PairEncoding :=
  prodBitEncoding DenseEncoding cosetEncoding
noncomputable abbrev Input_finiteNetworkCyclicSmithDenseClearColumnCosetStep :=
  prodBitEncoding Control PairEncoding
noncomputable abbrev FiniteNetworkCyclicSmithDenseClearColumnCosetStep.Output :=
  prodBitEncoding N_finiteNetworkCyclicSmithDenseClearColumnCosetStep PairEncoding

/-- A standard TM2 applies the same printed clearing scalar to the
matrix and the matching inverse-shear coset transcript. -/
noncomputable def denseClearColumnCosetStepProgram
    (p exponent : ℕ) :
    Program ((ℕ × ℕ) × (DenseSystemWord × CosetWord))
      (ℕ × (DenseSystemWord × CosetWord)) Input_finiteNetworkCyclicSmithDenseClearColumnCosetStep Output := by
  let control : Program _ (ℕ × ℕ) Input_finiteNetworkCyclicSmithDenseClearColumnCosetStep Control :=
    projectFirst Control PairEncoding
  let pair : Program _ (DenseSystemWord × CosetWord)
      Input_finiteNetworkCyclicSmithDenseClearColumnCosetStep PairEncoding :=
    projectSecond Control PairEncoding
  let system : Program _ DenseSystemWord Input_finiteNetworkCyclicSmithDenseClearColumnCosetStep DenseEncoding :=
    (projectFirst DenseEncoding cosetEncoding).comp pair
  let coset : Program _ CosetWord Input_finiteNetworkCyclicSmithDenseClearColumnCosetStep cosetEncoding :=
    (projectSecond DenseEncoding cosetEncoding).comp pair
  let source : Program _ ℕ Input_finiteNetworkCyclicSmithDenseClearColumnCosetStep N_finiteNetworkCyclicSmithDenseClearColumnCosetStep :=
    (projectFirst N_finiteNetworkCyclicSmithDenseClearColumnCosetStep N_finiteNetworkCyclicSmithDenseClearColumnCosetStep).comp control
  let target : Program _ ℕ Input_finiteNetworkCyclicSmithDenseClearColumnCosetStep N_finiteNetworkCyclicSmithDenseClearColumnCosetStep :=
    (projectSecond N_finiteNetworkCyclicSmithDenseClearColumnCosetStep N_finiteNetworkCyclicSmithDenseClearColumnCosetStep).comp control
  let cleared : Program _ (ℕ × DenseSystemWord) Input_finiteNetworkCyclicSmithDenseClearColumnCosetStep
      (prodBitEncoding N_finiteNetworkCyclicSmithDenseClearColumnCosetStep DenseEncoding) :=
    (denseClearColumnAtProgram p exponent).comp
      (control.fanout system)
  let scalar : Program _ ℕ Input_finiteNetworkCyclicSmithDenseClearColumnCosetStep N_finiteNetworkCyclicSmithDenseClearColumnCosetStep :=
    (projectFirst N_finiteNetworkCyclicSmithDenseClearColumnCosetStep DenseEncoding).comp cleared
  let changedSystem : Program _ DenseSystemWord Input_finiteNetworkCyclicSmithDenseClearColumnCosetStep DenseEncoding :=
    (projectSecond N_finiteNetworkCyclicSmithDenseClearColumnCosetStep DenseEncoding).comp cleared
  let changedCoset : Program _ CosetWord Input_finiteNetworkCyclicSmithDenseClearColumnCosetStep cosetEncoding :=
    (cyclicColumnBackwardCosetProgram (p ^ exponent)).comp
      (((scalar.fanout source).fanout target).fanout coset)
  exact scalar.fanout (changedSystem.fanout changedCoset)

/-- Exact result for a valid dense system and physical source row;
the coset writer itself is total on all framed coset words. -/
theorem denseClearColumnCosetStepProgram_run
    (p exponent source target : ℕ)
    (system : DenseSystemWord) (coset : CosetWord)
    (hvalid : DenseSystemValid (p ^ exponent) system)
    (hrow : source < system.2.length)
    (hsource : source < system.1)
    (htarget : target < system.1) :
    (denseClearColumnCosetStepProgram p exponent).run
        ((source, target), (system, coset)) =
      let cleared := denseClearColumnAt p exponent source target system
      (cleared.1, (cleared.2,
        (cyclicColumnBackwardCosetProgram (p ^ exponent)).run
          (((cleared.1, source), target), coset))) := by
  simp [denseClearColumnCosetStepProgram,
    denseClearColumnAtProgram_run p exponent source target
      system hvalid hrow hsource htarget]

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
