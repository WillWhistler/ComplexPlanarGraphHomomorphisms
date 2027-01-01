module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithDensePivotFoldCap
public import SymPlGH.Complexity.Structured.CappedThreadFold

/-!
# Source-paid rectangular dense Smith pivot fold

The complete matrix/coset source prints a unary cap and a physical
schedule of the shorter rectangular dimension. The capped standard
TM2 fold runs the exact ordinary pivot fold on canonical prime-power
inputs and returns a matrix with diagonal support.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

attribute [local irreducible] densePivotStepProgram

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

abbrev N_finiteNetworkCyclicSmithDensePivotFoldProgram := natBitEncoding
abbrev NL_finiteNetworkCyclicSmithDensePivotFoldProgram := listBitEncoding N_finiteNetworkCyclicSmithDensePivotFoldProgram
abbrev Row_finiteNetworkCyclicSmithDensePivotFoldProgram := prodBitEncoding NL_finiteNetworkCyclicSmithDensePivotFoldProgram N_finiteNetworkCyclicSmithDensePivotFoldProgram
abbrev Rows_finiteNetworkCyclicSmithDensePivotFoldProgram := listBitEncoding Row_finiteNetworkCyclicSmithDensePivotFoldProgram
noncomputable abbrev FiniteNetworkCyclicSmithDensePivotFoldProgram.DenseEncoding :=
  prodBitEncoding unaryNatBitEncoding Rows_finiteNetworkCyclicSmithDensePivotFoldProgram
open FiniteNetworkCyclicSmithDensePivotFoldProgram
noncomputable abbrev FiniteNetworkCyclicSmithDensePivotFoldProgram.PairEncoding :=
  prodBitEncoding DenseEncoding cosetEncoding
noncomputable abbrev FiniteNetworkCyclicSmithDensePivotFoldProgram.StateEncoding :=
  prodBitEncoding N_finiteNetworkCyclicSmithDensePivotFoldProgram PairEncoding

/-- The source-paid outer pivot fold. Its capped reset branch makes
the machine total on all encoded inputs. -/
noncomputable def densePivotFoldProgram
    (p exponent : ℕ) :
    Program (DenseSystemWord × CosetWord)
      (ℕ × (DenseSystemWord × CosetWord))
      PairEncoding StateEncoding := by
  let input : Program _ (DenseSystemWord × CosetWord)
      PairEncoding PairEncoding := Program.identity PairEncoding
  let system : Program _ DenseSystemWord
      PairEncoding DenseEncoding :=
    (projectFirst DenseEncoding cosetEncoding).comp input
  let zero : Program _ ℕ PairEncoding N_finiteNetworkCyclicSmithDensePivotFoldProgram :=
    constant PairEncoding N_finiteNetworkCyclicSmithDensePivotFoldProgram 0
  let initial : Program _ (ℕ × (DenseSystemWord × CosetWord))
      PairEncoding StateEncoding := zero.fanout input
  let cap : Program _ ℕ PairEncoding unaryNatBitEncoding :=
    densePivotFoldSourceCapProgram p exponent
  let schedule : Program _ (List ℕ) PairEncoding
      (listBitEncoding N_finiteNetworkCyclicSmithDensePivotFoldProgram) :=
    densePivotScheduleProgram.comp system
  let folded : Program _
      (ℕ × (ℕ × (DenseSystemWord × CosetWord)))
      PairEncoding
      (cappedThreadStateEncoding StateEncoding) :=
    (cappedThreadFold StateEncoding N_finiteNetworkCyclicSmithDensePivotFoldProgram
      (densePivotFoldClientProgram p exponent)
      (0, ((0, []), (0, ([], []))))).comp
        ((cap.fanout initial).fanout schedule)
  exact (projectSecond unaryNatBitEncoding StateEncoding).comp folded

set_option maxRecDepth 2048 in
/-- On canonical prime-power input, the capped outer machine runs
the complete mathematical fold at the physical rectangular bound. -/
theorem densePivotFoldProgram_run
    (p exponent : ℕ)
    (system : DenseSystemWord) (coset : CosetWord)
    (hp : p.Prime) (hexponent : 0 < exponent)
    (hvalid : DenseSystemValid (p ^ exponent) system)
    (hcoset : CosetValid (p ^ exponent) coset)
    (hwidth : coset.1 = system.1) :
    (densePivotFoldProgram p exponent).run (system, coset) =
      densePivotFoldState p exponent
        (min system.1 system.2.length) system coset := by
  have hprefix := densePivotFold_prefix_sourceCap
    p exponent system coset hp hexponent hvalid hcoset hwidth
  have hexact := cappedThreadFold_run_of_prefixBound
    StateEncoding N_finiteNetworkCyclicSmithDensePivotFoldProgram (densePivotFoldClientProgram p exponent)
    (0, ((0, []), (0, ([], []))))
    (0, (system, coset))
    ((densePivotFoldSourceCapProgram p exponent).run
      (system, coset))
    (densePivotScheduleProgram.run system) hprefix
  change ((cappedThreadFold StateEncoding N_finiteNetworkCyclicSmithDensePivotFoldProgram
      (densePivotFoldClientProgram p exponent)
      (0, ((0, []), (0, ([], []))))).run
        (((densePivotFoldSourceCapProgram p exponent).run
          (system, coset), (0, (system, coset))),
          densePivotScheduleProgram.run system)).2 = _
  rw [hexact, densePivotScheduleProgram_run]
  rfl

/-- The paid fold outputs a canonical rectangular diagonal-support
matrix for every valid prime-power source and same-width coset. -/
theorem densePivotFoldProgram_diagonalProfile
    (p exponent : ℕ)
    (system : DenseSystemWord) (coset : CosetWord)
    (hp : p.Prime) (hexponent : 0 < exponent)
    (hvalid : DenseSystemValid (p ^ exponent) system)
    (hcoset : CosetValid (p ^ exponent) coset)
    (hwidth : coset.1 = system.1) :
    let output := ((densePivotFoldProgram p exponent).run
      (system, coset)).2.1
    DenseSystemValid (p ^ exponent) output ∧
      DenseDiagonalProfile output := by
  rw [densePivotFoldProgram_run p exponent system coset hp
    hexponent hvalid hcoset hwidth]
  exact densePivotFoldState_diagonalProfile p exponent system
    coset hp hexponent hvalid hcoset hwidth

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
