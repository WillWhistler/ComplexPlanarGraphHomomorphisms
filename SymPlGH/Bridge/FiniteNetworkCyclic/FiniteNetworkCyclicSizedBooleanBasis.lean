module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSizedBooleanRows
public import SymPlGH.Algorithm.Pfaffian.NumericIncidenceParityAddRowsCorrect
public import SymPlGH.Complexity.Structured.FramedListMap

/-!
# Costed Boolean triangular basis for cyclic systems

The dimension-paid sparse rows are converted to full-width Boolean
parity rows, then inserted into the exact triangular-basis
machine. The output retains the full pivot table, including free
columns, for a later coset printer.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Algorithm.Pfaffian

abbrev B_finiteNetworkCyclicSizedBooleanBasis := boolBitEncoding
abbrev LB_finiteNetworkCyclicSizedBooleanBasis := listBitEncoding B_finiteNetworkCyclicSizedBooleanBasis
abbrev FiniteNetworkCyclicSizedBooleanBasis.Row := prodBitEncoding LB_finiteNetworkCyclicSizedBooleanBasis B_finiteNetworkCyclicSizedBooleanBasis
open FiniteNetworkCyclicSizedBooleanBasis
private abbrev Rows := listBitEncoding Row
abbrev FiniteNetworkCyclicSizedBooleanBasis.OptionalRow := optionBitEncoding Row
abbrev FiniteNetworkCyclicSizedBooleanBasis.Basis := listBitEncoding OptionalRow
abbrev OptionalBasis := optionBitEncoding Basis
abbrev FiniteNetworkCyclicSizedBooleanBasis.N := natBitEncoding
abbrev FiniteNetworkCyclicSizedBooleanBasis.Pair := prodBitEncoding N N
abbrev FiniteNetworkCyclicSizedBooleanBasis.Terms := listBitEncoding Pair
abbrev FiniteNetworkCyclicSizedBooleanBasis.Equation := prodBitEncoding Terms N
abbrev FiniteNetworkCyclicSizedBooleanBasis.Equations := listBitEncoding Equation

/-- Print an empty pivot slot for each unary-paid variable. -/
noncomputable def cyclicSizedInitialBooleanBasisProgram :
    Program SystemWord (Option BoolParityBasis)
      sizedSystemEncoding OptionalBasis := by
  let unaryCount : Program _ ℕ sizedSystemEncoding
      unaryNatBitEncoding :=
    projectFirst unaryNatBitEncoding Equations
  let slots : Program _ BoolParityBasis
      sizedSystemEncoding Basis :=
    (mapFramedList
      (constant unitBitEncoding OptionalRow none)).comp
        (unaryMarkers.comp unaryCount)
  exact (optionSomeProgram Basis).comp slots

/-- The initial basis has one empty slot per variable. -/
@[simp] theorem cyclicSizedInitialBooleanBasisProgram_run
    (system : SystemWord) :
    cyclicSizedInitialBooleanBasisProgram.run system =
      some (List.replicate system.1 none) := by
  simp [cyclicSizedInitialBooleanBasisProgram,
    unaryMarkers]

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
