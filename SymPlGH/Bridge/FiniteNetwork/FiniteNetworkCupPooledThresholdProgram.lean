module

public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkReducedDomainsRawFinite
public import SymPlGH.Complexity.Structured.VariableInterpolationArithmetic
public import SymPlGH.Complexity.Structured.RationalFirstNonzeroProgram

/-!
# Source-paid pooled unit-mass test

The printed cup coordinate is pooled by the occurrence count. The
test multiplies that coordinate by the supplied count and checks
equality with one using exact rational arithmetic. At count zero it
always rejects; no division by zero is needed by the machine.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity SymPlGH.Complexity.Structured

/-- The numeric count and canonical rational coordinate are both
present in the source word. -/
noncomputable def finiteNetworkPooledUnitMassProgram :
    Program (ℕ × ℚ) Bool
      (prodBitEncoding natBitEncoding ratBitEncoding)
      boolBitEncoding := by
  let In := prodBitEncoding natBitEncoding ratBitEncoding
  let count : Program _ ℕ In natBitEncoding :=
    projectFirst natBitEncoding ratBitEncoding
  let coordinate : Program _ ℚ In ratBitEncoding :=
    projectSecond natBitEncoding ratBitEncoding
  let countQ : Program _ ℚ In ratBitEncoding :=
    naturalToRational.comp count
  let product : Program _ ℚ In ratBitEncoding :=
    rationalMultiplication.comp (countQ.fanout coordinate)
  let one : Program _ ℚ In ratBitEncoding :=
    constant In ratBitEncoding 1
  let difference : Program _ ℚ In ratBitEncoding :=
    rationalSubtraction.comp (product.fanout one)
  let nonzero : Program _ Bool In boolBitEncoding :=
    rationalNonzeroProgram.comp difference
  exact (ofFiniteDomain boolBitEncoding boolBitEncoding Bool.not).comp
    nonzero

/-- The unit mass program tests whether `count * coordinate = 1`. -/
@[simp] theorem finiteNetworkPooledUnitMassProgram_run
    (count : ℕ) (coordinate : ℚ) :
    finiteNetworkPooledUnitMassProgram.run (count, coordinate) =
      decide ((count : ℚ) * coordinate = 1) := by
  simp [finiteNetworkPooledUnitMassProgram,
    rationalSubtraction_run, sub_eq_zero]

end SymPlGH.Bridge
