module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWBinaryMatrixPowers
public import SymPlGH.Bridge.Challenge.ChallengeValueMachine
public import SymPlGH.Statement.FieldNaturalCastProgram
public import SymPlGH.Statement.FieldPowerProgram
public import SymPlGH.Complexity.Structured.UnaryBoundedSubtraction
public import SymPlGH.Complexity.Structured.UnaryConversion

/-!
# Paid coefficients for binary transition powers

The input exponent is unary. Each scalar power uses the field's
costed product fold. Equal characteristic roots use the
confluent formula, so the machine handles all binary matrices.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Complexity SymPlGH.Complexity.Structured

noncomputable section

variable {d : ℕ}

def unaryScalarPowerProgram (P : Presentation d) (base : P.K) :
    Program ℕ P.K unaryNatBitEncoding (valueBitEncoding P) :=
  (presentation_value_encoding_adapters P).toStatementProgram.comp
    (P.fieldPowerMarkersProgram.comp
      ((constant unaryNatBitEncoding P.bitEncoding base).fanout unaryMarkers))

private theorem unaryScalarPowerProgram_run (P : Presentation d) (base : P.K) (n : ℕ) :
    (unaryScalarPowerProgram P base).run n = base ^ n := by
  simp [unaryScalarPowerProgram, unaryMarkers, ValueEncodingAdapters.toStatementProgram]

def binaryPowerCoefficientProgram (P : Presentation d) (α β : P.K) :
    Program ℕ P.K unaryNatBitEncoding (valueBitEncoding P) := by
  classical
  by_cases equal : α = β
  · let previous := boundedUnarySubtract.comp
      ((constant unaryNatBitEncoding natBitEncoding 1).fanout (Program.identity unaryNatBitEncoding))
    let cast := (presentation_value_encoding_adapters P).toStatementProgram.comp
      (P.naturalCastProgram.comp unaryToBinary)
    exact (bitizedFieldMultiplicationProgram P).comp
      (cast.fanout ((unaryScalarPowerProgram P β).comp previous))
  · let numerator := (bitizedFieldSubtractionProgram P).comp
      ((unaryScalarPowerProgram P α).fanout (unaryScalarPowerProgram P β))
    exact (bitizedFieldDivisionProgram P).comp
      (numerator.fanout (constant unaryNatBitEncoding (valueBitEncoding P) (α - β)))

private theorem binaryPowerCoefficientProgram_run (P : Presentation d) (α β : P.K) (n : ℕ) :
    (binaryPowerCoefficientProgram P α β).run n = binaryMatrixPowerCoefficient α β n := by
  classical
  by_cases equal : α = β
  · simp [binaryPowerCoefficientProgram, binaryMatrixPowerCoefficient, equal, unaryScalarPowerProgram_run,
      ValueEncodingAdapters.toStatementProgram]
  · simp [binaryPowerCoefficientProgram, binaryMatrixPowerCoefficient, equal, unaryScalarPowerProgram_run]

/-- Evaluate a fixed linear combination of the two scalar coefficients
of a binary transition power in exact polynomial time. -/
def binaryPowerScalarsLinearProgram (P : Presentation d) (α β first second : P.K) :
    Program ℕ P.K unaryNatBitEncoding (valueBitEncoding P) := by
  let V := valueBitEncoding P
  let scale (coefficient : P.K) (power : Program ℕ P.K unaryNatBitEncoding V) :=
    (bitizedFieldMultiplicationProgram P).comp
      (power.fanout (constant unaryNatBitEncoding V coefficient))
  exact (bitizedFieldAdditionProgram P).comp
    ((scale first (unaryScalarPowerProgram P β)).fanout
      (scale second (binaryPowerCoefficientProgram P α β)))

/-- The binary power scalar program at `n` returns `β ^ n * first + binaryMatrixPowerCoefficient α
    β n * second`. -/
theorem binaryPowerScalarsLinearProgram_run (P : Presentation d) (α β first second : P.K) (n : ℕ) :
    (binaryPowerScalarsLinearProgram P α β first second).run n =
      β ^ n * first + binaryMatrixPowerCoefficient α β n * second := by
  simp [binaryPowerScalarsLinearProgram, unaryScalarPowerProgram_run, binaryPowerCoefficientProgram_run]

end

end SymPlGH.Bridge
