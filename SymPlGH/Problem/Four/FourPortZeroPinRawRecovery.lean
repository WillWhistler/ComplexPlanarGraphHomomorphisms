module

public import SymPlGH.Problem.Four.FourPortZeroPinSampleRecovery
public import SymPlGH.Problem.Nonplanar.NonplanarCSPTablewiseScaleProgram
public import SymPlGH.Complexity.Structured.UnaryRange
public import SymPlGH.Statement.FieldPowerProgram
public import PlanarHom.UnaryPolynomialMachines
public import PlanarHom.SourceUnaryRecode

/-!
# Prepare zero-pin recovery directly from the raw CSP word

All controls are emitted from the original variable and scope frames.
The other input row contains the physical nodes and normalized oracle answers.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.SheetSelector

open SymPlGH SymPlGH.Statement SymPlGH.Complexity.Structured SymPlGH.Problem.CSP
open PlanarHom.Boolean (Cube)
open scoped BigOperators Classical

abbrev FourPortZeroPinRawRecovery.RawBits := RawInstance.complexityBitEncoding
open FourPortZeroPinRawRecovery
abbrev FourPortZeroPinRawRecovery.Unary := unaryNatBitEncoding
private abbrev Ticks := listBitEncoding unitBitEncoding

/-- Count the actual scope entries, including multiple uses of one variable. -/
def zeroPinScopeCountProgram : Program RawInstance ℕ RawBits Unary :=
  (framedListLengthUnary natBitEncoding).comp RawInstance.scopeOccurrenceRowProgram

/-- The scope count program reads the scope entry count of a raw instance. -/
@[simp] theorem zeroPinScopeCountProgram_run (input : RawInstance) :
    zeroPinScopeCountProgram.run input = input.scopeEntryCount := by
  simp [zeroPinScopeCountProgram, RawInstance.scopeOccurrenceRow, RawInstance.scopeEntryCount, List.length_flatMap]

def coefficientWordLength : Program RawInstance ℕ RawBits Unary :=
  let counts := addUnary.comp (RawInstance.variableCountUnaryProgram.fanout RawInstance.constraintCountUnaryProgram)
  successorUnary.comp (addUnary.comp (counts.fanout zeroPinScopeCountProgram))

@[simp] theorem coefficientWordLength_run {K : Type} (lang : SymPlGH.Problem.WeightedLanguage K 2)
    (input : RawInstance) (well : input.WellFormed lang.toIndexedArityFamily) :
    coefficientWordLength.run input = zeroPinCoefficientWordLength (input.denoteWeighted lang well) := by
  simp only [coefficientWordLength, Program.comp_run, Program.fanout_run, successorUnary_run, addUnary_run,
    RawInstance.variableCountUnaryProgram_run, RawInstance.constraintCountUnaryProgram_run, zeroPinScopeCountProgram_run,
    zeroPinCoefficientWordLength, ZeroPinPort, Fintype.card_sigma, Fintype.card_fin, raw_zero_pin_port_count lang input well]
  change input.variableCount + input.constraints.length + input.scopeEntryCount + 1 =
    1 + Fintype.card (Fin input.variableCount) + Fintype.card (Fin input.constraints.length) + input.scopeEntryCount
  simp only [Fintype.card_fin]
  omega

variable (P : Presentation 2) {d : ℕ} (basis : Module.Basis (Fin d) ℚ P.K)

def fixedBasePower (base : P.K) (count : Program RawInstance ℕ RawBits Unary) :
    Program RawInstance P.K RawBits P.bitEncoding :=
  P.fieldPowerMarkersProgram.comp ((constant RawBits P.bitEncoding base).fanout (unaryMarkers.comp count))

@[simp] theorem fixedBasePower_run (base : P.K) (count : Program RawInstance ℕ RawBits Unary)
    (input : RawInstance) : (fixedBasePower P base count).run input = base^(count.run input) := by
  simp [fixedBasePower, unaryMarkers]

/-- Each declared variable contributes two and each scope entry contributes
one half to an all-zero Fourier read. -/
def zeroPinCommonScaleProgram : Program RawInstance P.K RawBits P.bitEncoding :=
  let variableScale := fixedBasePower P 2 RawInstance.variableCountUnaryProgram
  let ports := fixedBasePower P (2 : P.K)⁻¹ zeroPinScopeCountProgram
  P.multiplicationProgram.comp (variableScale.fanout ports)

/-- The common zero-pin scale of a raw instance is `2 ^ variableCount * (2⁻¹) ^ scopeEntryCount`. -/
@[simp] theorem zeroPinCommonScaleProgram_run (input : RawInstance) :
    (zeroPinCommonScaleProgram P).run input =
      (2 : P.K)^input.variableCount * ((2 : P.K)⁻¹)^input.scopeEntryCount := by
  simp only [zeroPinCommonScaleProgram, Program.comp_run, Program.fanout_run, P.multiplicationProgram_run,
    fixedBasePower_run, RawInstance.variableCountUnaryProgram_run, zeroPinScopeCountProgram_run]

def zeroPinConstantProgram (F : Cube 4 → P.K) : Program RawInstance P.K RawBits P.bitEncoding :=
  let lang := fourPortDefectSourceRoster P F
  let localSum := fun i : Fin lang.signatureCount => ∑ pins : Fin (lang.arity i) → Fin 2, lang.signature i pins
  let factors := RawInstance.tablewiseScalarProductProgram P lang localSum
  P.multiplicationProgram.comp ((zeroPinCommonScaleProgram P).fanout factors)

@[simp] theorem zeroPinConstantProgram_run (F : Cube 4 → P.K) (input : RawInstance)
    (well : input.WellFormed (fourPortDefectSourceRoster P F).toIndexedArityFamily) :
    (zeroPinConstantProgram P F).run input = zeroPinConstant (input.denoteWeighted (fourPortDefectSourceRoster P F) well) := by
  simp only [zeroPinConstantProgram, Program.comp_run, Program.fanout_run, P.multiplicationProgram_run,
    zeroPinCommonScaleProgram_run,
    RawInstance.tablewiseScalarProductProgram_run _ _ _ _ well, zeroPinConstant,
    raw_zero_pin_port_count (fourPortDefectSourceRoster P F) input well]
  congr 2
  exact congrArg (fun n => (2 : P.K)^n) (Fintype.card_fin input.variableCount).symm

private abbrev SampleBits := prodBitEncoding (listBitEncoding P.bitEncoding) (listBitEncoding P.bitEncoding)

end SymPlGH.SheetSelector
