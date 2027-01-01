module

public import PlanarHom.ArithmeticCircuitPrimitives
public import SymPlGH.Reduction.StructuredFiniteQuery
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.ProductRouting
public import PlanarHom.LocalProgramBridge

/-!
# Polynomial-time evaluation through a structured finite query

The query program prints an ordered finite batch. A supplied target
program is mapped over that batch, and the reduction's recovery
program receives the resulting answer list together with the source
input. All stages are standard bit-machine programs with polynomial
output bounds.
-/

@[expose] public section

namespace SymPlGH.Reduction.Exact
open SymPlGH.Complexity.Structured
open PlanarHom.Complexity

variable {Source Target SourceValue TargetValue : Type}
variable {sourceEncoding : SymPlGH.BitEncoding Source}
variable {targetEncoding : SymPlGH.BitEncoding Target}
variable {sourceValueEncoding : SymPlGH.BitEncoding SourceValue}
variable {targetValueEncoding : SymPlGH.BitEncoding TargetValue}
variable {source : Source → SourceValue}
variable {target : Target → TargetValue}

/-- A concrete polynomial-time target program evaluates the source
through a costed structured finite-query reduction. -/
theorem StructuredFiniteQuery.fp_of_targetProgram
    (R : StructuredFiniteQuery sourceEncoding targetEncoding
      sourceValueEncoding targetValueEncoding source target)
    (targetProgram : Program Target TargetValue
      targetEncoding targetValueEncoding)
    (htarget : ∀ query, targetProgram.run query = target query) :
    FP (BitEncoding.ofLocal sourceEncoding)
      (BitEncoding.ofLocal sourceValueEncoding) source := by
  let answers := (mapFramedList targetProgram).comp R.queryProgram
  let program := R.recoveryProgram.comp
    ((Program.identity sourceEncoding).fanout answers)
  have hrun (input : Source) : program.run input = source input := by
    change R.recoveryProgram.run
      (input, (R.queryProgram.run input).map targetProgram.run) = source input
    rw [R.recoveryProgram_run, R.queryProgram_run]
    have hanswers : (R.queries input).map targetProgram.run =
        (R.queries input).map target := by
      apply List.map_congr_left
      intro query hquery
      exact htarget query
    rw [hanswers]
    exact R.correct input
  exact (FP.ofLocalProgram program).congr hrun

/-- The same transfer accepts a target FP witness in the local bit
encodings and constructs its program before composing. -/
theorem StructuredFiniteQuery.fp_of_targetFP
    (R : StructuredFiniteQuery sourceEncoding targetEncoding
      sourceValueEncoding targetValueEncoding source target)
    (hTarget : FP (BitEncoding.ofLocal targetEncoding)
      (BitEncoding.ofLocal targetValueEncoding) target) :
    FP (BitEncoding.ofLocal sourceEncoding)
      (BitEncoding.ofLocal sourceValueEncoding) source := by
  let targetProgram : Program Target TargetValue
      targetEncoding targetValueEncoding :=
    hTarget.toLocalProgram targetValueEncoding (by intro _; rfl)
  exact R.fp_of_targetProgram targetProgram
    (by intro query; rfl)

end SymPlGH.Reduction.Exact
