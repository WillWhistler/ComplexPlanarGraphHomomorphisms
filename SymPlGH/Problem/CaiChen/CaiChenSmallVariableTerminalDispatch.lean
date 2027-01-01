module

public import SymPlGH.Problem.CaiChen.CaiChenSmallVariableEvaluator
public import SymPlGH.Problem.CSPMalTsevPaletteAdapterProgram
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.ProofErasedSubtype

/-!
# One costed terminal for CSP inputs with at most one variable

The public variable count selects the nullary or
unary assignment-weight evaluator. Both branches are programs over
the original fixed language and exact field presentation.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH.Statement
open SymPlGH.Problem.CSP
open SymPlGH.Complexity.Structured

/-- Read the public variable count and run the appropriate
small-input evaluator. The program is total on every checked code;
its exactness contract applies to counts at most one. -/
noncomputable def smallVariablePartitionProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d) :
    Program (CheckedRawCSP L) P.K
      (checkedRawCSPBitEncoding L) P.bitEncoding := by
  let C := checkedRawCSPBitEncoding L
  let R := RawInstance.complexityBitEncoding
  let raw : Program (CheckedRawCSP L) RawInstance C R :=
    Program.eraseSubtype R
      (fun code => code.WellFormed L.toIndexedArityFamily)
  let count : Program (CheckedRawCSP L) ℕ C
      natBitEncoding :=
    (lengthFramedList unitBitEncoding).comp
      (RawInstance.variableMarkersProgram.comp raw)
  let isZero : Program (CheckedRawCSP L) Bool C
      boolBitEncoding :=
    equal.comp (count.fanout
      (constant C natBitEncoding 0))
  let nullary := zeroVariablePartitionProgram P L fallback
  let unary := oneVariablePartitionProgram P L fallback
  exact (selectByBool P.bitEncoding).comp
    (isZero.fanout (nullary.fanout unary))

/-- The small-variable program dispatches on whether there are zero or one variables. -/
@[simp] theorem smallVariablePartitionProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (input : CheckedRawCSP L) :
    (smallVariablePartitionProgram P L fallback).run input =
      if input.val.variableCount = 0 then
        (zeroVariablePartitionProgram P L fallback).run input
      else
        (oneVariablePartitionProgram P L fallback).run input := by
  simp [smallVariablePartitionProgram]
  have hcondition :
      (RawInstance.variableMarkersProgram.comp
        (Program.eraseSubtype
          RawInstance.complexityBitEncoding
          (fun code =>
            code.WellFormed L.toIndexedArityFamily))).run
              input = [] ↔
        input.val.variableCount = 0 := by
    change List.replicate input.val.variableCount () = [] ↔ _
    simp
  exact ite_congr (propext hcondition) (fun _ => rfl)
    (fun _ => rfl)

/-- The one total standard-TM2 program computes the original CSP
partition value on every checked instance with at most one variable. -/
theorem smallVariablePartitionProgram_exact
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (input : CheckedRawCSP L)
    (hsmall : input.val.variableCount ≤ 1) :
    (smallVariablePartitionProgram P L fallback).run input =
      checkedRawCSPPartition L input := by
  rw [smallVariablePartitionProgram_run]
  by_cases hzero : input.val.variableCount = 0
  · simp only [hzero, ↓reduceIte]
    exact zeroVariablePartitionProgram_exact P L fallback
      input hzero
  · have hone : input.val.variableCount = 1 := by omega
    simp only [hzero, ↓reduceIte]
    exact oneVariablePartitionProgram_exact P L fallback
      input hone

end SymPlGH.Problem.CaiChen
