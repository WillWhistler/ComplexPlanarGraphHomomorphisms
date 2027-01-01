module

public import SymPlGH.Problem.CaiChen.CaiChenBasePacketStageOne
public import SymPlGH.Problem.CSPMalTsevPaletteAdapterProgram
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.Conditional

/-!
# Total public input for the suffix-zero packet printer

The certified root printer expects at least two variables. One
fixed checked two-variable code makes its input total without
changing any input satisfying that requirement. Its constraints
are empty and serve only as the off-domain selection value.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.CSP

def defaultBasePacketInput
    {d : ℕ} {K : Type*} [Field K]
    (L : WeightedLanguage K d) : BasePacketInput L :=
  ⟨⟨{ variableCount := 2, constraints := [] },
    ⟨by intro item h; cases h⟩⟩,
    by simp [IsBasePacketInput]⟩

/-- A costed totalizer selects the public checked code precisely
when it has at least two variables. The proof of this condition has
zero encoded payload. -/
noncomputable def basePacketInputTotalizerProgram
    {d : ℕ} {K : Type*} [Field K]
    (L : WeightedLanguage K d) :
    Program (CheckedRawCSP L) (BasePacketInput L)
      (checkedRawCSPBitEncoding L)
      (basePacketInputEncoding L) := by
  let C := checkedRawCSPBitEncoding L
  let R := RawInstance.complexityBitEncoding
  let raw : Program (CheckedRawCSP L) RawInstance C R :=
    Program.eraseSubtype R
      (fun code => code.WellFormed L.toIndexedArityFamily)
  let count : Program (CheckedRawCSP L) ℕ C
      natBitEncoding :=
    (lengthFramedList unitBitEncoding).comp
      (RawInstance.variableMarkersProgram.comp raw)
  let atLeastTwo : Program (CheckedRawCSP L) Bool C
      boolBitEncoding :=
    lessThan.comp
      ((constant C natBitEncoding 1).fanout count)
  let selected : Program (CheckedRawCSP L)
      (CheckedRawCSP L) C C :=
    (selectByBool C).comp
      (atLeastTwo.fanout
        ((Program.identity C).fanout
          (constant C C (defaultBasePacketInput L).val)))
  apply selected.certifyOutput
  intro input
  have hcount : count.run input =
      input.val.variableCount := by
    change (List.replicate input.val.variableCount ()).length = _
    simp
  have htest : atLeastTwo.run input =
      decide (1 < input.val.variableCount) := by
    simp [atLeastTwo, hcount]
  change IsBasePacketInput L
    (if atLeastTwo.run input then input
      else (defaultBasePacketInput L).val)
  rw [htest]
  by_cases h : 1 < input.val.variableCount
  · simp [h, IsBasePacketInput]
    omega
  · simp [h, IsBasePacketInput,
      defaultBasePacketInput]

/-- The totalizer keeps inputs with more than one variable and replaces the others by a default. -/
@[simp] theorem basePacketInputTotalizerProgram_run_val
    {d : ℕ} {K : Type*} [Field K]
    (L : WeightedLanguage K d)
    (input : CheckedRawCSP L) :
    ((basePacketInputTotalizerProgram L).run input).val =
      if 1 < input.val.variableCount then input
      else (defaultBasePacketInput L).val := by
  simp [basePacketInputTotalizerProgram,
    Program.comp_run, Program.fanout_run]
  have hcount :
      ((RawInstance.variableMarkersProgram.comp
        (Program.eraseSubtype
          RawInstance.complexityBitEncoding
          (fun code =>
            code.WellFormed L.toIndexedArityFamily))).run
              input).length =
        input.val.variableCount := by
    change (List.replicate input.val.variableCount ()).length = _
    simp
  exact ite_congr
    (congrArg (fun n : ℕ => 1 < n) hcount)
    (fun _ => rfl) (fun _ => rfl)

/-- On its intended input range, the totalizer is literally the
original checked public code. -/
theorem basePacketInputTotalizerProgram_of_two_le
    {d : ℕ} {K : Type*} [Field K]
    (L : WeightedLanguage K d)
    (input : CheckedRawCSP L)
    (hcount : 2 ≤ input.val.variableCount) :
    ((basePacketInputTotalizerProgram L).run input).val =
      input := by
  rw [basePacketInputTotalizerProgram_run_val]
  simp [show 1 < input.val.variableCount by omega]

end SymPlGH.Problem.CaiChen
