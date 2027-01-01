module

public import SymPlGH.Problem.CaiChen.CaiChenBaseRowFrameSourceProgram
public import SymPlGH.Problem.CaiChenFixed.CaiChenFixedSplitPhysicalRayTableSource
public import SymPlGH.Problem.CaiChenFixed.CaiChenFixedSplitScalarQuery
public import SymPlGH.Problem.CaiChenSplit.CaiChenSplitLocalSourceBuiltPackets

/-!
# Certified physical source for the suffix-zero split

The public support-frame program and the terminal assignment-weight
scalar provide every field of the physical ray-table source. The
checked input is required to have at least two variables, as the
packet-row printer uses a positive prefix arity.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.CSP

/-- The checked source has at least two variables. -/
def IsBasePacketInput
    {d : ℕ} {K : Type*} [Field K]
    (L : WeightedLanguage K d)
    (input : CheckedRawCSP L) : Prop :=
  2 ≤ input.val.variableCount

/-- Checked sources with at least two variables. -/
abbrev BasePacketInput
    {d : ℕ} {K : Type*} [Field K]
    (L : WeightedLanguage K d) :=
  {input : CheckedRawCSP L // IsBasePacketInput L input}

/-- The bit encoding of base packet inputs. -/
noncomputable abbrev basePacketInputEncoding
    {d : ℕ} {K : Type*} [Field K]
    (L : WeightedLanguage K d) :=
  BitEncoding.restrict (checkedRawCSPBitEncoding L)
    (IsBasePacketInput L)

/-- For a base packet input, the original marginal prefix arity at `0`, plus one, is the variable
    count of the instance. -/
theorem basePacketInput_count
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (input : BasePacketInput L) :
    (originalMarginalPrefixArity P L (input.val, 0) + 1) +
      0 = input.val.val.variableCount := by
  have h := input.property
  dsimp [IsBasePacketInput] at h
  simp only [originalMarginalPrefixArity]
  omega

/-- The prefix arity of a base packet input is positive. -/
theorem basePacketInput_positive
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (input : BasePacketInput L) :
    0 < originalMarginalPrefixArity P L (input.val, 0) := by
  have h := input.property
  dsimp [IsBasePacketInput] at h
  simp only [originalMarginalPrefixArity]
  omega

/-- The standard-TM2 source printer carries only the checked CSP as
runtime input. Its terminal scalar and support tables are fixed. -/
noncomputable def basePhysicalSourceProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (tables : MalTsevPaletteTables L operation)
    (fallback : Fin d) :
    Program (BasePacketInput L)
      (SplitLocalPhysicalSource P L operation
        (terminalMarginalScalarProgram P L fallback))
      (basePacketInputEncoding L)
      (splitLocalPhysicalSourceEncoding P L operation
        (terminalMarginalScalarProgram P L fallback)) := by
  let C := checkedRawCSPBitEncoding L
  let E := basePacketInputEncoding L
  let R := RawInstance.complexityBitEncoding
  let N := natBitEncoding
  let F := physicalTypeSearchSourceEncoding d
  let checked : Program (BasePacketInput L)
      (CheckedRawCSP L) E C :=
    Program.eraseSubtype C (IsBasePacketInput L)
  let raw : Program (BasePacketInput L) RawInstance E R :=
    (Program.eraseSubtype R
      (fun code => code.WellFormed L.toIndexedArityFamily)).comp
        checked
  let base : Program (BasePacketInput L)
      (CheckedRawCSP L × ℕ) E (prodBitEncoding C N) :=
    checked.fanout (constant E N 0)
  let frame : Program (BasePacketInput L)
      (List Unit × List (List (Fin d))) E F :=
    (baseRowFrameSourceProgram L operation tables fallback).comp
      raw
  let source := base.fanout frame
  apply source.certifyOutput
  intro input
  have hcount := basePacketInput_count P L input
  obtain ⟨hlen, hrows, hframe, hpreserves⟩ :=
    baseRowFrameSourceProgram_valid P L operation hmalTsev
      tables fallback input.val hcount
  change IsValidPhysicalRayTableSource P L operation
    (terminalMarginalScalarProgram P L fallback)
      ((input.val, 0),
        (baseRowFrameSourceProgram L operation tables
          fallback).run input.val.val)
  exact ⟨hcount,
    terminalMarginalScalarProgram_exactAt P L fallback
      input.val hcount,
    hpreserves, hlen, hrows, hframe⟩

/-- The base physical source program returns the certified physical source for the suffix-zero
    split. -/
@[simp] theorem basePhysicalSourceProgram_run_val
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (tables : MalTsevPaletteTables L operation)
    (fallback : Fin d)
    (input : BasePacketInput L) :
    ((basePhysicalSourceProgram P L operation hmalTsev
      tables fallback).run input).val =
      ((input.val, 0),
        (baseRowFrameSourceProgram L operation tables
          fallback).run input.val.val) := by
  rfl

end SymPlGH.Problem.CaiChen
