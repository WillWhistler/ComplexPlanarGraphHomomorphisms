module

public import SymPlGH.Problem.CaiChen.CaiChenBasePacketTotalStack
public import SymPlGH.Problem.CaiChenSource.CaiChenSourceBuiltPacketProvenance
public import SymPlGH.Problem.CaiChen.CaiChenBuiltSourcePaidSuccessorSource

/-!
# Source-built successor source from a bare checked CSP

The root packet printer has a public checked CSP as its only runtime
input. For at least three variables, its singleton output is a
source-paid, source-built packet at the first nonterminal successor
split. The certificates in the output type are erased by the packet
source encoding.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.CSP

/-- Checked inputs on which the first packet has a nonterminal
successor split. The lower bound is proof-only. -/
abbrev BaseBuiltSuccessorInput {K : Type*} {d : ℕ}
    (L : WeightedLanguage K d) :=
  {input : CheckedRawCSP L // 3 ≤ input.val.variableCount}

/-- The bit encoding of checked CSP inputs of the base successor source. -/
noncomputable abbrev baseBuiltSuccessorInputEncoding {K : Type*}
    {d : ℕ} (L : WeightedLanguage K d) :=
  BitEncoding.restrict (checkedRawCSPBitEncoding L)
    (fun input : CheckedRawCSP L =>
      3 ≤ input.val.variableCount)

section

variable {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (certificate : FiniteTypeStructuralCertificate P L)
    (hfinite : L.FiniteFrameAt (d * d))
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (hcommon : ∀ (n : ℕ)
      (relation : (Fin n → Fin d) → Prop),
      NonplanarPPRelation P L n relation →
        PreservesRelation operation relation)
    (tables : MalTsevPaletteTables L operation)
    (scalarConstant exponent : ℕ)
    (houtput : ∀ query :
      OriginalMarginalRowContext P L × Fin d,
      P.bitEncoding.size
        ((terminalMarginalScalarProgram P L fallback).run
          query) ≤
        scalarConstant *
          ((prodBitEncoding
            (originalMarginalRowContextEncoding P L)
            (finBitEncoding d)).size query + 1) ^ exponent)
    (rayReset : PublicAdaptivePhysicalFullState P L)
    (cacheReset : PhysicalTypeSearchFullState
      (ExactOriginalRaySource P L
        (terminalMarginalScalarProgram P L fallback)) d)
    (classReset : PhysicalTypeSearchFullState
      (NumericSwapSequenceContext
        (ExactOriginalRaySource P L
          (terminalMarginalScalarProgram P L fallback))) d)

include certificate hcommon

/-- The literal root output has both exact source-paid records and
constructor provenance, at the first successor split. -/
theorem basePacketTotalStackProgram_builtSuccessor
    (input : CheckedRawCSP L)
    (hcount : 3 ≤ input.val.variableCount) :
    let stack := (basePacketTotalStackProgram P L hfinite
      fallback operation hmalTsev tables scalarConstant
        exponent houtput rayReset cacheReset classReset).run
          input
    IsSourcePaidOriginalMarginalPacketStack P L fallback
      operation input stack ∧
    IsSourceBuiltPacketStack P L hfinite fallback operation
      hmalTsev input stack ∧
    0 < stack.length ∧
    stack.length + 1 ≤ input.val.variableCount := by
  have hstage := basePacketTotalStackProgram_stage_one P L
    certificate hfinite fallback operation hmalTsev
    hcommon tables scalarConstant exponent houtput
    rayReset cacheReset classReset input (by omega)
  have hbase :
      ((basePacketInputTotalizerProgram L).run input).val =
        input :=
    basePacketInputTotalizerProgram_of_two_le L input (by omega)
  have hbuilt : IsSourceBuiltPacketStack P L hfinite
      fallback operation hmalTsev input
      ((basePacketTotalStackProgram P L hfinite fallback
        operation hmalTsev tables scalarConstant exponent
          houtput rayReset cacheReset classReset).run input) := by
    rw [basePacketTotalStackProgram_run]
    simpa only [hbase] using
      basePacketStackProgram_sourceBuilt P L hfinite
        fallback operation hmalTsev tables scalarConstant
        exponent houtput rayReset cacheReset classReset
          ((basePacketInputTotalizerProgram L).run input)
  exact ⟨hstage.1, hbuilt,
    by rw [hstage.2]; omega,
    by rw [hstage.2]; omega⟩

/-- One fixed standard-TM2 program prints the physical root packet
and carries it as a certified successor source. No packet bytes or
scalar client are supplied with the input. -/
noncomputable def baseBuiltSuccessorSourceProgram :
    Program (BaseBuiltSuccessorInput L)
      (BuiltSourcePaidSuccessorSource P L hfinite fallback
        operation hmalTsev)
      (baseBuiltSuccessorInputEncoding L)
      (builtSourcePaidSuccessorSourceEncoding P L hfinite
        fallback operation hmalTsev) := by
  let C := checkedRawCSPBitEncoding L
  let Stack := originalMarginalPacketStackEncoding P L
  let Input := baseBuiltSuccessorInputEncoding L
  let raw : Program (BaseBuiltSuccessorInput L)
      (CheckedRawCSP L) Input C :=
    Program.eraseSubtype C
      (fun input : CheckedRawCSP L =>
        3 ≤ input.val.variableCount)
  let stack : Program (BaseBuiltSuccessorInput L)
      (OriginalMarginalPacketStack P L) Input Stack :=
    (basePacketTotalStackProgram P L hfinite fallback
      operation hmalTsev tables scalarConstant exponent
      houtput rayReset cacheReset classReset).comp raw
  let pair := raw.fanout stack
  let paid := pair.certifyOutput
    (predicate := fun source : CheckedRawCSP L ×
      OriginalMarginalPacketStack P L =>
        IsSourcePaidOriginalMarginalPacketStack P L fallback
          operation source.1 source.2) (by
      intro input
      exact (basePacketTotalStackProgram_builtSuccessor P L
        certificate hfinite fallback operation hmalTsev
        hcommon tables scalarConstant exponent houtput
        rayReset cacheReset classReset input.val
        input.property).1)
  exact paid.certifyOutput
    (predicate := IsBuiltSourcePaidSuccessorSource P L
      hfinite fallback operation hmalTsev) (by
      intro input
      obtain ⟨_, hbuilt, hpositive, hroom⟩ :=
        basePacketTotalStackProgram_builtSuccessor P L
          certificate hfinite fallback operation hmalTsev
          hcommon tables scalarConstant exponent houtput
          rayReset cacheReset classReset input.val
          input.property
      exact ⟨hbuilt, hpositive, hroom⟩)

/-- The base-built successor source program computes the successor source. -/
@[simp] theorem baseBuiltSuccessorSourceProgram_run_val_val
    (input : BaseBuiltSuccessorInput L) :
    ((baseBuiltSuccessorSourceProgram P L certificate hfinite
      fallback operation hmalTsev hcommon tables
      scalarConstant exponent houtput rayReset cacheReset
      classReset).run input).val.val =
      (input.val,
        (basePacketTotalStackProgram P L hfinite fallback
          operation hmalTsev tables scalarConstant exponent
          houtput rayReset cacheReset classReset).run
            input.val) := by
  rfl

end

end SymPlGH.Problem.CaiChen
