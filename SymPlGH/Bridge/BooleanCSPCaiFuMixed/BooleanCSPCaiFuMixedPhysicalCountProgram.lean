module

public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedPhysicalPaidGeometry
public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedSharedBoundPhysicalSource
public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedPhysicalLeftCount
public import SymPlGH.Complexity.Structured.FramedListFilter
public import SymPlGH.Complexity.Structured.UnaryBoundedConversion

/-!
# Source-paid mixed physical row counts

The physical geometry printer needs three unary dimensions: source
variables, ordinary right constraints, and exceptional ternary
occurrences. These are read from the public mixed CSP source and its
framed constraint list; no numeric dimension is expanded from a
binary-only input.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity.Structured

abbrev N_booleanCSPCaiFuMixedPhysicalCountProgram := natBitEncoding
abbrev U_booleanCSPCaiFuMixedPhysicalCountProgram := unaryNatBitEncoding
abbrev B_booleanCSPCaiFuMixedPhysicalCountProgram := boolBitEncoding
abbrev C_booleanCSPCaiFuMixedPhysicalCountProgram := RawConstraint.bitEncoding
private abbrev CL := listBitEncoding C_booleanCSPCaiFuMixedPhysicalCountProgram
abbrev Pair_booleanCSPCaiFuMixedPhysicalCountProgram := prodBitEncoding U_booleanCSPCaiFuMixedPhysicalCountProgram U_booleanCSPCaiFuMixedPhysicalCountProgram
abbrev BooleanCSPCaiFuMixedPhysicalCountProgram.Counts := prodBitEncoding Pair_booleanCSPCaiFuMixedPhysicalCountProgram U_booleanCSPCaiFuMixedPhysicalCountProgram
open BooleanCSPCaiFuMixedPhysicalCountProgram
abbrev BooleanCSPCaiFuMixedPhysicalCountProgram.SourceBits :=
  prodBitEncoding RawInstance.complexityBitEncoding rawCodeBitEncoding

/-- Print variable count and both complementary constraint-filter
counts in unary from one public mixed CSP code. -/
noncomputable def caiFuMixedPhysicalRawCountsProgram
    (P : Presentation 2) :
    Program RawInstance ((ℕ × ℕ) × ℕ)
      RawInstance.complexityBitEncoding Counts := by
  let rows := RawInstance.constraintsFrameProgram
  let label : Program RawConstraint ℕ C_booleanCSPCaiFuMixedPhysicalCountProgram N_booleanCSPCaiFuMixedPhysicalCountProgram :=
    RawConstraint.labelProgram
  let base : Program RawConstraint ℕ C_booleanCSPCaiFuMixedPhysicalCountProgram N_booleanCSPCaiFuMixedPhysicalCountProgram :=
    constant C_booleanCSPCaiFuMixedPhysicalCountProgram N_booleanCSPCaiFuMixedPhysicalCountProgram P.palette.right.length
  let selected : Program RawConstraint Bool C_booleanCSPCaiFuMixedPhysicalCountProgram B_booleanCSPCaiFuMixedPhysicalCountProgram :=
    equal.comp (label.fanout base)
  let ordinary : Program RawConstraint Bool C_booleanCSPCaiFuMixedPhysicalCountProgram B_booleanCSPCaiFuMixedPhysicalCountProgram :=
    (ofFiniteDomain B_booleanCSPCaiFuMixedPhysicalCountProgram B_booleanCSPCaiFuMixedPhysicalCountProgram Bool.not).comp selected
  let selectedCount := (framedListLengthUnary C_booleanCSPCaiFuMixedPhysicalCountProgram).comp
    ((filterFramedList selected).comp rows)
  let ordinaryCount := (framedListLengthUnary C_booleanCSPCaiFuMixedPhysicalCountProgram).comp
    ((filterFramedList ordinary).comp rows)
  exact (RawInstance.variableCountUnaryProgram.fanout
    ordinaryCount).fanout selectedCount

/-- The raw counts program returns the variable count and the number of ordinary constraints. -/
@[simp] theorem caiFuMixedPhysicalRawCountsProgram_run
    (P : Presentation 2) (raw : RawInstance) :
    (caiFuMixedPhysicalRawCountsProgram P).run raw =
      ((raw.variableCount,
        (raw.constraints.filter (fun item : RawConstraint =>
          item.label ≠ P.palette.right.length)).length),
       (raw.constraints.filter (fun item : RawConstraint =>
          item.label = P.palette.right.length)).length) := by
  simp [caiFuMixedPhysicalRawCountsProgram]
  constructor <;> congr 1

/-- Restrict the paid count printer to the full-incidence mixed
source, retaining the same three unary numeric results. -/
noncomputable def caiFuMixedPhysicalCountsProgram
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K) :
    Program
      (FixedLanguageRawPlanarIncidenceSource P
        (caiFuCor76MixedLanguage P table))
      ((ℕ × ℕ) × ℕ)
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P
        (caiFuCor76MixedLanguage P table)) Counts := by
  let raw : Program (RawInstance × RawCode) RawInstance SourceBits
      RawInstance.complexityBitEncoding :=
    projectFirst RawInstance.complexityBitEncoding rawCodeBitEncoding
  exact ((caiFuMixedPhysicalRawCountsProgram P).comp raw).restrictInput
    (predicate := RawPlanarIncidenceValid P
      (caiFuCor76MixedLanguage P table))

/-- The counts program returns the variable count, the ordinary right count and the number of
    constraints of the selected code. -/
@[simp] theorem caiFuMixedPhysicalCountsProgram_run
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76MixedLanguage P table)) :
    (caiFuMixedPhysicalCountsProgram P table).run input =
      ((input.val.1.variableCount,
        caiFuMixedOrdinaryRightCount P input.val.1),
       (caiFuMixedRawSelectedCode P table
         ((caiFuMixedPlanarSourceCheckedProgram P table).run input)
         ).val.constraints.length) := by
  simp [caiFuMixedPhysicalCountsProgram,
    caiFuMixedOrdinaryRightCount,
    caiFuMixedRawSelectedCode_val]

/-- The three source-paid unary numbers are exactly the dimensions
used by the shared-bound actual physical geometry normalization. -/
theorem caiFuMixedPhysicalCountsProgram_sharedSource
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76MixedLanguage P table))
    (gadgetBound : ℕ) :
    let bound := caiFuForwardCopySharedBound
      (P.extend [] [caiFuActualTernarySignature table])
      ((caiFuMixedExtendedSourceCastProgram P table).run input)
      gadgetBound
    let Q := caiFuBoundedCopyPresentation P bound
    let source := caiFuMixedForwardCopySharedPlaneInput P table input
      gadgetBound
    (caiFuMixedPhysicalCountsProgram P table).run input =
      ((source.val.left.length,
        Fintype.card (CanonicalBaseRightIndex Q
          [caiFuActualTernarySignature table] source)),
       foreignVertexCount Q.palette
        (canonicalExtendedHost Q []
          [caiFuActualTernarySignature table] source).code) := by
  dsimp only
  rw [caiFuMixedPhysicalCountsProgram_run,
    caiFuMixedForwardCopyShared_sourceLeftCount,
    caiFuMixedForwardCopyShared_ordinaryCount,
    caiFuMixedForwardCopyShared_selectedCount]

end SymPlGH.Bridge
