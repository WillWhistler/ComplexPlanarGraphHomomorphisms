module

public import SymPlGH.Problem.CaiChen.CaiChenBaseFixedResets

/-!
# Fixed terminal scalar cap for the first successor table

The terminal marginal scalar is a fixed standard-TM2 program.
Its output-size witness fixes the two coefficients used by the root
packet printer. The first-successor table program then depends only
on the fixed language and its structural resources.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.CSP

/-- The constant of the terminal scalar cap of the first successor table. -/
noncomputable def baseTerminalScalarCapConstant
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d) : ℕ :=
  Classical.choose
    (terminalMarginalScalarProgram P L fallback).outputSize

/-- The exponent of the terminal scalar cap of the first successor table. -/
noncomputable def baseTerminalScalarCapExponent
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d) : ℕ :=
  Classical.choose (Classical.choose_spec
    (terminalMarginalScalarProgram P L fallback).outputSize)

/-- The terminal marginal scalar of the first successor table is bounded in size by its fixed cap. -/
theorem baseTerminalScalarCaps_outputSize
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (query : OriginalMarginalRowContext P L × Fin d) :
    P.bitEncoding.size
      ((terminalMarginalScalarProgram P L fallback).run query) ≤
      baseTerminalScalarCapConstant P L fallback *
        ((prodBitEncoding
          (originalMarginalRowContextEncoding P L)
          (finBitEncoding d)).size query + 1) ^
            baseTerminalScalarCapExponent P L fallback := by
  exact (Classical.choose_spec (Classical.choose_spec
    (terminalMarginalScalarProgram P L fallback).outputSize))
      query

/-- The first-successor table program with fixed cap coefficients,
all capped-fold resets, and the packet default record. -/
noncomputable def baseSuccessorTableProgramFixed
    {d : ℕ} (P : Presentation d)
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
    (tables : MalTsevPaletteTables L operation) :
    Program (BaseBuiltSuccessorInput L)
      (SourcePaidPacketStackSource P L fallback operation ×
        List (List P.K))
      (baseBuiltSuccessorInputEncoding L)
      (prodBitEncoding
        (sourcePaidPacketStackSourceEncoding P L fallback
          operation)
        (listBitEncoding (listBitEncoding P.bitEncoding))) :=
  baseSuccessorTableProgramFixedResets P L certificate hfinite
    fallback operation hmalTsev hcommon tables
    (baseTerminalScalarCapConstant P L fallback)
    (baseTerminalScalarCapExponent P L fallback)
    (baseTerminalScalarCaps_outputSize P L fallback)

/-- The fixed first-successor program prints the complete table
from each checked CSP with at least three variables. -/
theorem baseSuccessorTableProgram_fixed_completeTable
    {d : ℕ} (P : Presentation d)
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
    (input : BaseBuiltSuccessorInput L) :
    IsCompleteRayClassTable P
      (sourcePaidSuccessorPrefixArity P L fallback operation)
      (SourcePaidSuccessorRowSupported P L fallback operation)
      (sourcePaidSuccessorRowValue P L fallback operation)
      ((baseSuccessorTableProgramFixed P L certificate hfinite
        fallback operation hmalTsev hcommon tables).run input) := by
  exact baseSuccessorTableProgram_fixedResets_completeTable
    P L certificate hfinite fallback operation hmalTsev
    hcommon tables
    (baseTerminalScalarCapConstant P L fallback)
    (baseTerminalScalarCapExponent P L fallback)
    (baseTerminalScalarCaps_outputSize P L fallback) input

end SymPlGH.Problem.CaiChen
