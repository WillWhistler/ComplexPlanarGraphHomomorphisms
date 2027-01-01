module

public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidAdaptiveFixedReset
public import SymPlGH.Problem.CaiChen.CaiChenBaseSuccessorTableProgram

/-!
# Fixed resets for the first packet printer

The root-packet printer carries three capped search states.
Its exact-ray contexts cannot use a zero-variable CSP, so a fixed
one-variable empty-constraint code supplies their witness. All
resets are compile-time constants of the fixed presentation and
language.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.CSP

/-- A fixed checked code with one unconstrained variable. -/
def sourcePaidAdaptiveOneVariableCheckedCSP
    {d : ℕ} {K : Type*} (L : WeightedLanguage K d) :
    CheckedRawCSP L :=
  ⟨{ variableCount := 1, constraints := [] },
    ⟨by intro item h; cases h⟩⟩

/-- The one-variable empty code has a complete table for its only
row prefix and the terminal scalar is exact there. -/
noncomputable def sourcePaidAdaptiveOneVariableExactRaySource
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d) :
    ExactOriginalRaySource P L
      (terminalMarginalScalarProgram P L fallback) := by
  let input := sourcePaidAdaptiveOneVariableCheckedCSP L
  let base : CheckedRawCSP L × ℕ := (input, 0)
  let pre : Fin (originalMarginalPrefixArity P L base) → Fin d :=
    fun i => Fin.elim0 i
  let row : Fin d → P.K := originalMarginalRowValue P L base pre
  let ray : OriginalRaySource P L :=
    ⟨(base, [List.ofFn row]), by
      refine ⟨[row], rfl, ?_, ?_⟩
      · simp only [List.length_singleton]
        have hd : 0 < d := by
          have := fallback.isLt
          omega
        omega
      · intro tuple hsupport
        have htuple : tuple = pre := by
          funext i
          exact Fin.elim0 i
        subst tuple
        exact ⟨row, by simp, hsupport, hsupport, rfl⟩⟩
  refine ⟨ray, ?_⟩
  refine ⟨rfl, ?_⟩
  exact terminalMarginalScalarProgram_exactAt P L fallback input rfl

/-- Reset for the root ray-discovery controller. -/
def sourcePaidAdaptiveBaseRayReset
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d) :
    PublicAdaptivePhysicalFullState P L :=
  (((sourcePaidAdaptiveEmptyCheckedCSP L, 0), ([], [])),
    ([], (([], []), [])))

/-- Reset for the exact terminal-ray cache controller. -/
noncomputable def sourcePaidAdaptiveBaseCacheReset
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d) :
    PhysicalTypeSearchFullState
      (ExactOriginalRaySource P L
        (terminalMarginalScalarProgram P L fallback)) d :=
  ((sourcePaidAdaptiveOneVariableExactRaySource P L fallback,
      ([], [])),
    (([], []), []))

/-- Reset for the numeric swap sequence class controller. -/
noncomputable def sourcePaidAdaptiveBaseClassReset
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d) :
    PhysicalTypeSearchFullState
      (NumericSwapSequenceContext
        (ExactOriginalRaySource P L
          (terminalMarginalScalarProgram P L fallback))) d :=
  (((sourcePaidAdaptiveOneVariableExactRaySource P L fallback,
        []), ([], [])),
    (([], []), []))

/-- Fixed unreachable record value for the packet printer's total
option branches. Its ray table is certified by the same one-variable
empty code. -/
noncomputable def sourcePaidAdaptiveDefaultPacketRecord
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d) :
    OriginalMarginalPacketRecord P L :=
  (((sourcePaidAdaptiveOneVariableExactRaySource P L fallback).val,
      (([], []), [])), [])

/-- The first-successor table machine with all four capped-search
resets and its successor scalar caps fixed by the language. -/
noncomputable def baseSuccessorTableProgramFixedResets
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
    :
    Program (BaseBuiltSuccessorInput L)
      (SourcePaidPacketStackSource P L fallback operation ×
        List (List P.K))
      (baseBuiltSuccessorInputEncoding L)
      (prodBitEncoding
        (sourcePaidPacketStackSourceEncoding P L fallback
          operation)
        (listBitEncoding (listBitEncoding P.bitEncoding))) :=
  baseSuccessorTableProgram P L certificate hfinite fallback
    operation hmalTsev hcommon tables scalarConstant exponent
    houtput (sourcePaidAdaptiveBaseRayReset P L)
    (sourcePaidAdaptiveBaseCacheReset P L fallback)
    (sourcePaidAdaptiveBaseClassReset P L fallback)
    (sourcePaidAdaptiveDefaultPacketRecord P L fallback) fallback
    (sourcePaidAdaptiveFixedRowCapConstant P L fallback operation)
    (sourcePaidAdaptiveFixedRowCapExponent P L fallback operation)
    (sourcePaidAdaptiveFixedReset P L fallback operation)

/-- The fixed-reset first-successor program prints the complete
weighted-ray table from every checked input with at least three
variables. -/
theorem baseSuccessorTableProgram_fixedResets_completeTable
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
    (input : BaseBuiltSuccessorInput L) :
    IsCompleteRayClassTable P
      (sourcePaidSuccessorPrefixArity P L fallback operation)
      (SourcePaidSuccessorRowSupported P L fallback operation)
      (sourcePaidSuccessorRowValue P L fallback operation)
      ((baseSuccessorTableProgramFixedResets P L certificate
        hfinite fallback operation hmalTsev hcommon tables
        scalarConstant exponent houtput).run input) := by
  exact baseSuccessorTableProgram_completeTable_exact P L
    certificate hfinite fallback operation hmalTsev hcommon
    tables scalarConstant exponent houtput
    (sourcePaidAdaptiveBaseRayReset P L)
    (sourcePaidAdaptiveBaseCacheReset P L fallback)
    (sourcePaidAdaptiveBaseClassReset P L fallback)
    (sourcePaidAdaptiveDefaultPacketRecord P L fallback)
    fallback (sourcePaidAdaptiveFixedReset P L fallback
      operation) input

end SymPlGH.Problem.CaiChen
