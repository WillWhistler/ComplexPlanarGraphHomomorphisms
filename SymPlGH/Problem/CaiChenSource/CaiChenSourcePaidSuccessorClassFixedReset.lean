module

public import SymPlGH.Problem.CaiChen.CaiChenBaseFixedTerminalCaps
public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidSuccessorClassSweep

/-!
# Fixed reset for the successor class-frame search

The class-frame fold needs a fixed payload for its overflow branch.
The exact first-successor program on a three-variable empty CSP
provides a complete ray table with the same fixed operation. This
table is used only to inhabit the reset state.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.CSP

/-- A canonical input with three unconstrained variables. -/
def sourcePaidSuccessorThreeVariableInput
    {d : ℕ} {K : Type*} (L : WeightedLanguage K d) :
    BaseBuiltSuccessorInput L := by
  let input : CheckedRawCSP L :=
    ⟨{ variableCount := 3, constraints := [] },
      ⟨by intro item h; cases h⟩⟩
  exact ⟨input, by simp [input]⟩

/-- A fixed complete successor ray table used by the class-frame
reset. Its output source and registry are printed by the actual
first-stage program. -/
noncomputable def sourcePaidSuccessorClassResetTable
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
    SourcePaidSuccessorCompleteRayTable P L fallback
      operation :=
  ⟨(baseSuccessorTableProgramFixed P L certificate hfinite
      fallback operation hmalTsev hcommon tables).run
        (sourcePaidSuccessorThreeVariableInput L),
    baseSuccessorTableProgram_fixed_completeTable P L
      certificate hfinite fallback operation hmalTsev hcommon
      tables (sourcePaidSuccessorThreeVariableInput L)⟩

/-- A fixed source-paid class-search reset for the given operation.
The capped class-frame program never uses this payload on a
certified input. -/
noncomputable def sourcePaidSuccessorClassFixedReset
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
    PhysicalTypeSearchFullState
      (NumericSwapSequenceContext
        (SourcePaidSuccessorCompleteRayTable P L fallback
          operation)) d :=
  (((sourcePaidSuccessorClassResetTable P L certificate hfinite
        fallback operation hmalTsev hcommon tables, []),
      ([], [])),
    (([], []), []))

end SymPlGH.Problem.CaiChen
