module

public import SymPlGH.Problem.CaiChen.CaiChenBaseRowSupportFrameProgram
public import SymPlGH.Problem.Nonplanar.NonplanarCSPMarginalTypedRayRegistry

/-!
Semantics of the base row-support frame in the Cai-Chen fixed-split argument: at suffix depth zero
row support is detected by the full projection, the marginal is the source assignment weight, and
the public base frame is a frame for nonzero original rows.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.CSP

/-- At suffix zero, a nonzero row vector has a nonzero full
assignment above it. This equivalence is specific to the base level;
a summed suffix can cancel. -/
theorem originalMarginalRowSupported_zero_iff_projection
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (input : CheckedRawCSP L)
    (hcount :
      (originalMarginalPrefixArity P L (input, 0) + 1) +
        0 = input.val.variableCount)
    (pre : Fin (originalMarginalPrefixArity P L (input, 0)) →
      Fin d) :
    OriginalMarginalRowSupported P L (input, 0) pre ↔
      lastCoordinateProjection
        (fun full =>
          originalSplitMarginal P L (input, 0) hcount full ≠ 0)
        pre := by
  let f := originalSplitMarginal P L (input, 0) hcount
  change originalMarginalRowValue P L (input, 0) pre ≠ 0 ↔
    lastCoordinateProjection (fun full => f full ≠ 0) pre
  rw [originalSplitMarginal_row P L (input, 0) hcount]
  change (fun colour : Fin d => f (Fin.snoc pre colour)) ≠ 0 ↔
    lastCoordinateProjection (fun full => f full ≠ 0) pre
  constructor
  · intro hrow
    obtain ⟨colour, hcolour⟩ :=
      (Function.ne_iff.mp hrow)
    refine ⟨Fin.snoc pre colour, ?_, ?_⟩
    · simpa using hcolour
    · intro index
      simp
  · rintro ⟨full, hfull, hpre⟩
    apply Function.ne_iff.mpr
    refine ⟨full (Fin.last _), ?_⟩
    have hsame : Fin.snoc pre (full (Fin.last _)) = full := by
      have hinit : pre = Fin.init full := by
        funext index
        exact (hpre index).symm
      rw [hinit]
      exact Fin.snoc_init_self full
    simpa [hsame] using hfull

/-- At zero suffix depth, the marginal function is the source
assignment weight with only the proof of its arity transported. -/
theorem originalSplitMarginal_zero_eq_assignmentWeight
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (input : CheckedRawCSP L)
    (hcount :
      (originalMarginalPrefixArity P L (input, 0) + 1) +
        0 = input.val.variableCount)
    (tuple : Fin (originalMarginalPrefixArity P L (input, 0) + 1) →
      Fin d) :
    originalSplitMarginal P L (input, 0) hcount tuple =
      (input.val.denoteWeighted L input.property).assignmentWeight
        (fun i => tuple (Fin.cast hcount.symm i)) := by
  simp [originalSplitMarginal, CSP.RawInstance.nonplanarMarginal,
    nonplanarSumSuffix_zero]

/-- The public base frame is a frame for nonzero original
suffix-zero marginal rows. -/
theorem baseRowSupportFrameProgram_isFrame
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (tables : MalTsevPaletteTables L operation)
    (default : Fin d)
    (input : CheckedRawCSP L)
    (hcount :
      (originalMarginalPrefixArity P L (input, 0) + 1) +
        0 = input.val.variableCount) :
    MalTsevFrame
      (OriginalMarginalRowSupported P L (input, 0))
      (fun pre => List.ofFn pre ∈
        (baseRowSupportFrameProgram
          L operation tables default).run input.val) := by
  let rows := (RawInstance.malTsevCompleteFrameProgram
    L operation tables default).run input.val
  have hsource : MalTsevFrame
      (fun full : Fin input.val.variableCount → Fin d =>
        (input.val.denoteWeighted L input.property).assignmentWeight
          full ≠ 0)
      (fun full => List.ofFn full ∈ rows) :=
    input.val.malTsevCompleteFrameProgram_isFrame
      L operation hmalTsev tables default input.property
  have hcast := hsource.castArity hcount.symm
  have hlist : ∀ full : Fin (originalMarginalPrefixArity P L
      (input, 0) + 1) → Fin d,
      List.ofFn (fun i : Fin input.val.variableCount =>
        full (Fin.cast hcount.symm i)) = List.ofFn full := by
    intro full
    exact (List.ofFn_congr hcount full).symm
  simp_rw [hlist] at hcast
  have hfull : MalTsevFrame
      (fun full =>
        originalSplitMarginal P L (input, 0) hcount full ≠ 0)
      (fun full => List.ofFn full ∈ rows) := by
    simp only [Nat.add_zero] at hcast
    convert hcast using 1
    funext full
    exact propext (by
      rw [originalSplitMarginal_zero_eq_assignmentWeight
        P L input hcount full]
      rfl)
  have hrows : ∀ row ∈ rows,
      row.length = originalMarginalPrefixArity P L (input, 0) + 1 := by
    intro row hrow
    exact (input.val.malTsevCompleteFrameProgram_row_length
      L operation tables default row hrow).trans hcount.symm
  have hprojection := malTsevDropLastFrameProgram_isFrame_of_raw
    default (fun full =>
      originalSplitMarginal P L (input, 0) hcount full ≠ 0)
    rows hrows hfull
  have heq : lastCoordinateProjection
      (fun full =>
        originalSplitMarginal P L (input, 0) hcount full ≠ 0) =
      OriginalMarginalRowSupported P L (input, 0) := by
    funext pre
    exact propext
      (originalMarginalRowSupported_zero_iff_projection
        P L input hcount pre).symm
  rw [heq] at hprojection
  simpa only [baseRowSupportFrameProgram_run,
    malTsevDropLastFrameProgram_run] using hprojection

end SymPlGH.Problem.CaiChen
