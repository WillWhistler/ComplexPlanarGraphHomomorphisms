module

public import SymPlGH.Problem.CaiChen.CaiChenBaseRowSupportFrameSemantic

/-!
Preservation of original-marginal row support at suffix depth zero under the fixed operation used
by the public assignment-support frame.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Problem.CSP

/-- The same fixed operation used by the public assignment-support
frame preserves its suffix-zero row-support projection. -/
theorem originalMarginalRowSupported_zero_preserves
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (tables : MalTsevPaletteTables L operation)
    (default : Fin d)
    (input : CheckedRawCSP L)
    (hcount :
      (originalMarginalPrefixArity P L (input, 0) + 1) +
        0 = input.val.variableCount) :
    PreservesRelation operation
      (OriginalMarginalRowSupported P L (input, 0)) := by
  have hsource : PreservesRelation operation
      (fun full : Fin input.val.variableCount → Fin d =>
        (input.val.denoteWeighted L input.property).assignmentWeight
          full ≠ 0) :=
    input.val.malTsevPublicSupport_preserves
      L operation tables default input.property
  have hcast := PreservesRelation.castArity hcount.symm operation hsource
  have hfull : PreservesRelation operation
      (fun full =>
        originalSplitMarginal P L (input, 0) hcount full ≠ 0) := by
    simp only [Nat.add_zero] at hcast
    convert hcast using 1
    funext full
    exact propext (by
      rw [originalSplitMarginal_zero_eq_assignmentWeight
        P L input hcount full]
      rfl)
  have hprojected := PreservesRelation.lastCoordinateProjection operation hfull
  have heq : lastCoordinateProjection
      (fun full =>
        originalSplitMarginal P L (input, 0) hcount full ≠ 0) =
      OriginalMarginalRowSupported P L (input, 0) := by
    funext pre
    exact propext
      (originalMarginalRowSupported_zero_iff_projection
        P L input hcount pre).symm
  rwa [heq] at hprojected

end SymPlGH.Problem.CaiChen
