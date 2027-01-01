module

public import SymPlGH.Problem.Nonplanar.NonplanarCSPTypedRayRegistry
public import SymPlGH.Problem.Nonplanar.NonplanarCSPMarginalRayLabelOracle

/-!
# Typed incremental registry for original CSP marginals

At a valid descending split, the physical marginal row printer and
ray-registration machine implement the semantic typed transition for
the original weighted language. The proof uses the realizability of
that exact marginal and its finite-type row-ray bound. No complete
class table is supplied to this transition.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Complexity.Structured

/-- The marginal function at a valid original-language split. -/
noncomputable def originalSplitMarginal
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (base : CheckedRawCSP L × ℕ)
    (hcount :
      (originalMarginalPrefixArity P L base + 1) + base.2 =
        base.1.val.variableCount) :
    (Fin (originalMarginalPrefixArity P L base + 1) → Fin d) → P.K :=
  base.1.val.nonplanarMarginal L base.1.property
    (originalMarginalPrefixArity P L base + 1)
    base.2 hcount

/-- The actual marginal is in the nonplanar closure of the original
language, with no purification or singleton pins. -/
theorem originalSplitMarginal_realizable
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (base : CheckedRawCSP L × ℕ)
    (hcount :
      (originalMarginalPrefixArity P L base + 1) + base.2 =
        base.1.val.variableCount) :
    NonplanarRealizable L
      (originalMarginalPrefixArity P L base + 1)
      (originalSplitMarginal P L base hcount) :=
  base.1.val.nonplanarMarginal_realizable L base.1.property
    (originalMarginalPrefixArity P L base + 1)
    base.2 hcount

/-- The semantic row read by the source-paid printer is the row of
the realizable original marginal at this split. -/
theorem originalSplitMarginal_row
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (base : CheckedRawCSP L × ℕ)
    (hcount :
      (originalMarginalPrefixArity P L base + 1) + base.2 =
        base.1.val.variableCount)
    (pre : Fin (originalMarginalPrefixArity P L base) → Fin d) :
    originalMarginalRowValue P L base pre =
      nonplanarRowVector
        (originalSplitMarginal P L base hcount) pre := by
  simp [originalMarginalRowValue, hcount,
    originalSplitMarginal]

end SymPlGH.Problem.CaiChen
