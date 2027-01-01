module

public import SymPlGH.Problem.CaiChenFixed.CaiChenFixedSplitScalarQuery
public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptivePhysicalScalarBitCap

/-!
The exact scalar of the original split marginal and a fixed output-growth bound on its size.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- The scalar program computes the split marginal. -/
theorem originalSplitMarginal_scalar_eq_at
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (base : CheckedRawCSP L × ℕ)
    (hcount :
      (originalMarginalPrefixArity P L base + 1) +
        base.2 = base.1.val.variableCount)
    (hscalar : IsExactOriginalMarginalScalarAt P L scalar base)
    (tuple : Fin
      (originalMarginalPrefixArity P L base) → Fin d)
    (colour : Fin d) :
    scalar.run ((base, List.ofFn tuple), colour) =
      (nonplanarRowVector
        (originalSplitMarginal P L base hcount)
        tuple) colour := by
  have hlist : List.ofFn (Fin.snoc tuple colour) =
      List.ofFn tuple ++ [colour] := by
    rw [List.ofFn_succ']
    simp
  have hmarginal :=
    rawListWeight_suffixMarginal_eq_nonplanarMarginal
      L base.1
      (originalMarginalPrefixArity P L base + 1)
      base.2 hcount (Fin.snoc tuple colour)
  rw [hlist] at hmarginal
  have hscalar' := hscalar tuple colour
  exact hscalar'.trans
    (by simpa [originalSplitMarginal,
      nonplanarRowVector] using hmarginal)

/-- A fixed output-growth witness for the supplied exact scalar
program bounds every coordinate of the actual marginal at this
public split. -/
theorem originalSplitMarginal_scalar_size_le_at
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (base : CheckedRawCSP L × ℕ)
    (hcount :
      (originalMarginalPrefixArity P L base + 1) +
        base.2 = base.1.val.variableCount)
    (hscalar : IsExactOriginalMarginalScalarAt P L scalar base)
    (constant exponent : ℕ)
    (houtput : ∀ input :
      OriginalMarginalRowContext P L × Fin d,
      P.bitEncoding.size (scalar.run input) ≤
        constant *
          ((prodBitEncoding
            (originalMarginalRowContextEncoding P L)
            (finBitEncoding d)).size input + 1) ^
          exponent) :
    ∀ tuple : Fin
        (originalMarginalPrefixArity P L base) → Fin d,
      ∀ colour : Fin d,
      P.bitEncoding.size
        ((nonplanarRowVector
          (originalSplitMarginal P L base hcount)
          tuple) colour) ≤
        constant *
          (adaptiveOriginalScalarInputBitBudget
            P L base
              (originalMarginalPrefixArity P L base) +
            1) ^ exponent := by
  intro tuple colour
  let input := ((base, List.ofFn tuple), colour)
  have hinput :=
    originalMarginalScalarInput_size_le_budget
      P L base tuple colour
  have hout := houtput input
  change P.bitEncoding.size
      (scalar.run ((base, List.ofFn tuple), colour)) ≤
    constant *
      ((prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)).size
          ((base, List.ofFn tuple), colour) + 1) ^
        exponent at hout
  rw [originalSplitMarginal_scalar_eq_at
    P L scalar base hcount hscalar tuple colour]
    at hout
  exact hout.trans
    (Nat.mul_le_mul_left constant
      (Nat.pow_le_pow_left
        (Nat.succ_le_succ hinput) exponent))


end SymPlGH.Problem.CaiChen
