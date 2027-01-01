module

public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidSuccessorRow
public import SymPlGH.Problem.Nonplanar.NonplanarCSPMarginalRayLabelOracle

/-!
# Uniform successor marginal search context

The runtime context is the source-paid checked CSP and packet stack.
Its logical arity, support, and row values are the ordinary marginal
objects at the stack's current length. The guarded row writer is one
fixed Program for all lengths; its exactness on support follows from
the source-paid scalar theorem. The physical type-search controller
can use this context without selecting a scalar Program at runtime.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- Prefix width at the successor suffix of a source-paid stack. -/
def sourcePaidSuccessorPrefixArity
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (source : SourcePaidPacketStackSource P L fallback
      operation) : ℕ :=
  originalMarginalPrefixArity P L
    (source.val.1, source.val.2.length)

/-- Exact unpurified successor row, with the same zero convention as
the public original-marginal row interface. -/
noncomputable def sourcePaidSuccessorRowValue
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (source : SourcePaidPacketStackSource P L fallback
      operation)
    (pre : Fin (sourcePaidSuccessorPrefixArity P L fallback
      operation source) → Fin d) : Fin d → P.K :=
  originalMarginalRowValue P L
    (source.val.1, source.val.2.length) pre

/-- The supported prefixes of the actual successor marginal. -/
def SourcePaidSuccessorRowSupported
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (source : SourcePaidPacketStackSource P L fallback
      operation)
    (pre : Fin (sourcePaidSuccessorPrefixArity P L fallback
      operation source) → Fin d) : Prop :=
  sourcePaidSuccessorRowValue P L fallback operation
    source pre ≠ 0

/-- A supported successor prefix necessarily lies at a valid row
split. Invalid or terminal stack lengths have only the zero row. -/
theorem sourcePaidSuccessorRowSupported_count
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (source : SourcePaidPacketStackSource P L fallback
      operation)
    (pre : Fin (sourcePaidSuccessorPrefixArity P L fallback
      operation source) → Fin d)
    (hsupport : SourcePaidSuccessorRowSupported P L
      fallback operation source pre) :
    (sourcePaidSuccessorPrefixArity P L fallback operation
      source + 1) + source.val.2.length =
        source.val.1.val.variableCount := by
  by_contra hcount
  have hcount' : ¬
      (originalMarginalPrefixArity P L
        (source.val.1, source.val.2.length) + 1) +
          source.val.2.length =
            source.val.1.val.variableCount := hcount
  have hzero : sourcePaidSuccessorRowValue P L fallback
      operation source pre = 0 := by
    simp [sourcePaidSuccessorRowValue,
      originalMarginalRowValue, hcount']
  exact hsupport hzero

/-- The one fixed guarded row writer prints the exact semantic row
on every supported runtime context. Its cap coefficients depend only
on the fixed weighted language, not on the stack length. -/
theorem sourcePaidSuccessorRowProgram_exact_on_support
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (capConstant capExponent : ℕ)
    (hexact : ∀ (source : SourcePaidPacketStackSource P L
          fallback operation)
        (pre : List (Fin d)),
      (pre.length + 1) + source.val.2.length =
        source.val.1.val.variableCount →
      (sourcePaidSuccessorRowProgram P L fallback operation
        capConstant capExponent).run (source, pre) =
        List.ofFn (fun colour : Fin d =>
          suffixMarginal (rawListWeight L source.val.1)
            source.val.2.length (pre ++ [colour])))
    (source : SourcePaidPacketStackSource P L fallback
      operation)
    (pre : Fin (sourcePaidSuccessorPrefixArity P L fallback
      operation source) → Fin d)
    (hsupport : SourcePaidSuccessorRowSupported P L
      fallback operation source pre) :
    (sourcePaidSuccessorRowProgram P L fallback operation
      capConstant capExponent).run
        (source, List.ofFn pre) =
      List.ofFn (sourcePaidSuccessorRowValue P L fallback
        operation source pre) := by
  have hcount := sourcePaidSuccessorRowSupported_count P L
    fallback operation source pre hsupport
  have hcount' :
      (originalMarginalPrefixArity P L
        (source.val.1, source.val.2.length) + 1) +
          source.val.2.length =
            source.val.1.val.variableCount := hcount
  rw [sourcePaidSuccessorRowProgram_exact_marginal P L
    fallback operation capConstant capExponent hexact
      source (sourcePaidSuccessorPrefixArity P L fallback
        operation source) pre hcount]
  simp only [sourcePaidSuccessorRowValue,
    originalMarginalRowValue, dite_eq_left hcount']
  dsimp only [sourcePaidSuccessorPrefixArity]

/-- A supplied complete physical table yields a fixed-language
costed label oracle for the runtime successor context. The table is
an explicit resource; this constructor does not print it and does
not use it as an oracle while constructing itself. -/
noncomputable def sourcePaidSuccessorSuppliedRayLabelOracle
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (default : Fin d)
    (capConstant capExponent : ℕ)
    (hexact : ∀ (source : SourcePaidPacketStackSource P L
          fallback operation)
        (pre : List (Fin d)),
      (pre.length + 1) + source.val.2.length =
        source.val.1.val.variableCount →
      (sourcePaidSuccessorRowProgram P L fallback operation
        capConstant capExponent).run (source, pre) =
        List.ofFn (fun colour : Fin d =>
          suffixMarginal (rawListWeight L source.val.1)
            source.val.2.length (pre ++ [colour]))) :
    CostedClassLabelOracle
      {table : RayClassTableContext P
          (SourcePaidPacketStackSource P L fallback
            operation) //
        IsCompleteRayClassTable P
          (sourcePaidSuccessorPrefixArity P L fallback
            operation)
          (SourcePaidSuccessorRowSupported P L fallback
            operation)
          (sourcePaidSuccessorRowValue P L fallback
            operation) table}
      (BitEncoding.restrict
        (rayClassTableContextEncoding P
          (sourcePaidPacketStackSourceEncoding P L
            fallback operation))
        (IsCompleteRayClassTable P
          (sourcePaidSuccessorPrefixArity P L fallback
            operation)
          (SourcePaidSuccessorRowSupported P L fallback
            operation)
          (sourcePaidSuccessorRowValue P L fallback
            operation)))
      d
      (fun table => sourcePaidSuccessorPrefixArity P L
        fallback operation table.val.1)
      (fun table tuple => SourcePaidSuccessorRowSupported P L
        fallback operation table.val.1 tuple)
      (suppliedRayClassLabel P
        (sourcePaidPacketStackSourceEncoding P L fallback
          operation)
        (sourcePaidSuccessorRowProgram P L fallback operation
          capConstant capExponent) default) :=
  suppliedRayClassLabelOracle P
    (sourcePaidPacketStackSourceEncoding P L fallback
      operation)
    (sourcePaidSuccessorPrefixArity P L fallback operation)
    (SourcePaidSuccessorRowSupported P L fallback operation)
    (sourcePaidSuccessorRowValue P L fallback operation)
    (sourcePaidSuccessorRowProgram P L fallback operation
      capConstant capExponent)
    (fun source pre hsupport =>
      sourcePaidSuccessorRowProgram_exact_on_support P L
        fallback operation capConstant capExponent hexact
          source pre hsupport)
    default

end SymPlGH.Problem.CaiChen
