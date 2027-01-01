module

public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidSuccessorScalar
public import SymPlGH.Problem.Nonplanar.NonplanarCSPMarginalCoordinateWriter

/-!
# Physical successor row from a source-paid packet stack

The fixed-domain coordinate-row writer calls the scalar-independent
guarded client for every colour. Its source word contains the actual
packet stack and one list prefix; no scalar program is specialized
to that stack.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

set_option maxRecDepth 4096

/-- Print every coordinate at the suffix immediately above the
source-paid stack, using one fixed standard-TM2 program. -/
noncomputable def sourcePaidSuccessorRowProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (capConstant capExponent : ℕ) :
    Program
      (SourcePaidPacketStackSource P L fallback operation ×
        List (Fin d)) (List P.K)
      (prodBitEncoding
        (sourcePaidPacketStackSourceEncoding P L fallback
          operation)
        (listBitEncoding (finBitEncoding d)))
      (listBitEncoding P.bitEncoding) := by
  let Source := sourcePaidPacketStackSourceEncoding P L
    fallback operation
  let A := listBitEncoding (finBitEncoding d)
  let D := finBitEncoding d
  let scalar : Program
      ((SourcePaidPacketStackSource P L fallback operation ×
        List (Fin d)) × Fin d) P.K
      (prodBitEncoding (prodBitEncoding Source A) D)
      P.bitEncoding :=
    (sourcePaidSuccessorScalarProgram P L fallback
      operation capConstant capExponent).comp
      (associateRightProduct Source A D)
  exact fixedFieldCoordinateRowProgram P
    (prodBitEncoding Source A) scalar

/-- The successor row program lists the successor scalars of each colour. -/
@[simp] theorem sourcePaidSuccessorRowProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (capConstant capExponent : ℕ)
    (source : SourcePaidPacketStackSource P L fallback
      operation)
    (pre : List (Fin d)) :
    (sourcePaidSuccessorRowProgram P L fallback operation
      capConstant capExponent).run (source, pre) =
      List.ofFn (fun colour : Fin d =>
        (sourcePaidSuccessorScalarProgram P L fallback
          operation capConstant capExponent).run
            (source, (pre, colour))) := by
  simp only [sourcePaidSuccessorRowProgram,
    fixedFieldCoordinateRowProgram_run,
    Program.comp_run, associateRightProduct_run]

/-- Fixed-language cap coefficients give an exact printed vector at
every arity-correct successor split of a source-paid stack. -/
theorem exists_sourcePaidSuccessorRowProgram_exact
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :
    ∃ capConstant capExponent : ℕ,
      ∀ (source : SourcePaidPacketStackSource P L fallback
          operation)
        (pre : List (Fin d)),
      (pre.length + 1) + source.val.2.length =
        source.val.1.val.variableCount →
      (sourcePaidSuccessorRowProgram P L fallback operation
        capConstant capExponent).run (source, pre) =
        List.ofFn (fun colour : Fin d =>
          suffixMarginal (rawListWeight L source.val.1)
            source.val.2.length (pre ++ [colour])) := by
  obtain ⟨capConstant, capExponent, hexact⟩ :=
    exists_sourcePaidSuccessorScalarProgram_exact P L
      fallback operation
  refine ⟨capConstant, capExponent, ?_⟩
  intro source pre hcount
  rw [sourcePaidSuccessorRowProgram_run]
  congr 1
  funext colour
  exact hexact source pre colour hcount

/-- At a fixed prefix arity the printed row is the ordinary
nonplanar CSP marginal row, including all zero coordinates. -/
theorem sourcePaidSuccessorRowProgram_exact_marginal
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
    (rowArity : ℕ)
    (pre : Fin rowArity → Fin d)
    (hcount : (rowArity + 1) + source.val.2.length =
      source.val.1.val.variableCount) :
    (sourcePaidSuccessorRowProgram P L fallback operation
      capConstant capExponent).run (source, List.ofFn pre) =
        List.ofFn (nonplanarRowVector
          (source.val.1.val.nonplanarMarginal L
            source.val.1.property
            (rowArity + 1) source.val.2.length hcount)
          pre) := by
  have hlistCount : (List.ofFn pre).length + 1 +
      source.val.2.length =
        source.val.1.val.variableCount := by
    simpa only [List.length_ofFn] using hcount
  rw [hexact source (List.ofFn pre) hlistCount]
  congr 1
  funext colour
  have hlist :
      List.ofFn (Fin.snoc pre colour) =
        List.ofFn pre ++ [colour] := by
    rw [List.ofFn_succ']
    simp
  rw [← hlist]
  exact rawListWeight_suffixMarginal_eq_nonplanarMarginal
    L source.val.1 (rowArity + 1)
      source.val.2.length hcount (Fin.snoc pre colour)

end SymPlGH.Problem.CaiChen
