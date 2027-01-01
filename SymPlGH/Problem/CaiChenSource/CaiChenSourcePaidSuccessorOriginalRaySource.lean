module

public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidSuccessorClassFamily
public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidSuccessorBaseProjection
public import SymPlGH.Complexity.Structured.ProofErasedSubtype

/-!
# Erase the runtime stack from a completed successor ray table

The packet record stores the public original-marginal base and ray
table. Its proof of completeness comes from the source-paid table;
the stack only determines the suffix index in the base.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- A complete stack-aware table is also a complete table at the
corresponding public original-marginal base. -/
noncomputable def SourcePaidSuccessorCompleteRayTable.toOriginalRaySource
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (table : SourcePaidSuccessorCompleteRayTable P L fallback
      operation) : OriginalRaySource P L :=
  ⟨((table.val.1.val.1, table.val.1.val.2.length),
      table.val.2), by
    exact table.property⟩

/-- Costed projection of the completed stack-aware table into the
public physical ray-source format stored by packet records. -/
noncomputable def sourcePaidSuccessorOriginalRaySourceProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :
    Program (SourcePaidSuccessorCompleteRayTable P L fallback
      operation) (OriginalRaySource P L)
      (sourcePaidSuccessorCompleteRayTableEncoding P L
        fallback operation)
      (originalRaySourceEncoding P L) := by
  let C := sourcePaidPacketStackSourceEncoding P L fallback
    operation
  let Rows := listBitEncoding
    (listBitEncoding P.bitEncoding)
  let Raw := prodBitEncoding C Rows
  let In := sourcePaidSuccessorCompleteRayTableEncoding P L
    fallback operation
  let raw : Program _ (RayClassTableContext P
      (SourcePaidPacketStackSource P L fallback operation))
      In Raw :=
    Program.eraseSubtype Raw
      (IsCompleteRayClassTable P
        (sourcePaidSuccessorPrefixArity P L fallback
          operation)
        (SourcePaidSuccessorRowSupported P L fallback
          operation)
        (sourcePaidSuccessorRowValue P L fallback
          operation))
  let source : Program _ (SourcePaidPacketStackSource P L
      fallback operation) In C :=
    (projectFirst C Rows).comp raw
  let rows : Program _ (List (List P.K)) In Rows :=
    (projectSecond C Rows).comp raw
  let base : Program _ (CheckedRawCSP L × ℕ) In
      (prodBitEncoding (checkedRawCSPBitEncoding L)
        natBitEncoding) :=
    (sourcePaidSuccessorBaseProgram P L fallback
      operation).comp source
  let target := base.fanout rows
  apply target.certifyOutput
  intro table
  exact (SourcePaidSuccessorCompleteRayTable.toOriginalRaySource
    P L fallback operation table).property

/-- The original ray source program extracts the original ray source. -/
@[simp] theorem sourcePaidSuccessorOriginalRaySourceProgram_run_val
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (table : SourcePaidSuccessorCompleteRayTable P L fallback
      operation) :
    ((sourcePaidSuccessorOriginalRaySourceProgram P L
      fallback operation).run table).val =
      ((table.val.1.val.1, table.val.1.val.2.length),
        table.val.2) := by
  rfl

end SymPlGH.Problem.CaiChen
