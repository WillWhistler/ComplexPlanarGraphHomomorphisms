module

public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidSuccessorIncrementalRay
public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptiveMarginalTypeQuery

/-!
# Source-paid adaptive successor ray query

One fixed machine reads the checked CSP and packet stack, registers
the queried successor ray, and searches one physical type-cache
level. The physical registry is mutable; a complete class table is
not supplied to the query.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- Incremental ray registration followed by one physical cache
lookup. The cache may be partial, so a hit does not by itself certify
the full semantic prefix type. -/
noncomputable def sourcePaidSuccessorAdaptiveRayQueryProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (default : Fin d)
    (capConstant capExponent : ℕ) :
    Program
      ((RayClassTableContext P
          (SourcePaidPacketStackSource P L fallback operation) ×
        List (Fin d)) × List (List (Fin d)))
      (List (List P.K) ×
        (ℕ × Option (List (Fin d))))
      (prodBitEncoding
        (prodBitEncoding
          (rayClassTableContextEncoding P
            (sourcePaidPacketStackSourceEncoding P L fallback operation))
          (listBitEncoding (finBitEncoding d)))
        (listBitEncoding (listBitEncoding (finBitEncoding d))))
      (prodBitEncoding
        (listBitEncoding (listBitEncoding P.bitEncoding))
        (prodBitEncoding natBitEncoding
          (optionBitEncoding (listBitEncoding (finBitEncoding d))))) := by
  let Row := listBitEncoding (finBitEncoding d)
  let Known := listBitEncoding Row
  let Registry := listBitEncoding (listBitEncoding P.bitEncoding)
  let Table := rayClassTableContextEncoding P
    (sourcePaidPacketStackSourceEncoding P L fallback operation)
  let Source := prodBitEncoding Table Row
  let Input := prodBitEncoding Source Known
  let Updated := prodBitEncoding Registry natBitEncoding
  let source : Program _ _ Input Source :=
    projectFirst Source Known
  let known : Program _ (List (List (Fin d))) Input Known :=
    projectSecond Source Known
  let updated : Program _ (List (List P.K) × ℕ)
      Input Updated :=
    (sourcePaidSuccessorIncrementalRayProgram P L fallback
      operation capConstant capExponent).comp source
  let registry : Program _ (List (List P.K)) Input Registry :=
    (projectFirst Registry natBitEncoding).comp updated
  let name : Program _ ℕ Input natBitEncoding :=
    (projectSecond Registry natBitEncoding).comp updated
  let classId : Program _ (Fin d) Input (finBitEncoding d) :=
    ((optionGetD (finBitEncoding d) default).comp
      (boundedLabelProgram d)).comp name
  let hit : Program _ (Option (List (Fin d))) Input
      (optionBitEncoding Row) :=
    (firstCachedTypeProgram d).comp
      (classId.fanout known)
  exact registry.fanout (name.fanout hit)

/-- The adaptive ray query program runs the incremental ray program and returns its two outputs
    together with the first cached type of the bounded label of its ray (or `default`) among
    `known`. -/
@[simp] theorem sourcePaidSuccessorAdaptiveRayQueryProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (default : Fin d)
    (capConstant capExponent : ℕ)
    (source : SourcePaidPacketStackSource P L fallback operation)
    (registry : List (List P.K))
    (pre : List (Fin d))
    (known : List (List (Fin d))) :
    (sourcePaidSuccessorAdaptiveRayQueryProgram P L fallback
      operation default capConstant capExponent).run
        (((source, registry), pre), known) =
      let updated :=
        (sourcePaidSuccessorIncrementalRayProgram P L fallback
          operation capConstant capExponent).run
            ((source, registry), pre)
      (updated.1,
        (updated.2,
          (firstCachedTypeProgram d).run
            (((boundedLabelProgram d).run updated.2).getD
              default, known))) := by
  rfl

/-- A supported physical query is the typed finite-type registry
transition followed by its cache lookup. In particular the queried
name is a real `Fin d` name, not the fallback used for malformed
physical indices. -/
theorem sourcePaidSuccessorAdaptiveRayQueryProgram_typed
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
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
            source.val.2.length (pre ++ [colour])))
    (source : SourcePaidPacketStackSource P L fallback operation)
    (hcount :
      (sourcePaidSuccessorPrefixArity P L fallback operation
        source + 1) + source.val.2.length =
          source.val.1.val.variableCount)
    (registry : ActualMarginalRayRegistry P
      (originalSplitMarginal P L
        (source.val.1, source.val.2.length) hcount))
    (pre : Fin (sourcePaidSuccessorPrefixArity P L fallback
      operation source) → Fin d)
    (hnonzero : nonplanarRowVector
      (originalSplitMarginal P L
        (source.val.1, source.val.2.length) hcount)
      pre ≠ 0)
    (known : List (List (Fin d))) :
    let updated := registry.register P L hfinite
      (originalSplitMarginal P L
        (source.val.1, source.val.2.length) hcount)
      (originalSplitMarginal_realizable P L
        (source.val.1, source.val.2.length) hcount)
      pre hnonzero
    (sourcePaidSuccessorAdaptiveRayQueryProgram P L fallback
      operation default capConstant capExponent).run
        (((source, registry.rows.map List.ofFn),
          List.ofFn pre), known) =
      (updated.1.rows.map List.ofFn,
        (updated.2.val,
          (firstCachedTypeProgram d).run
            (updated.2, known))) := by
  rw [sourcePaidSuccessorAdaptiveRayQueryProgram_run]
  rw [sourcePaidSuccessorIncrementalRayProgram_typed P L
    hfinite fallback operation capConstant capExponent hexact
      source hcount registry pre hnonzero]
  simp only [boundedLabelProgram_of_fin,
    Option.getD_some]

end SymPlGH.Problem.CaiChen
