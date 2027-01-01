module

public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidSuccessorBaseProjection
public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptivePhysicalNonterminalStep
public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptiveTerminalCacheMiss

/-!
# Source-paid adapter for physical adaptive resolvers

The terminal and nonterminal branch resolvers inspect the
support frame, physical cache, registry, and query answer. Their
public base field is the checked CSP and suffix. This adapter obtains
that field from the runtime packet stack, so the physical resolvers
can be reused after a source-paid weighted query.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- The source of an adaptive query. -/
abbrev SourcePaidAdaptiveQuerySource
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :=
  (((SourcePaidPacketStackSource P L fallback operation ×
      ((List Unit × List (List (Fin d))) × List (Fin d))) ×
    List (List (List (Fin d)))) × List (List P.K))

/-- The bit encoding of `SourcePaidAdaptiveQuerySource P L fallback operation`. -/
noncomputable abbrev sourcePaidAdaptiveQuerySourceEncoding
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :
    BitEncoding (SourcePaidAdaptiveQuerySource P L fallback
      operation) :=
  prodBitEncoding
    (prodBitEncoding
      (prodBitEncoding
        (sourcePaidPacketStackSourceEncoding P L fallback
          operation)
        (prodBitEncoding
          (prodBitEncoding (listBitEncoding unitBitEncoding)
            (listBitEncoding
              (listBitEncoding (finBitEncoding d))))
          (listBitEncoding (finBitEncoding d))))
      (listBitEncoding
        (listBitEncoding (listBitEncoding (finBitEncoding d)))))
    (listBitEncoding (listBitEncoding P.bitEncoding))

/-- The answer to an adaptive query: an optional prefix and field rows. -/
abbrev SourcePaidAdaptiveQueryAnswer
    {d : ℕ} (P : Presentation d) :=
  Option (List (Fin d)) ×
    (List (List P.K) ×
      (ℕ × Option (List (Fin d))))

/-- The bit encoding of `SourcePaidAdaptiveQueryAnswer P`. -/
noncomputable abbrev sourcePaidAdaptiveQueryAnswerEncoding
    {d : ℕ} (P : Presentation d) :
    BitEncoding (SourcePaidAdaptiveQueryAnswer P) :=
  prodBitEncoding
    (optionBitEncoding (listBitEncoding (finBitEncoding d)))
    (prodBitEncoding
      (listBitEncoding (listBitEncoding P.bitEncoding))
      (prodBitEncoding natBitEncoding
        (optionBitEncoding
          (listBitEncoding (finBitEncoding d)))))

abbrev OriginalQuerySource
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d) :=
  ((((CheckedRawCSP L × ℕ) ×
      ((List Unit × List (List (Fin d))) × List (Fin d))) ×
    List (List (List (Fin d)))) × List (List P.K))

noncomputable abbrev originalQuerySourceEncoding
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d) :
    BitEncoding (OriginalQuerySource P L) :=
  prodBitEncoding
    (prodBitEncoding
      (prodBitEncoding
        (prodBitEncoding (checkedRawCSPBitEncoding L)
          natBitEncoding)
        (prodBitEncoding
          (prodBitEncoding (listBitEncoding unitBitEncoding)
            (listBitEncoding
              (listBitEncoding (finBitEncoding d))))
          (listBitEncoding (finBitEncoding d))))
      (listBitEncoding
        (listBitEncoding (listBitEncoding (finBitEncoding d)))))
    (listBitEncoding (listBitEncoding P.bitEncoding))

/-- Retain the physical request and mutable fields while deriving
the old resolver's public base from the runtime stack. -/
noncomputable def sourcePaidAdaptiveQueryResolverSourceProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :
    Program (SourcePaidAdaptiveQuerySource P L fallback operation)
      (OriginalQuerySource P L)
      (sourcePaidAdaptiveQuerySourceEncoding P L fallback
        operation)
      (originalQuerySourceEncoding P L) := by
  let Source := sourcePaidPacketStackSourceEncoding P L fallback
    operation
  let Base := prodBitEncoding (checkedRawCSPBitEncoding L)
    natBitEncoding
  let Frame := prodBitEncoding
    (listBitEncoding unitBitEncoding)
    (listBitEncoding (listBitEncoding (finBitEncoding d)))
  let Row := listBitEncoding (finBitEncoding d)
  let FramePre := prodBitEncoding Frame Row
  let Cache := listBitEncoding
    (listBitEncoding (listBitEncoding (finBitEncoding d)))
  let Registry := listBitEncoding (listBitEncoding P.bitEncoding)
  let Req := prodBitEncoding Source FramePre
  let Pay := prodBitEncoding Req Cache
  let In := sourcePaidAdaptiveQuerySourceEncoding P L fallback
    operation
  let payload : Program _ _ In Pay :=
    projectFirst Pay Registry
  let request : Program _ _ In Req :=
    (projectFirst Req Cache).comp payload
  let source : Program _ (SourcePaidPacketStackSource P L
      fallback operation) In Source :=
    (projectFirst Source FramePre).comp request
  let framePre : Program _
      ((List Unit × List (List (Fin d))) × List (Fin d))
      In FramePre :=
    (projectSecond Source FramePre).comp request
  let base : Program _ (CheckedRawCSP L × ℕ) In Base :=
    (sourcePaidSuccessorBaseProgram P L fallback operation).comp
      source
  let cache : Program _ (List (List (List (Fin d))))
      In Cache := (projectSecond Req Cache).comp payload
  let registry : Program _ (List (List P.K)) In Registry :=
    projectSecond Pay Registry
  exact ((base.fanout framePre).fanout cache).fanout registry

/-- The resolver source program projects the source-paid state to the query resolver input. -/
@[simp] theorem sourcePaidAdaptiveQueryResolverSourceProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (source : SourcePaidAdaptiveQuerySource P L fallback
      operation) :
    (sourcePaidAdaptiveQueryResolverSourceProgram P L fallback
      operation).run source =
    (((((source.1.1.1.val.1,
        source.1.1.1.val.2.length), source.1.1.2),
      source.1.2), source.2)) := by
  rfl

/-- Reuse the physical nonterminal resolver after the source-paid
weighted query. The resolver sees the derived public base; its
registry, cache, frame, and answer are the actual physical words. -/
noncomputable def sourcePaidAdaptiveNonterminalResolveProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (default : Fin d) :
    Program
      ((SourcePaidAdaptiveQuerySource P L fallback operation ×
          (List (PhysicalTypeStackFrame d) × List (Fin d))) ×
        SourcePaidAdaptiveQueryAnswer P)
      (AdaptivePhysicalSearchState P)
      (prodBitEncoding
        (prodBitEncoding
          (sourcePaidAdaptiveQuerySourceEncoding P L fallback
            operation)
          (prodBitEncoding (physicalTypeStackEncoding d)
            (listBitEncoding (finBitEncoding d))))
        (sourcePaidAdaptiveQueryAnswerEncoding P))
      (adaptivePhysicalSearchStateEncoding P) := by
  let Source := sourcePaidAdaptiveQuerySourceEncoding P L fallback
    operation
  let StackLast := prodBitEncoding (physicalTypeStackEncoding d)
    (listBitEncoding (finBitEncoding d))
  let Answer := sourcePaidAdaptiveQueryAnswerEncoding P
  let In := prodBitEncoding (prodBitEncoding Source StackLast)
    Answer
  let source : Program _ (SourcePaidAdaptiveQuerySource P L
      fallback operation) In Source :=
    (projectFirst Source StackLast).comp
      (projectFirst (prodBitEncoding Source StackLast) Answer)
  let stackLast : Program _
      (List (PhysicalTypeStackFrame d) × List (Fin d))
      In StackLast :=
    (projectSecond Source StackLast).comp
      (projectFirst (prodBitEncoding Source StackLast) Answer)
  let answer : Program _ (SourcePaidAdaptiveQueryAnswer P)
      In Answer :=
    projectSecond (prodBitEncoding Source StackLast) Answer
  exact (publicAdaptivePhysicalNonterminalResolveProgram P L
    default operation).comp
      ((((sourcePaidAdaptiveQueryResolverSourceProgram P L
        fallback operation).comp source).fanout stackLast).fanout
          answer)

/-- The source-paid nonterminal resolve program runs the public physical nonterminal resolve
    program on the resolver source computed from the query source. -/
@[simp] theorem sourcePaidAdaptiveNonterminalResolveProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (default : Fin d)
    (source : SourcePaidAdaptiveQuerySource P L fallback
      operation)
    (stackLast : List (PhysicalTypeStackFrame d) ×
      List (Fin d))
    (answer : SourcePaidAdaptiveQueryAnswer P) :
    (sourcePaidAdaptiveNonterminalResolveProgram P L fallback
      operation default).run ((source, stackLast), answer) =
    (publicAdaptivePhysicalNonterminalResolveProgram P L
      default operation).run
        (((sourcePaidAdaptiveQueryResolverSourceProgram P L
          fallback operation).run source, stackLast), answer) := by
  rfl

/-- Reuse the physical terminal cache-hit/miss resolver after a
source-paid query. A support guard must still handle absent physical
extensions before this resolver is entered. -/
noncomputable def sourcePaidAdaptiveTerminalResolveProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (default : Fin d) :
    Program
      (SourcePaidAdaptiveQuerySource P L fallback operation ×
        SourcePaidAdaptiveQueryAnswer P)
      (List (List P.K) ×
        (List (List (List (Fin d))) × List (Fin d)))
      (prodBitEncoding
        (sourcePaidAdaptiveQuerySourceEncoding P L fallback
          operation)
        (sourcePaidAdaptiveQueryAnswerEncoding P))
      (prodBitEncoding
        (listBitEncoding (listBitEncoding P.bitEncoding))
        (prodBitEncoding
          (listBitEncoding
            (listBitEncoding
              (listBitEncoding (finBitEncoding d))))
          (listBitEncoding (finBitEncoding d)))) := by
  let Source := sourcePaidAdaptiveQuerySourceEncoding P L fallback
    operation
  let Answer := sourcePaidAdaptiveQueryAnswerEncoding P
  let In := prodBitEncoding Source Answer
  let source : Program _ (SourcePaidAdaptiveQuerySource P L
      fallback operation) In Source :=
    projectFirst Source Answer
  let answer : Program _ (SourcePaidAdaptiveQueryAnswer P)
      In Answer :=
    projectSecond Source Answer
  exact (publicAdaptiveTerminalResolvedQueryProgram P L
    default).comp
      (((sourcePaidAdaptiveQueryResolverSourceProgram P L
        fallback operation).comp source).fanout answer)

/-- The terminal resolve program resolves a terminal query from the source-paid state. -/
@[simp] theorem sourcePaidAdaptiveTerminalResolveProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (default : Fin d)
    (source : SourcePaidAdaptiveQuerySource P L fallback
      operation)
    (answer : SourcePaidAdaptiveQueryAnswer P) :
    (sourcePaidAdaptiveTerminalResolveProgram P L fallback
      operation default).run (source, answer) =
    (publicAdaptiveTerminalResolvedQueryProgram P L
      default).run
        ((sourcePaidAdaptiveQueryResolverSourceProgram P L
          fallback operation).run source, answer) := by
  rfl

end SymPlGH.Problem.CaiChen
