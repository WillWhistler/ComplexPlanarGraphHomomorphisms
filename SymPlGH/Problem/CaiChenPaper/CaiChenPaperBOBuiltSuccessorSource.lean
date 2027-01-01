module

public import SymPlGH.Problem.CaiChen.CaiChenBuiltSourcePaidSuccessorSource
public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOSourcePaidTopLowerFrame
public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOLowerMarkers

/-!
# Paper-BO source-paid successor frame

The runtime input is the checked CSP and its completed packet stack.
The machine reads the literal top record, while the BO provenance,
positive depth and next-split bound are proof-only.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

private theorem checkedMarginal_congr_suffix
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (input : CheckedRawCSP L)
    (front first second : ℕ)
    (heq : first = second)
    (hfirst : front + first = input.val.variableCount)
    (hsecond : front + second = input.val.variableCount) :
    input.val.nonplanarMarginal L input.property front first
        hfirst =
      input.val.nonplanarMarginal L input.property front second
        hsecond := by
  subst second
  rfl

/-- A completed source-paid stack positioned at a positive successor
split. Its extra proofs have no encoded payload. -/
def IsPaperBOBuiltSourcePaidSuccessorSource
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPaperPurifiedBO P L)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (source : SourcePaidPacketStackSource P L fallback
      operation) : Prop :=
  IsPaperBOSourceBuiltPacketStack P L hBO fallback operation
      hmalTsev source.val.1 source.val.2 ∧
    0 < source.val.2.length ∧
    source.val.2.length + 1 ≤
      source.val.1.val.variableCount

/-- Source-paid successor frames under the paper's purified BO hypothesis. -/
abbrev PaperBOBuiltSourcePaidSuccessorSource
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPaperPurifiedBO P L)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation) :=
  {source : SourcePaidPacketStackSource P L fallback
      operation //
    IsPaperBOBuiltSourcePaidSuccessorSource P L hBO fallback
      operation hmalTsev source}

/-- The bit encoding of `PaperBOBuiltSourcePaidSuccessorSource P L hBO fallback operation
    hmalTsev`. -/
noncomputable abbrev paperBOBuiltSourcePaidSuccessorSourceEncoding
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPaperPurifiedBO P L)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation) :
    BitEncoding (PaperBOBuiltSourcePaidSuccessorSource P L hBO
      fallback operation hmalTsev) :=
  BitEncoding.restrict
    (sourcePaidPacketStackSourceEncoding P L fallback operation)
    (IsPaperBOBuiltSourcePaidSuccessorSource P L hBO fallback
      operation hmalTsev)

/-- The fixed runtime program carries the unchanged checked CSP and
packet stack beside the lower support frame printed from its top
record. -/
noncomputable def paperBOBuiltSourcePaidSuccessorFrameProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPaperPurifiedBO P L)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (default : OriginalMarginalPacketRecord P L) :
    Program
      (PaperBOBuiltSourcePaidSuccessorSource P L hBO fallback
        operation hmalTsev)
      (SourcePaidPacketStackSource P L fallback operation ×
        SplitLocalClassState d)
      (paperBOBuiltSourcePaidSuccessorSourceEncoding P L hBO
        fallback operation hmalTsev)
      (prodBitEncoding
        (sourcePaidPacketStackSourceEncoding P L fallback
          operation)
        (splitLocalClassStateEncoding d)) :=
  (sourcePaidBuiltLowerTypeSearchSourceProgram P L fallback
    operation default).comp
      (Program.eraseSubtype
        (sourcePaidPacketStackSourceEncoding P L fallback
          operation)
        (IsPaperBOBuiltSourcePaidSuccessorSource P L hBO fallback
          operation hmalTsev))

/-- Under the paper's Block Orthogonality, the successor frame program computes the source-paid
    successor frame. -/
@[simp] theorem paperBOBuiltSourcePaidSuccessorFrameProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPaperPurifiedBO P L)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (default : OriginalMarginalPacketRecord P L)
    (source : PaperBOBuiltSourcePaidSuccessorSource P L hBO
      fallback operation hmalTsev) :
    (paperBOBuiltSourcePaidSuccessorFrameProgram P L hBO fallback
      operation hmalTsev default).run source =
      (source.val,
        ((sourcePaidStackRawLowerFrameProgram P L fallback
          operation default).run source.val.val).2) := by
  rfl

/-- The next marginal row is a genuine nonterminal split of the
original checked CSP. -/
theorem paperBOBuiltSourcePaidSuccessorSource_count
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPaperPurifiedBO P L)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (source : PaperBOBuiltSourcePaidSuccessorSource P L hBO
      fallback operation hmalTsev) :
    (sourcePaidSuccessorPrefixArity P L fallback operation
        source.val + 1) + source.val.val.2.length =
      source.val.val.1.val.variableCount := by
  have hroom := source.property.2.2
  dsimp only [sourcePaidSuccessorPrefixArity,
    originalMarginalPrefixArity]
  omega

/-- The one common operation preserves the actual supported rows
at the runtime successor split. -/
theorem paperBOBuiltSourcePaidSuccessorSource_preserves
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPaperPurifiedBO P L)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (hcommon : ∀ (n : ℕ)
      (relation : (Fin n → Fin d) → Prop),
      NonplanarPPRelation P L n relation →
        PreservesRelation operation relation)
    (source : PaperBOBuiltSourcePaidSuccessorSource P L hBO
      fallback operation hmalTsev) :
    PreservesRelation operation
      (SourcePaidSuccessorRowSupported P L fallback operation
        source.val) := by
  change PreservesRelation operation
    (OriginalMarginalRowSupported P L
      (source.val.val.1, source.val.val.2.length))
  exact originalMarginalRowSupported_preserves_of_commonOperation
    P L operation hcommon
      (source.val.val.1, source.val.val.2.length)
      (paperBOBuiltSourcePaidSuccessorSource_count P L hBO fallback
        operation hmalTsev source)

/-- The printed lower frame is tagged by the checked CSP and the
runtime stack length, rather than by a supplied marginal index. -/
theorem paperBOBuiltSourcePaidSuccessorFrameProgram_base
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPaperPurifiedBO P L)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (default : OriginalMarginalPacketRecord P L)
    (source : PaperBOBuiltSourcePaidSuccessorSource P L hBO
      fallback operation hmalTsev) :
    ((sourcePaidStackRawLowerFrameProgram P L fallback
      operation default).run source.val.val).1 =
      (source.val.val.1, source.val.val.2.length) :=
  sourcePaidStackRawLowerFrameProgram_base_of_paperBO P L hBO
    fallback operation hmalTsev default source.val.val.1
    source.val.val.2 source.property.1 source.property.2.1

/-- The literal marker count is the current successor prefix
arity. Its proof depends on stored-record provenance, not on a
separate runtime marker input. -/
theorem paperBOBuiltSourcePaidSuccessorFrameProgram_markers
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPaperPurifiedBO P L)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (default : OriginalMarginalPacketRecord P L)
    (source : PaperBOBuiltSourcePaidSuccessorSource P L hBO
      fallback operation hmalTsev) :
    ((paperBOBuiltSourcePaidSuccessorFrameProgram P L hBO
      fallback operation hmalTsev default).run source).2.1.length =
        sourcePaidSuccessorPrefixArity P L fallback operation
          source.val := by
  rw [paperBOBuiltSourcePaidSuccessorFrameProgram_run]
  exact sourcePaidStackRawLowerFrameProgram_markers_of_paperBO P L
    hBO fallback operation hmalTsev default
    source.val.val.1 source.val.val.2 source.property.1
    source.property.2.1 source.property.2.2

/-- Every printed support-frame row has exactly the successor
prefix width. -/
theorem paperBOBuiltSourcePaidSuccessorFrameProgram_rows_width
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPaperPurifiedBO P L)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (hcommon : ∀ (n : ℕ)
      (relation : (Fin n → Fin d) → Prop),
      NonplanarPPRelation P L n relation →
        PreservesRelation operation relation)
    (default : OriginalMarginalPacketRecord P L)
    (source : PaperBOBuiltSourcePaidSuccessorSource P L hBO
      fallback operation hmalTsev) :
    ∀ row ∈
      ((paperBOBuiltSourcePaidSuccessorFrameProgram P L hBO
        fallback operation hmalTsev default).run source).2.2,
      row.length =
        sourcePaidSuccessorPrefixArity P L fallback operation
          source.val := by
  rw [paperBOBuiltSourcePaidSuccessorFrameProgram_run]
  exact (sourcePaidStackRawLowerFrameProgram_frame_of_paperBO P L
    hBO fallback operation hmalTsev
    hcommon default source.val.val.1 source.val.val.2
    source.property.1 source.property.2.1
    source.property.2.2).1

/-- The physical frame has a fixed-language row bound measured in
the original checked CSP bytes, independently of stack depth. -/
theorem paperBOBuiltSourcePaidSuccessorFrameProgram_rows_le_source
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPaperPurifiedBO P L)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (hcommon : ∀ (n : ℕ)
      (relation : (Fin n → Fin d) → Prop),
      NonplanarPPRelation P L n relation →
        PreservesRelation operation relation)
    (default : OriginalMarginalPacketRecord P L)
    (source : PaperBOBuiltSourcePaidSuccessorSource P L hBO
      fallback operation hmalTsev) :
    ((paperBOBuiltSourcePaidSuccessorFrameProgram P L hBO
      fallback operation hmalTsev default).run source).2.2.length ≤
        expandedAmbientFrameRowBudget d
          ((checkedRawCSPBitEncoding L).size source.val.val.1) := by
  rw [paperBOBuiltSourcePaidSuccessorFrameProgram_run]
  exact sourcePaidStackRawLowerFrameProgram_rows_le_source_of_paperBO
    P L hBO fallback operation hmalTsev
    hcommon default source.val.val.1 source.val.val.2
    source.property.1 source.property.2.1
    source.property.2.2

/-- The printed rows form a common-prefix Mal'tsev frame for the
actual current marginal support. In particular, the constructor
does not assume an independently supplied support frame. -/
theorem paperBOBuiltSourcePaidSuccessorFrameProgram_frame
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPaperPurifiedBO P L)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (hcommon : ∀ (n : ℕ)
      (relation : (Fin n → Fin d) → Prop),
      NonplanarPPRelation P L n relation →
        PreservesRelation operation relation)
    (default : OriginalMarginalPacketRecord P L)
    (source : PaperBOBuiltSourcePaidSuccessorSource P L hBO
      fallback operation hmalTsev) :
    MalTsevFrame
      (SourcePaidSuccessorRowSupported P L fallback operation
        source.val)
      (fun tuple => List.ofFn tuple ∈
        ((paperBOBuiltSourcePaidSuccessorFrameProgram P L hBO
          fallback operation hmalTsev default).run source).2.2) := by
  let arity := sourcePaidSuccessorPrefixArity P L fallback
    operation source.val
  let lower := (sourcePaidStackRawLowerFrameProgram P L fallback
    operation default).run source.val.val
  have hroom : source.val.val.2.length + 1 ≤
      source.val.val.1.val.variableCount :=
    source.property.2.2
  have hnonempty : 0 < source.val.val.2.length :=
    source.property.2.1
  have hcount : (arity+1)+source.val.val.2.length =
      source.val.val.1.val.variableCount := by
    dsimp only [arity, sourcePaidSuccessorPrefixArity,
      originalMarginalPrefixArity]
    omega
  have hshape := sourcePaidStackRawLowerFrameProgram_frame_of_paperBO P L
    hBO fallback operation hmalTsev hcommon
    default source.val.val.1 source.val.val.2 source.property.1
    source.property.2.1 source.property.2.2
  have hcountNative : (arity+1)+
      ((source.val.val.2.length-1)+1) =
        source.val.val.1.val.variableCount := by omega
  have hnative := hshape.2 hcountNative
  have hlevel : source.val.val.2.length-1+1 =
      source.val.val.2.length := by omega
  have hMarginal :
      source.val.val.1.val.nonplanarMarginal L
        source.val.val.1.property (arity+1)
          (source.val.val.2.length-1+1) hcountNative =
      source.val.val.1.val.nonplanarMarginal L
        source.val.val.1.property (arity+1)
          source.val.val.2.length hcount := by
    exact checkedMarginal_congr_suffix P L source.val.val.1
      (arity+1) _ _ hlevel hcountNative hcount
  change MalTsevFrame
      (fun pre : Fin arity → Fin d =>
        nonplanarRowVector
          (source.val.val.1.val.nonplanarMarginal L
            source.val.val.1.property (arity+1)
              (source.val.val.2.length-1+1)
                hcountNative) pre ≠ 0)
      (fun pre => List.ofFn pre ∈ lower.2.2) at hnative
  rw [hMarginal] at hnative
  have hsupportEq :
      SourcePaidSuccessorRowSupported P L fallback operation
        source.val =
      (fun pre : Fin arity → Fin d =>
        nonplanarRowVector
          (source.val.val.1.val.nonplanarMarginal L
            source.val.val.1.property (arity+1)
              source.val.val.2.length hcount) pre ≠ 0) := by
    have hcount' :
        (originalMarginalPrefixArity P L
          (source.val.val.1, source.val.val.2.length) + 1) +
          source.val.val.2.length =
            source.val.val.1.val.variableCount := hcount
    funext pre
    simp only [SourcePaidSuccessorRowSupported,
      sourcePaidSuccessorRowValue,
      originalMarginalRowValue, dite_eq_left hcount']
    dsimp only [arity, sourcePaidSuccessorPrefixArity]
  rw [paperBOBuiltSourcePaidSuccessorFrameProgram_run]
  rw [hsupportEq]
  exact hnative

end SymPlGH.Problem.CaiChen
