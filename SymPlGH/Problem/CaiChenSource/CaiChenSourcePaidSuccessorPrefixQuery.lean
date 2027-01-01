module

public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidSuccessorAdaptiveRayQuery
public import SymPlGH.Problem.CaiChen.CaiChenPrefixExtensionProgram
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.SumInject
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptiveGuardedPrefixQuery

/-!
# Runtime successor query from a physical prefix

The packet stack is retained while a Mal'tsev support frame supplies
one complete extension of a requested prefix. The adaptive ray query
then registers that extension's exact weighted row and searches the
cache at the requested prefix length.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Complexity.Structured

abbrev F_caiChenSourcePaidSuccessorPrefixQuery (d : ℕ) := finBitEncoding d
abbrev Row_caiChenSourcePaidSuccessorPrefixQuery (d : ℕ) := listBitEncoding (F_caiChenSourcePaidSuccessorPrefixQuery d)
abbrev Rows_caiChenSourcePaidSuccessorPrefixQuery (d : ℕ) := listBitEncoding (Row_caiChenSourcePaidSuccessorPrefixQuery d)
abbrev CaiChenSourcePaidSuccessorPrefixQuery.Frame (d : ℕ) :=
  prodBitEncoding (listBitEncoding unitBitEncoding) (Rows_caiChenSourcePaidSuccessorPrefixQuery d)
open CaiChenSourcePaidSuccessorPrefixQuery
abbrev CaiChenSourcePaidSuccessorPrefixQuery.Cache (d : ℕ) := listBitEncoding (Rows_caiChenSourcePaidSuccessorPrefixQuery d)
noncomputable abbrev CaiChenSourcePaidSuccessorPrefixQuery.Registry {d : ℕ}
    (P : Presentation d) :=
  listBitEncoding (listBitEncoding P.bitEncoding)
noncomputable abbrev StackSource {d : ℕ}
    (P : Presentation d) (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :=
  sourcePaidPacketStackSourceEncoding P L fallback operation
noncomputable abbrev CaiChenSourcePaidSuccessorPrefixQuery.Request {d : ℕ}
    (P : Presentation d) (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :=
  prodBitEncoding (StackSource P L fallback operation)
    (prodBitEncoding (Frame d) (Row_caiChenSourcePaidSuccessorPrefixQuery d))
noncomputable abbrev Input_caiChenSourcePaidSuccessorPrefixQuery {d : ℕ}
    (P : Presentation d) (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :=
  prodBitEncoding
    (prodBitEncoding (Request P L fallback operation)
      (Cache d)) (Registry P)
noncomputable abbrev CaiChenSourcePaidSuccessorPrefixQuery.Answer {d : ℕ}
    (P : Presentation d) :=
  prodBitEncoding (optionBitEncoding (Row_caiChenSourcePaidSuccessorPrefixQuery d))
    (prodBitEncoding (Registry P)
      (prodBitEncoding natBitEncoding
        (optionBitEncoding (Row_caiChenSourcePaidSuccessorPrefixQuery d))))
abbrev CaiChenSourcePaidSuccessorPrefixQuery.InputValue {d : ℕ}
    (P : Presentation d) (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :=
  (((SourcePaidPacketStackSource P L fallback operation ×
    ((List Unit × List (List (Fin d))) × List (Fin d))) ×
      List (List (List (Fin d)))) × List (List P.K))
abbrev CaiChenSourcePaidSuccessorPrefixQuery.AnswerValue {d : ℕ} (P : Presentation d) :=
  Option (List (Fin d)) ×
    (List (List P.K) ×
      (ℕ × Option (List (Fin d))))

/-- Complete one physical prefix and query its weighted successor
ray against the mutable registry and one physical cache level. -/
noncomputable def sourcePaidSuccessorPrefixQueryProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (default : Fin d)
    (capConstant capExponent : ℕ) :
    Program
      (((SourcePaidPacketStackSource P L fallback operation ×
          ((List Unit × List (List (Fin d))) ×
            List (Fin d))) ×
        List (List (List (Fin d)))) × List (List P.K))
      (Option (List (Fin d)) ×
        (List (List P.K) ×
          (ℕ × Option (List (Fin d)))))
      (Input_caiChenSourcePaidSuccessorPrefixQuery P L fallback operation) (Answer P) := by
  let Source := StackSource P L fallback operation
  let Req := Request P L fallback operation
  let In := Input_caiChenSourcePaidSuccessorPrefixQuery P L fallback operation
  let RowE := Row_caiChenSourcePaidSuccessorPrefixQuery d
  let FrameE := Frame d
  let CacheE := Cache d
  let RegistryE := Registry P
  let Pay := prodBitEncoding Req CacheE
  let request : Program _ _ In Req :=
    (projectFirst Req CacheE).comp
      (projectFirst Pay RegistryE)
  let base : Program _ (SourcePaidPacketStackSource P L
      fallback operation) In Source :=
    (projectFirst Source (prodBitEncoding FrameE RowE)).comp
      request
  let frameAndPrefix : Program _
      ((List Unit × List (List (Fin d))) × List (Fin d))
      In (prodBitEncoding FrameE RowE) :=
    (projectSecond Source (prodBitEncoding FrameE RowE)).comp
      request
  let pre : Program _ (List (Fin d)) In RowE :=
    (projectSecond FrameE RowE).comp frameAndPrefix
  let cache : Program _ (List (List (List (Fin d))))
      In CacheE :=
    (projectSecond Req CacheE).comp
      (projectFirst Pay RegistryE)
  let registry : Program _ (List (List P.K)) In RegistryE :=
    projectSecond Pay RegistryE
  let extension : Program _ (Option (List (Fin d))) In
      (optionBitEncoding RowE) :=
    (prefixExtensionProgram d default operation).comp
      frameAndPrefix
  let fullRow : Program _ (List (Fin d)) In RowE :=
    (optionGetD RowE []).comp extension
  let level : Program _ ℕ In natBitEncoding :=
    (lengthFramedList (F_caiChenSourcePaidSuccessorPrefixQuery d)).comp pre
  let known : Program _ (List (List (Fin d))) In (Rows_caiChenSourcePaidSuccessorPrefixQuery d) :=
    (selectFramedListGetD (Rows_caiChenSourcePaidSuccessorPrefixQuery d) []).comp
      (level.fanout cache)
  let query : Program _ (List (List P.K) ×
      (ℕ × Option (List (Fin d)))) In
      (prodBitEncoding RegistryE
        (prodBitEncoding natBitEncoding
          (optionBitEncoding RowE))) :=
    (sourcePaidSuccessorAdaptiveRayQueryProgram P L
      fallback operation default capConstant capExponent).comp
        (((base.fanout registry).fanout fullRow).fanout known)
  exact extension.fanout query

/-- The successor prefix query program answers a query from a physical prefix using the stored
    stack. -/
@[simp] theorem sourcePaidSuccessorPrefixQueryProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (default : Fin d)
    (capConstant capExponent : ℕ)
    (source : SourcePaidPacketStackSource P L fallback operation)
    (markers : List Unit)
    (rows : List (List (Fin d)))
    (pre : List (Fin d))
    (cache : List (List (List (Fin d))))
    (registry : List (List P.K)) :
    (sourcePaidSuccessorPrefixQueryProgram P L fallback
      operation default capConstant capExponent).run
        (((source, ((markers, rows), pre)), cache), registry) =
      let extension :=
        (prefixExtensionProgram d default operation).run
          ((markers, rows), pre)
      (extension,
        (sourcePaidSuccessorAdaptiveRayQueryProgram P L
          fallback operation default capConstant capExponent).run
            (((source, registry), extension.getD []),
              cache[pre.length]?.getD [])) := by
  rfl

/-- A supported physical prefix is completed to a supported full
tuple. Its query then performs the typed finite-type ray update.
This is one local step of the source-paid adaptive search. -/
theorem sourcePaidSuccessorPrefixQueryProgram_typed
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (default : Fin d)
    (hmalTsev : IsMalTsev operation)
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
    (hpreserves : PreservesRelation operation
      (SourcePaidSuccessorRowSupported P L fallback operation
        source))
    (markers : List Unit)
    (hlen : markers.length =
      sourcePaidSuccessorPrefixArity P L fallback operation
        source)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows,
      row.length = sourcePaidSuccessorPrefixArity P L fallback
        operation source)
    (hframe : MalTsevFrame
      (SourcePaidSuccessorRowSupported P L fallback operation
        source)
      (fun tuple => List.ofFn tuple ∈ rows))
    (pre : List (Fin d))
    (target : Fin (sourcePaidSuccessorPrefixArity P L fallback
      operation source) → Fin d)
    (hsupported : SourcePaidSuccessorRowSupported P L
      fallback operation source target)
    (hpre : (List.ofFn target).take pre.length = pre)
    (cache : List (List (List (Fin d))))
    (registry : ActualMarginalRayRegistry P
      (originalSplitMarginal P L
        (source.val.1, source.val.2.length) hcount)) :
    ∃ fullRow : List (Fin d),
      ∃ tuple : Fin (sourcePaidSuccessorPrefixArity P L
        fallback operation source) → Fin d,
      ∃ htuple : nonplanarRowVector
        (originalSplitMarginal P L
          (source.val.1, source.val.2.length) hcount)
        tuple ≠ 0,
        let updated := registry.register P L hfinite
          (originalSplitMarginal P L
            (source.val.1, source.val.2.length) hcount)
          (originalSplitMarginal_realizable P L
            (source.val.1, source.val.2.length) hcount)
          tuple htuple
        (sourcePaidSuccessorPrefixQueryProgram P L fallback
          operation default capConstant capExponent).run
            (((source, ((markers, rows), pre)), cache),
              registry.rows.map List.ofFn) =
          (some fullRow,
            (updated.1.rows.map List.ofFn,
              (updated.2.val,
                (firstCachedTypeProgram d).run
                  (updated.2,
                    cache[pre.length]?.getD [])))) ∧
        List.ofFn tuple = fullRow ∧
        fullRow.take pre.length = pre := by
  obtain ⟨fullRow, hfullRow⟩ :=
    prefixExtensionProgram_complete default operation
      hmalTsev
      (SourcePaidSuccessorRowSupported P L fallback operation
        source)
      hpreserves markers hlen rows hrows hframe
      pre target hsupported hpre
  obtain ⟨hrowLength, hsupport, hrowPrefix⟩ :=
    prefixExtensionProgram_sound default operation
      hmalTsev
      (SourcePaidSuccessorRowSupported P L fallback operation
        source)
      hpreserves markers hlen rows hrows hframe
      pre target hpre fullRow hfullRow
  let tuple := malTsevRowTuple default
    (sourcePaidSuccessorPrefixArity P L fallback operation
      source) fullRow
  have hprinted : List.ofFn tuple = fullRow :=
    malTsevRowTuple_ofFn default fullRow hrowLength
  have hnonzero : nonplanarRowVector
      (originalSplitMarginal P L
        (source.val.1, source.val.2.length) hcount)
      tuple ≠ 0 := by
    change sourcePaidSuccessorRowValue P L fallback operation
      source tuple ≠ 0 at hsupport
    exact (originalSplitMarginal_row P L
      (source.val.1, source.val.2.length) hcount tuple).symm ▸
        hsupport
  refine ⟨fullRow, tuple, hnonzero, ?_, hprinted,
    hrowPrefix⟩
  simp only [sourcePaidSuccessorPrefixQueryProgram_run,
    hfullRow, Option.getD_some]
  rw [← hprinted]
  exact congrArg (fun result =>
      (some (List.ofFn tuple), result))
    (sourcePaidSuccessorAdaptiveRayQueryProgram_typed
      P L hfinite fallback operation default capConstant
      capExponent hexact source hcount registry tuple
      hnonzero (cache[pre.length]?.getD []))

/-- Route unsupported prefixes to a literal absence answer without
running the exact weighted row printer. The physical prefix extension
decides which branch executes. -/
noncomputable def sourcePaidSuccessorPrefixGuardPacketProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (default : Fin d) :
    Program (InputValue P L fallback operation)
      (InputValue P L fallback operation ⊕ AnswerValue P)
      (Input_caiChenSourcePaidSuccessorPrefixQuery P L fallback operation)
      (sumBitEncoding (Input_caiChenSourcePaidSuccessorPrefixQuery P L fallback operation)
        (Answer P)) := by
  let S := Input_caiChenSourcePaidSuccessorPrefixQuery P L fallback operation
  let A := Answer P
  let RegistryE := Registry P
  let R := Row_caiChenSourcePaidSuccessorPrefixQuery d
  let Req := Request P L fallback operation
  let Pay := prodBitEncoding Req (Cache d)
  let registry : Program _ (List (List P.K)) S RegistryE :=
    projectSecond Pay RegistryE
  let noAnswer : Program _ (AnswerValue P) S A :=
    (constant S (optionBitEncoding R) none).fanout
      (registry.fanout
        (constant S
          (prodBitEncoding natBitEncoding
            (optionBitEncoding R)) (0, none)))
  let yes : Program _ _ S (sumBitEncoding S A) :=
    (sumInl S A).comp (Program.identity S)
  let no : Program _ _ S (sumBitEncoding S A) :=
    (sumInr S A).comp noAnswer
  let request : Program _ _ S Req :=
    (projectFirst Req (Cache d)).comp
      (projectFirst Pay RegistryE)
  let frameAndPrefix : Program _
      ((List Unit × List (List (Fin d))) × List (Fin d))
      S (prodBitEncoding (Frame d) R) :=
    (projectSecond (StackSource P L fallback operation)
      (prodBitEncoding (Frame d) R)).comp request
  let flag : Program _ Bool S boolBitEncoding :=
    (optionIsSome R).comp
      ((prefixExtensionProgram d default operation).comp
        frameAndPrefix)
  exact (selectByBool (sumBitEncoding S A)).comp
    (flag.fanout (yes.fanout no))

/-- The prefix guard packet dispatches on whether the prefix query applies. -/
@[simp] theorem sourcePaidSuccessorPrefixGuardPacketProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (default : Fin d)
    (source : InputValue P L fallback operation) :
    (sourcePaidSuccessorPrefixGuardPacketProgram P L
      fallback operation default).run source =
      if ((prefixExtensionProgram d default operation).run
        source.1.1.2).isSome
      then Sum.inl source
      else Sum.inr (none, (source.2, (0, none))) := by
  rfl

/-- The selected branch invokes the source-paid weighted query only
when the physical support-frame extension exists. -/
noncomputable def sourcePaidSuccessorGuardedPrefixQueryProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (default : Fin d)
    (capConstant capExponent : ℕ) :
    Program (InputValue P L fallback operation)
      (AnswerValue P)
      (Input_caiChenSourcePaidSuccessorPrefixQuery P L fallback operation) (Answer P) :=
  (SymPlGH.Complexity.TM2TaggedSkipFalse.program
    (Input_caiChenSourcePaidSuccessorPrefixQuery P L fallback operation) (Answer P)
    (sourcePaidSuccessorPrefixQueryProgram P L fallback
      operation default capConstant capExponent)).comp
      (sourcePaidSuccessorPrefixGuardPacketProgram P L
        fallback operation default)

/-- The guarded prefix query program runs the query when the guard holds. -/
@[simp] theorem sourcePaidSuccessorGuardedPrefixQueryProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (default : Fin d)
    (capConstant capExponent : ℕ)
    (source : InputValue P L fallback operation) :
    (sourcePaidSuccessorGuardedPrefixQueryProgram P L
      fallback operation default capConstant capExponent).run
        source =
      if ((prefixExtensionProgram d default operation).run
        source.1.1.2).isSome
      then (sourcePaidSuccessorPrefixQueryProgram P L
        fallback operation default capConstant capExponent).run
          source
      else (none, (source.2, (0, none))) := by
  change
    (SymPlGH.Complexity.TM2TaggedSkipFalse.program
      (Input_caiChenSourcePaidSuccessorPrefixQuery P L fallback operation) (Answer P)
      (sourcePaidSuccessorPrefixQueryProgram P L fallback
        operation default capConstant capExponent)).run
      ((sourcePaidSuccessorPrefixGuardPacketProgram P L
        fallback operation default).run source) = _
  rw [sourcePaidSuccessorPrefixGuardPacketProgram_run]
  by_cases h : ((prefixExtensionProgram d default operation).run
      source.1.1.2).isSome = true
  · simp only [h, ite_true,
      SymPlGH.Complexity.TM2TaggedSkipFalse.program_run_inl]
  · simp [h,
      SymPlGH.Complexity.TM2TaggedSkipFalse.program_run_inr]

/-- A failed support-frame extension leaves the physical registry
unchanged and never enters the weighted row query. -/
theorem sourcePaidSuccessorGuardedPrefixQueryProgram_unsupported
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (default : Fin d)
    (capConstant capExponent : ℕ)
    (source : InputValue P L fallback operation)
    (hnone : (prefixExtensionProgram d default operation).run
      source.1.1.2 = none) :
    (sourcePaidSuccessorGuardedPrefixQueryProgram P L
      fallback operation default capConstant capExponent).run
        source = (none, (source.2, (0, none))) := by
  rw [sourcePaidSuccessorGuardedPrefixQueryProgram_run]
  simp [hnone]

/-- A successful physical extension selects precisely the adaptive
weighted query, including its append-only ray-registry update. -/
theorem sourcePaidSuccessorGuardedPrefixQueryProgram_supported
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (default : Fin d)
    (capConstant capExponent : ℕ)
    (source : InputValue P L fallback operation)
    (hsome : (prefixExtensionProgram d default operation).run
      source.1.1.2 ≠ none) :
    (sourcePaidSuccessorGuardedPrefixQueryProgram P L
      fallback operation default capConstant capExponent).run
        source =
      (sourcePaidSuccessorPrefixQueryProgram P L fallback
        operation default capConstant capExponent).run source := by
  rw [sourcePaidSuccessorGuardedPrefixQueryProgram_run]
  cases h : (prefixExtensionProgram d default operation).run
      source.1.1.2 with
  | none => exact False.elim (hsome h)
  | some _ => rfl

end SymPlGH.Problem.CaiChen
