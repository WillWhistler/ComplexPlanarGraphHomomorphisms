module

public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptiveCertifiedCallTrace
public import SymPlGH.Complexity.Structured.FramedListAllBool

/-!
# Source-paid terminal adaptive cache miss

At a full supported prefix, the adaptive query has already
registered its weighted ray. Its returned numeric name determines
the singleton exact type row. This concrete miss continuation
inserts that row without a recursive completion client. It is a
total structured program on the public CSP source, registry, and
physical cache. Its exactness is stated under the actual supported
terminal and cache-miss hypotheses below.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

abbrev F_caiChenAdaptiveTerminalCacheMiss (d : ℕ) := finBitEncoding d
abbrev Row_caiChenAdaptiveTerminalCacheMiss (d : ℕ) := listBitEncoding (F_caiChenAdaptiveTerminalCacheMiss d)
abbrev Rows_caiChenAdaptiveTerminalCacheMiss (d : ℕ) := listBitEncoding (Row_caiChenAdaptiveTerminalCacheMiss d)
abbrev CaiChenAdaptiveTerminalCacheMiss.Cache (d : ℕ) := listBitEncoding (Rows_caiChenAdaptiveTerminalCacheMiss d)
open CaiChenAdaptiveTerminalCacheMiss
abbrev CaiChenAdaptiveTerminalCacheMiss.Frame (d : ℕ) :=
  prodBitEncoding (listBitEncoding unitBitEncoding)
    (Rows_caiChenAdaptiveTerminalCacheMiss d)
noncomputable abbrev CaiChenAdaptiveTerminalCacheMiss.Registry {d : ℕ}
    (P : Presentation d) :=
  listBitEncoding (listBitEncoding P.bitEncoding)
noncomputable abbrev Base_caiChenAdaptiveTerminalCacheMiss {d : ℕ}
    (P : Presentation d)
    (L : WeightedLanguage P.K d) :=
  prodBitEncoding (checkedRawCSPBitEncoding L)
    natBitEncoding
noncomputable abbrev CaiChenAdaptiveTerminalCacheMiss.Request {d : ℕ}
    (P : Presentation d)
    (L : WeightedLanguage P.K d) :=
  prodBitEncoding (Base_caiChenAdaptiveTerminalCacheMiss P L)
    (prodBitEncoding (Frame d) (Row_caiChenAdaptiveTerminalCacheMiss d))
noncomputable abbrev CaiChenAdaptiveTerminalCacheMiss.Source {d : ℕ}
    (P : Presentation d)
    (L : WeightedLanguage P.K d) :=
  prodBitEncoding
    (prodBitEncoding (Request P L) (Cache d))
    (Registry P)
noncomputable abbrev CaiChenAdaptiveTerminalCacheMiss.Answer {d : ℕ}
    (P : Presentation d) :=
  prodBitEncoding (optionBitEncoding (Row_caiChenAdaptiveTerminalCacheMiss d))
    (prodBitEncoding (Registry P)
      (prodBitEncoding natBitEncoding
        (optionBitEncoding (Row_caiChenAdaptiveTerminalCacheMiss d))))
noncomputable abbrev CaiChenAdaptiveTerminalCacheMiss.BranchInput {d : ℕ}
    (P : Presentation d)
    (L : WeightedLanguage P.K d) :=
  prodBitEncoding (Source P L) (Answer P)
noncomputable abbrev CaiChenAdaptiveTerminalCacheMiss.Result {d : ℕ}
    (P : Presentation d) :=
  prodBitEncoding (Registry P)
    (prodBitEncoding (Cache d) (Row_caiChenAdaptiveTerminalCacheMiss d))

/-- The terminal cache-miss continuation uses the registered name
and inserts its singleton row at the physical prefix-length level.
Its projections, numeric bound check, singleton constructor, and
cache update are all source-paid structured programs. -/
noncomputable def publicAdaptiveTerminalCacheMissProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (default : Fin d) :
    PublicAdaptiveExactCacheMissProgram P L := by
  let In := BranchInput P L
  let S := Source P L
  let A := Answer P
  let Q := Request P L
  let C := Cache d
  let G := Registry P
  let B := Base_caiChenAdaptiveTerminalCacheMiss P L
  let R := Row_caiChenAdaptiveTerminalCacheMiss d
  let FrPre := prodBitEncoding (Frame d) R
  let source : Program _ _ In S :=
    projectFirst S A
  let answer : Program _ _ In A :=
    projectSecond S A
  let payload : Program _ _ In
      (prodBitEncoding Q C) :=
    (projectFirst (prodBitEncoding Q C) G).comp
      source
  let request : Program _ _ In Q :=
    (projectFirst Q C).comp payload
  let framePre : Program _ _ In FrPre :=
    (projectSecond B FrPre).comp request
  let pre : Program _ (List (Fin d)) In R :=
    (projectSecond (Frame d) R).comp framePre
  let cache : Program _
      (List (List (List (Fin d)))) In C :=
    (projectSecond Q C).comp payload
  let query : Program _ _ In
      (prodBitEncoding G
        (prodBitEncoding natBitEncoding
          (optionBitEncoding R))) :=
    (projectSecond (optionBitEncoding R)
      (prodBitEncoding G
        (prodBitEncoding natBitEncoding
          (optionBitEncoding R)))).comp answer
  let registry : Program _
      (List (List P.K)) In G :=
    (projectFirst G
      (prodBitEncoding natBitEncoding
        (optionBitEncoding R))).comp query
  let nameHit : Program _ _ In
      (prodBitEncoding natBitEncoding
        (optionBitEncoding R)) :=
    (projectSecond G
      (prodBitEncoding natBitEncoding
        (optionBitEncoding R))).comp query
  let name : Program _ ℕ In natBitEncoding :=
    (projectFirst natBitEncoding
      (optionBitEncoding R)).comp nameHit
  let classId : Program _ (Fin d) In (F_caiChenAdaptiveTerminalCacheMiss d) :=
    ((optionGetD (F_caiChenAdaptiveTerminalCacheMiss d) default).comp
      (boundedLabelProgram d)).comp name
  let row : Program _ (List (Fin d)) In R :=
    (singletonFramedList (F_caiChenAdaptiveTerminalCacheMiss d)).comp classId
  let index : Program _ ℕ In natBitEncoding :=
    (lengthFramedList (F_caiChenAdaptiveTerminalCacheMiss d)).comp pre
  let inserted : Program _
      (List (List (List (Fin d)))) In C :=
    (insertPhysicalTypeProgram d).comp
      ((index.fanout row).fanout cache)
  exact registry.fanout (inserted.fanout row)

/-- On a cache miss, the terminal row is the one-entry row given by the bounded label of the
    answer's index; it is inserted into the type cache at the level of the current prefix, and the
    program returns the answer's registry, the updated cache and the row. -/
@[simp] theorem publicAdaptiveTerminalCacheMissProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (default : Fin d)
    (source :
      (((CheckedRawCSP L × ℕ) ×
        ((List Unit × List (List (Fin d))) ×
          List (Fin d))) ×
        List (List (List (Fin d)))) ×
        List (List P.K))
    (answer : Option (List (Fin d)) ×
      (List (List P.K) ×
        (ℕ × Option (List (Fin d))))) :
    (publicAdaptiveTerminalCacheMissProgram
      P L default).run (source, answer) =
      let row :=
        [((boundedLabelProgram d).run
          answer.2.2.1).getD default]
      (answer.2.1,
        ((insertPhysicalTypeProgram d).run
          ((source.1.1.2.2.length, row),
            source.1.2), row)) := by
  rfl

/-- A supported full-prefix miss inserts the registered singleton
type. The query-result equations are precisely those established by
the typed adaptive query; the cache remains exact under registry
growth, and the one-call trace is certified. -/
theorem publicAdaptiveTerminalCacheMissProgram_exact
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
    (default : Fin d)
    (base : CheckedRawCSP L × ℕ)
    (hcount :
      (originalMarginalPrefixArity P L base + 1) +
        base.2 = base.1.val.variableCount)
    (frame : List Unit × List (List (Fin d)))
    (tuple : Fin
      (originalMarginalPrefixArity P L base) → Fin d)
    (htuple : nonplanarRowVector
      (originalSplitMarginal P L base hcount)
        tuple ≠ 0)
    (cache : List (List (List (Fin d))))
    (registry : ActualMarginalRayRegistry P
      (originalSplitMarginal P L base hcount))
    (hcache : IsExactAdaptiveTypeCache P
      (originalSplitMarginal P L base hcount)
      registry cache)
    (answer : Option (List (Fin d)) ×
      (List (List P.K) ×
        (ℕ × Option (List (Fin d)))))
    (hregistry : answer.2.1 =
      (registry.register P L hfinite
        (originalSplitMarginal P L base hcount)
        (originalSplitMarginal_realizable
          P L base hcount) tuple htuple).1.rows.map
            List.ofFn)
    (hname : answer.2.2.1 =
      (registry.register P L hfinite
        (originalSplitMarginal P L base hcount)
        (originalSplitMarginal_realizable
          P L base hcount) tuple htuple).2.val)
    (hmiss : (firstCachedTypeProgram d).run
      ((registry.register P L hfinite
        (originalSplitMarginal P L base hcount)
        (originalSplitMarginal_realizable
          P L base hcount) tuple htuple).2,
        cache[(List.ofFn tuple).length]?.getD []) =
          none) :
    let selected := registry.register P L hfinite
      (originalSplitMarginal P L base hcount)
      (originalSplitMarginal_realizable
        P L base hcount) tuple htuple
    let result :=
      (publicAdaptiveTerminalCacheMissProgram
        P L default).run
          (((((base, (frame, List.ofFn tuple)),
            cache), registry.rows.map List.ofFn),
            answer))
    result =
      (selected.1.rows.map List.ofFn,
        ((insertPhysicalTypeProgram d).run
          (((List.ofFn tuple).length,
            [selected.2]), cache), [selected.2])) ∧
    IsExactAdaptiveTypeCache P
      (originalSplitMarginal P L base hcount)
      selected.1 result.2.1 ∧
    PhysicalAdaptiveCallTrace d .terminalMiss
      cache result.2.1 ∧
    cache.flatten.length <
      result.2.1.flatten.length ∧
    result.2.1.flatten.length ≤
      (originalMarginalPrefixArity P L base + 1) *
        2 ^ d := by
  let f := originalSplitMarginal P L base hcount
  let hf := originalSplitMarginal_realizable
    P L base hcount
  let selected := registry.register P L hfinite
    f hf tuple htuple
  have hindex : (List.ofFn tuple).length <
      cache.length := by
    rw [hcache.1]
    simp
  have hprefix : registry.rows <+:
      selected.1.rows :=
    registry.rows_prefix_register P L hfinite
      f hf tuple htuple
  have hcache' : IsExactAdaptiveTypeCache P f
      selected.1 cache :=
    hcache.of_registry_prefix P f registry
      selected.1 hprefix cache
  have hexact : IsExactAdaptiveTypeRow P f
      selected.1 (List.ofFn tuple)
        [selected.2] :=
    adaptiveTerminalType_exact P L hfinite f hf
      registry tuple htuple
  have hnew := firstCachedTypeProgram_miss_new_type
    d selected.2
      (cache[(List.ofFn tuple).length]?.getD [])
      [selected.2] (by simp) hmiss
  have hpreserved :=
    insertPhysicalTypeProgram_preserves_exact_adaptive
      P f selected.1 cache hcache'
      (List.ofFn tuple).length hindex
      (List.ofFn tuple) [selected.2] rfl
      hexact (by simp) (by simp) hnew
  have hstrict :=
    insertPhysicalTypeProgram_strict_bounded_adaptive
      P f selected.1 cache hcache'
      (List.ofFn tuple).length hindex
      (List.ofFn tuple) [selected.2] rfl
      hexact (by simp) selected.2 (by simp)
      hmiss
  have hrun :
      (publicAdaptiveTerminalCacheMissProgram
        P L default).run
          (((((base, (frame, List.ofFn tuple)),
            cache), registry.rows.map List.ofFn),
            answer)) =
      (selected.1.rows.map List.ofFn,
        ((insertPhysicalTypeProgram d).run
          (((List.ofFn tuple).length,
            [selected.2]), cache), [selected.2])) := by
    rw [publicAdaptiveTerminalCacheMissProgram_run,
      hregistry, hname,
      boundedLabelProgram_of_fin]
    rfl
  rw [hrun]
  refine ⟨rfl, hpreserved, ?_, hstrict.1,
    hstrict.2⟩
  exact .terminalMiss cache (List.ofFn tuple).length
    [selected.2] hindex

/-- Read both option tags in an already computed adaptive query
answer. The source is retained in the input for the selected
continuation. -/
noncomputable def terminalCacheHitFlagProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d) :
    Program
      (((((CheckedRawCSP L × ℕ) ×
          ((List Unit × List (List (Fin d))) ×
            List (Fin d))) ×
        List (List (List (Fin d)))) ×
        List (List P.K)) ×
        (Option (List (Fin d)) ×
          (List (List P.K) ×
            (ℕ × Option (List (Fin d))))))
      Bool (BranchInput P L) boolBitEncoding := by
  let S := Source P L
  let A := Answer P
  let R := Row_caiChenAdaptiveTerminalCacheMiss d
  let G := Registry P
  let hitPart := prodBitEncoding natBitEncoding
    (optionBitEncoding R)
  let answer : Program _ _ (BranchInput P L) A :=
    projectSecond S A
  let extension : Program _
      (Option (List (Fin d))) (BranchInput P L)
      (optionBitEncoding R) :=
    (projectFirst (optionBitEncoding R)
      (prodBitEncoding G hitPart)).comp answer
  let query : Program _ _ (BranchInput P L)
      (prodBitEncoding G hitPart) :=
    (projectSecond (optionBitEncoding R)
      (prodBitEncoding G hitPart)).comp answer
  let hitPartProgram : Program _ _
      (BranchInput P L) hitPart :=
    (projectSecond G hitPart).comp query
  let hit : Program _
      (Option (List (Fin d))) (BranchInput P L)
      (optionBitEncoding R) :=
    (projectSecond natBitEncoding
      (optionBitEncoding R)).comp hitPartProgram
  exact andBoolProgram.comp
    (((optionIsSome R).comp extension).fanout
      ((optionIsSome R).comp hit))

/-- `terminalCacheHitFlagProgram` computes `adaptiveExactCacheHitFlag`. -/
@[simp] theorem terminalCacheHitFlagProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (input :
      (((((CheckedRawCSP L × ℕ) ×
          ((List Unit × List (List (Fin d))) ×
            List (Fin d))) ×
        List (List (List (Fin d)))) ×
        List (List P.K)) ×
        (Option (List (Fin d)) ×
          (List (List P.K) ×
            (ℕ × Option (List (Fin d))))))) :
    (terminalCacheHitFlagProgram P L).run input =
      adaptiveExactCacheHitFlag input := by
  rfl

/-- Return the exact-cache hit row and updated registry from an
already computed supported query. The lookup result is physically
present in the input; this program does not call the numeric oracle. -/
noncomputable def terminalCacheHitResultProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d) :
    Program
      (((((CheckedRawCSP L × ℕ) ×
          ((List Unit × List (List (Fin d))) ×
            List (Fin d))) ×
        List (List (List (Fin d)))) ×
        List (List P.K)) ×
        (Option (List (Fin d)) ×
          (List (List P.K) ×
            (ℕ × Option (List (Fin d))))))
      (List (List P.K) ×
        (List (List (List (Fin d))) ×
          List (Fin d)))
      (BranchInput P L) (Result P) := by
  let In := BranchInput P L
  let S := Source P L
  let A := Answer P
  let Q := Request P L
  let C := Cache d
  let G := Registry P
  let R := Row_caiChenAdaptiveTerminalCacheMiss d
  let hitPart := prodBitEncoding natBitEncoding
    (optionBitEncoding R)
  let source : Program _ _ In S :=
    projectFirst S A
  let answer : Program _ _ In A :=
    projectSecond S A
  let payload : Program _ _ In
      (prodBitEncoding Q C) :=
    (projectFirst (prodBitEncoding Q C) G).comp
      source
  let cache : Program _
      (List (List (List (Fin d)))) In C :=
    (projectSecond Q C).comp payload
  let query : Program _ _ In
      (prodBitEncoding G hitPart) :=
    (projectSecond (optionBitEncoding R)
      (prodBitEncoding G hitPart)).comp answer
  let registry : Program _
      (List (List P.K)) In G :=
    (projectFirst G hitPart).comp query
  let nameHit : Program _ _ In hitPart :=
    (projectSecond G hitPart).comp query
  let hit : Program _
      (Option (List (Fin d))) In
      (optionBitEncoding R) :=
    (projectSecond natBitEncoding
      (optionBitEncoding R)).comp nameHit
  let row : Program _ (List (Fin d)) In R :=
    (optionGetD R []).comp hit
  exact registry.fanout (cache.fanout row)

/-- `terminalCacheHitResultProgram` computes `adaptiveExactCacheHitResult`. -/
@[simp] theorem terminalCacheHitResultProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (input :
      (((((CheckedRawCSP L × ℕ) ×
          ((List Unit × List (List (Fin d))) ×
            List (Fin d))) ×
        List (List (List (Fin d)))) ×
        List (List P.K)) ×
        (Option (List (Fin d)) ×
          (List (List P.K) ×
            (ℕ × Option (List (Fin d))))))) :
    (terminalCacheHitResultProgram P L).run input =
      adaptiveExactCacheHitResult input := by
  rfl

/-- At terminal depth both candidate continuations have one fixed
polynomial cost. The standard Boolean selector evaluates both
candidates and resolves an already computed query answer with a
concrete TM2 program. Neither candidate recurses or makes another
numeric query. -/
noncomputable def publicAdaptiveTerminalResolvedQueryProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (default : Fin d) :
    Program
      (((((CheckedRawCSP L × ℕ) ×
          ((List Unit × List (List (Fin d))) ×
            List (Fin d))) ×
        List (List (List (Fin d)))) ×
        List (List P.K)) ×
        (Option (List (Fin d)) ×
          (List (List P.K) ×
            (ℕ × Option (List (Fin d))))))
      (List (List P.K) ×
        (List (List (List (Fin d))) ×
          List (Fin d)))
      (BranchInput P L) (Result P) := by
  let flag := terminalCacheHitFlagProgram P L
  let hit := terminalCacheHitResultProgram P L
  let miss := publicAdaptiveTerminalCacheMissProgram
    P L default
  exact (selectByBool (Result P)).comp
    (flag.fanout (hit.fanout miss))

/-- The terminal resolved query program returns the cached result on an exact cache hit and
    otherwise runs the cache miss program. -/
@[simp] theorem publicAdaptiveTerminalResolvedQueryProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (default : Fin d)
    (input :
      (((((CheckedRawCSP L × ℕ) ×
          ((List Unit × List (List (Fin d))) ×
            List (Fin d))) ×
        List (List (List (Fin d)))) ×
        List (List P.K)) ×
        (Option (List (Fin d)) ×
          (List (List P.K) ×
            (ℕ × Option (List (Fin d))))))) :
    (publicAdaptiveTerminalResolvedQueryProgram
      P L default).run input =
      if adaptiveExactCacheHitFlag input then
        adaptiveExactCacheHitResult input
      else (publicAdaptiveTerminalCacheMissProgram
        P L default).run input := by
  rfl

/-- A resolved terminal cache hit keeps the old cache and returns
its complete row. The trace records one hit call, with no insertion.
The semantic completeness of `names` is supplied separately by the
exact-cache hit theorem. -/
theorem publicAdaptiveTerminalResolvedQueryProgram_hit
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (default : Fin d)
    (source :
      (((CheckedRawCSP L × ℕ) ×
        ((List Unit × List (List (Fin d))) ×
          List (Fin d))) ×
        List (List (List (Fin d)))) ×
        List (List P.K))
    (answer : Option (List (Fin d)) ×
      (List (List P.K) ×
        (ℕ × Option (List (Fin d)))))
    (fullRow names : List (Fin d))
    (hextension : answer.1 = some fullRow)
    (hhit : answer.2.2.2 = some names) :
    let result :=
      (publicAdaptiveTerminalResolvedQueryProgram
        P L default).run (source, answer)
    result = (answer.2.1, (source.1.2, names)) ∧
    PhysicalAdaptiveCallTrace d .hit
      source.1.2 result.2.1 := by
  rw [publicAdaptiveTerminalResolvedQueryProgram_run]
  simp [adaptiveExactCacheHitFlag,
    adaptiveExactCacheHitResult,
    hextension, hhit]
  exact .hit source.1.2

/-- A resolved supported terminal miss executes its concrete
singleton insertion continuation. This branch makes no recursive
child calls. -/
theorem publicAdaptiveTerminalResolvedQueryProgram_miss
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (default : Fin d)
    (source :
      (((CheckedRawCSP L × ℕ) ×
        ((List Unit × List (List (Fin d))) ×
          List (Fin d))) ×
        List (List (List (Fin d)))) ×
        List (List P.K))
    (answer : Option (List (Fin d)) ×
      (List (List P.K) ×
        (ℕ × Option (List (Fin d)))))
    (hmiss : answer.2.2.2 = none) :
    (publicAdaptiveTerminalResolvedQueryProgram
      P L default).run (source, answer) =
      (publicAdaptiveTerminalCacheMissProgram
        P L default).run (source, answer) := by
  rw [publicAdaptiveTerminalResolvedQueryProgram_run]
  simp [adaptiveExactCacheHitFlag, hmiss]

/-- Return the terminal hit/miss tag beside the resolved result. A
later control trace can use this physical Boolean to choose its leaf
constructor; the tag and result are computed by source-paid programs. -/
noncomputable def publicAdaptiveTerminalTaggedResolutionProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (default : Fin d) :
    Program
      (((((CheckedRawCSP L × ℕ) ×
          ((List Unit × List (List (Fin d))) ×
            List (Fin d))) ×
        List (List (List (Fin d)))) ×
        List (List P.K)) ×
        (Option (List (Fin d)) ×
          (List (List P.K) ×
            (ℕ × Option (List (Fin d))))))
      (Bool ×
        (List (List P.K) ×
          (List (List (List (Fin d))) ×
            List (Fin d))))
      (BranchInput P L)
      (prodBitEncoding boolBitEncoding
        (Result P)) :=
  (terminalCacheHitFlagProgram P L).fanout
    (publicAdaptiveTerminalResolvedQueryProgram
      P L default)

/-- The tagged resolution program returns the cache hit flag paired with the output of the terminal
    resolved query program. -/
@[simp] theorem publicAdaptiveTerminalTaggedResolutionProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (default : Fin d)
    (input :
      (((((CheckedRawCSP L × ℕ) ×
          ((List Unit × List (List (Fin d))) ×
            List (Fin d))) ×
        List (List (List (Fin d)))) ×
        List (List P.K)) ×
        (Option (List (Fin d)) ×
          (List (List P.K) ×
            (ℕ × Option (List (Fin d))))))) :
    (publicAdaptiveTerminalTaggedResolutionProgram
      P L default).run input =
      (adaptiveExactCacheHitFlag input,
        (publicAdaptiveTerminalResolvedQueryProgram
          P L default).run input) := by
  rfl

end SymPlGH.Problem.CaiChen
