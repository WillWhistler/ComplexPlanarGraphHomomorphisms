module

public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptiveMarginalTypeQuery
public import SymPlGH.Problem.CaiChen.CaiChenTerminalMarginalScalarProgram
public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptiveTerminalCacheMiss

/-!
# Exact marginal queries at one fixed split

The ray-registration query keeps the checked CSP code and suffix
count fixed. At suffix zero, the assignment-weight program supplies
its scalar coordinates.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Core
open SymPlGH.Complexity.Structured

/-- Exact scalar coordinates for every row of one fixed split. -/
def IsExactOriginalMarginalScalarAt
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (base : CheckedRawCSP L × ℕ) : Prop :=
  ∀ (pre : Fin (originalMarginalPrefixArity P L base) → Fin d)
    (colour : Fin d),
    scalar.run ((((base.1, base.2), List.ofFn pre), colour)) =
      suffixMarginal (rawListWeight L base.1) base.2
        (List.ofFn pre ++ [colour])

/-- The terminal assignment-weight client is exact at the zero-suffix
split of any checked CSP source with at least one variable. -/
theorem terminalMarginalScalarProgram_exactAt
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d) (fallback : Fin d)
    (input : CheckedRawCSP L)
    (hcount :
      (originalMarginalPrefixArity P L (input, 0) + 1) + 0 =
        input.val.variableCount) :
    IsExactOriginalMarginalScalarAt P L
      (terminalMarginalScalarProgram P L fallback)
      (input, 0) := by
  intro pre colour
  exact terminalMarginalScalarProgram_exact P L fallback
    input _ hcount pre colour

/-- One physical ray-registration query is exact from scalar
correctness at its own split. Other splits are unrestricted. -/
theorem originalMarginalIncrementalRayLabelProgram_exactAt
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (base : CheckedRawCSP L × ℕ)
    (hcount :
      (originalMarginalPrefixArity P L base + 1) + base.2 =
        base.1.val.variableCount)
    (hscalar : IsExactOriginalMarginalScalarAt P L scalar base)
    (representatives : List (List P.K))
    (pre : Fin (originalMarginalPrefixArity P L base) → Fin d) :
    (originalMarginalIncrementalRayLabelProgram P L scalar).run
      ((base, representatives), List.ofFn pre) =
    (registerNonzeroRowRayProgram P).run
      (List.ofFn (originalMarginalRowValue P L base pre),
        representatives) := by
  change (registerNonzeroRowRayProgram P).run
    ((originalMarginalCoordinateRowProgram P L scalar).run
      (base, List.ofFn pre), representatives) = _
  rw [originalMarginalRowWriter_exact_of_valid
    P L scalar base hcount pre (hscalar pre)]

/-- At one fixed split, the physical query registers the same
actual ray and numeric name as the semantic registry update. -/
theorem originalMarginalIncrementalRayLabelProgram_typedAt
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (base : CheckedRawCSP L × ℕ)
    (hcount :
      (originalMarginalPrefixArity P L base + 1) + base.2 =
        base.1.val.variableCount)
    (hscalar : IsExactOriginalMarginalScalarAt P L scalar base)
    (registry : ActualMarginalRayRegistry P
      (originalSplitMarginal P L base hcount))
    (pre : Fin (originalMarginalPrefixArity P L base) → Fin d)
    (hnonzero : nonplanarRowVector
      (originalSplitMarginal P L base hcount) pre ≠ 0) :
    (originalMarginalIncrementalRayLabelProgram P L scalar).run
      ((base, registry.rows.map List.ofFn), List.ofFn pre) =
    (((registry.register P L hfinite
      (originalSplitMarginal P L base hcount)
      (originalSplitMarginal_realizable P L base hcount)
      pre hnonzero).1.rows.map List.ofFn),
      (registry.register P L hfinite
        (originalSplitMarginal P L base hcount)
        (originalSplitMarginal_realizable P L base hcount)
        pre hnonzero).2.val) := by
  rw [originalMarginalIncrementalRayLabelProgram_exactAt
    P L scalar base hcount hscalar]
  rw [originalSplitMarginal_row P L base hcount]
  exact registry.register_run P L hfinite
    (originalSplitMarginal P L base hcount)
    (originalSplitMarginal_realizable P L base hcount)
    pre hnonzero



/-- The source-carrying cache query uses only the fixed split's
scalar coordinates to register one supported marginal row. -/
theorem adaptiveMarginalTypeQueryProgram_typedAt
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
    (default : Fin d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (base : CheckedRawCSP L × ℕ)
    (hcount :
      (originalMarginalPrefixArity P L base + 1) + base.2 =
        base.1.val.variableCount)
    (hscalar : IsExactOriginalMarginalScalarAt P L scalar base)
    (registry : ActualMarginalRayRegistry P
      (originalSplitMarginal P L base hcount))
    (pre : Fin (originalMarginalPrefixArity P L base) → Fin d)
    (hnonzero : nonplanarRowVector
      (originalSplitMarginal P L base hcount) pre ≠ 0)
    (known : List (List (Fin d))) :
    let updated := registry.register P L hfinite
      (originalSplitMarginal P L base hcount)
      (originalSplitMarginal_realizable P L base hcount)
      pre hnonzero
    (adaptiveMarginalTypeQueryProgram P L default scalar).run
      ((((base, registry.rows.map List.ofFn),
        List.ofFn pre), known)) =
      (updated.1.rows.map List.ofFn,
        (updated.2.val,
          (firstCachedTypeProgram d).run
            (updated.2, known))) := by
  rw [adaptiveMarginalTypeQueryProgram_run]
  rw [originalMarginalIncrementalRayLabelProgram_typedAt
    P L hfinite scalar base hcount hscalar registry pre hnonzero]
  simp only [boundedLabelProgram_of_fin,
    Option.getD_some]

/-- The source-built prefix extension registers an exact ray using
only scalar correctness at this one marginal split. -/
theorem adaptiveMarginalPrefixTypeQueryProgram_typedAt
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (base : CheckedRawCSP L × ℕ)
    (hcount :
      (originalMarginalPrefixArity P L base + 1) + base.2 =
        base.1.val.variableCount)
    (hscalar : IsExactOriginalMarginalScalarAt P L scalar base)
    (hpreserves : PreservesRelation operation
      (OriginalMarginalRowSupported P L base))
    (markers : List Unit)
    (hlen : markers.length =
      originalMarginalPrefixArity P L base)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows,
      row.length = originalMarginalPrefixArity P L base)
    (hframe : MalTsevFrame
      (OriginalMarginalRowSupported P L base)
      (fun tuple => List.ofFn tuple ∈ rows))
    (pre : List (Fin d))
    (target : Fin (originalMarginalPrefixArity P L base) → Fin d)
    (hsupported : OriginalMarginalRowSupported P L base target)
    (hpre : (List.ofFn target).take pre.length = pre)
    (cache : List (List (List (Fin d))))
    (registry : ActualMarginalRayRegistry P
      (originalSplitMarginal P L base hcount)) :
    ∃ fullRow : List (Fin d),
      ∃ tuple : Fin (originalMarginalPrefixArity P L base) → Fin d,
      ∃ htuple : nonplanarRowVector
        (originalSplitMarginal P L base hcount) tuple ≠ 0,
        let updated := registry.register P L hfinite
          (originalSplitMarginal P L base hcount)
          (originalSplitMarginal_realizable P L base hcount)
          tuple htuple
        (adaptiveMarginalPrefixTypeQueryProgram P L default
          operation scalar).run
            (((base, ((markers, rows), pre)), cache),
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
      hmalTsev (OriginalMarginalRowSupported P L base)
      hpreserves markers hlen rows hrows hframe
      pre target hsupported hpre
  obtain ⟨hrowLength, hsupport, hrowPrefix⟩ :=
    prefixExtensionProgram_sound default operation
      hmalTsev (OriginalMarginalRowSupported P L base)
      hpreserves markers hlen rows hrows hframe
      pre target hpre fullRow hfullRow
  let tuple := malTsevRowTuple default
    (originalMarginalPrefixArity P L base) fullRow
  have hprinted : List.ofFn tuple = fullRow :=
    malTsevRowTuple_ofFn default fullRow hrowLength
  have hnonzero : nonplanarRowVector
      (originalSplitMarginal P L base hcount) tuple ≠ 0 := by
    change originalMarginalRowValue P L base tuple ≠ 0 at hsupport
    rw [originalSplitMarginal_row P L base hcount tuple]
      at hsupport
    exact hsupport
  refine ⟨fullRow, tuple, hnonzero, ?_,
    hprinted, hrowPrefix⟩
  simp only [adaptiveMarginalPrefixTypeQueryProgram_run,
    hfullRow, Option.getD_some]
  rw [← hprinted]
  exact congrArg (fun result => (some (List.ofFn tuple), result))
    (adaptiveMarginalTypeQueryProgram_typedAt
      P L hfinite default scalar base hcount hscalar
      registry tuple hnonzero
      (cache[pre.length]?.getD []))

/-- A terminal cache miss is an exact physical insertion when the
scalar client is correct only at this marginal split. -/
theorem publicAdaptiveTerminalCacheMissProgram_exact_of_frame_at
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (base : CheckedRawCSP L × ℕ)
    (hcount :
      (originalMarginalPrefixArity P L base + 1) + base.2 =
        base.1.val.variableCount)
    (hscalar : IsExactOriginalMarginalScalarAt P L scalar base)
    (hpreserves : PreservesRelation operation
      (OriginalMarginalRowSupported P L base))
    (markers : List Unit)
    (hlen : markers.length =
      originalMarginalPrefixArity P L base)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows,
      row.length = originalMarginalPrefixArity P L base)
    (hframe : MalTsevFrame
      (OriginalMarginalRowSupported P L base)
      (fun tuple => List.ofFn tuple ∈ rows))
    (tuple : Fin (originalMarginalPrefixArity P L base) → Fin d)
    (hsupported : OriginalMarginalRowSupported P L base tuple)
    (cache : List (List (List (Fin d))))
    (registry : ActualMarginalRayRegistry P
      (originalSplitMarginal P L base hcount))
    (hcache : IsExactAdaptiveTypeCache P
      (originalSplitMarginal P L base hcount)
      registry cache)
    (hmiss :
      ((adaptiveMarginalPrefixTypeQueryProgram
        P L default operation scalar).run
          (((base, ((markers, rows), List.ofFn tuple)), cache),
            registry.rows.map List.ofFn)).2.2.2 = none) :
    ∃ updated : ActualMarginalRayRegistry P
        (originalSplitMarginal P L base hcount),
      let result :=
        (publicAdaptiveTerminalCacheMissProgram
          P L default).run
            (((((base, ((markers, rows),
                List.ofFn tuple)), cache),
              registry.rows.map List.ofFn),
              (adaptiveMarginalPrefixTypeQueryProgram
                P L default operation scalar).run
                  (((base, ((markers, rows),
                      List.ofFn tuple)), cache),
                    registry.rows.map List.ofFn)))
      result.1 = updated.rows.map List.ofFn ∧
      IsExactAdaptiveTypeCache P
        (originalSplitMarginal P L base hcount)
        updated result.2.1 ∧
      PhysicalAdaptiveCallTrace d .terminalMiss
        cache result.2.1 ∧
      cache.flatten.length < result.2.1.flatten.length ∧
      result.2.1.flatten.length ≤
        (originalMarginalPrefixArity P L base + 1) * 2 ^ d := by
  obtain ⟨fullRow, chosen, hchosen, hquery,
    hprinted, hrowPrefix⟩ :=
    adaptiveMarginalPrefixTypeQueryProgram_typedAt
      P L hfinite default operation hmalTsev
      scalar base hcount hscalar hpreserves
      markers hlen rows hrows hframe
      (List.ofFn tuple) tuple hsupported
      (by simp) cache registry
  have hchosenEq : chosen = tuple := by
    apply List.ofFn_injective
    have htake : (List.ofFn chosen).take
        (List.ofFn tuple).length =
          List.ofFn chosen := by
      simpa only [List.length_ofFn] using
        (List.take_length (l := List.ofFn chosen))
    calc
      List.ofFn chosen =
          (List.ofFn chosen).take
            (List.ofFn tuple).length := htake.symm
      _ = List.ofFn tuple := by
        rw [hprinted]
        exact hrowPrefix
  subst chosen
  let f := originalSplitMarginal P L base hcount
  let hf := originalSplitMarginal_realizable P L base hcount
  let selected := registry.register P L hfinite
    f hf tuple hchosen
  have hlookup : (firstCachedTypeProgram d).run
      (selected.2,
        cache[(List.ofFn tuple).length]?.getD []) =
          none := by
    rw [hquery] at hmiss
    exact hmiss
  have hterminal :=
    publicAdaptiveTerminalCacheMissProgram_exact
      P L hfinite default base hcount
      (markers, rows) tuple hchosen cache registry
      hcache
      ((adaptiveMarginalPrefixTypeQueryProgram
        P L default operation scalar).run
          (((base, ((markers, rows),
              List.ofFn tuple)), cache),
            registry.rows.map List.ofFn))
      (by rw [hquery]) (by rw [hquery])
      hlookup
  refine ⟨selected.1, ?_⟩
  exact ⟨congrArg Prod.fst hterminal.1,
    hterminal.2.1, hterminal.2.2.1,
    hterminal.2.2.2.1, hterminal.2.2.2.2⟩


end SymPlGH.Problem.CaiChen
