module

public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptivePhysicalFinalizeExact
public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptiveExactCacheHit

/-!
# Freshness witness for an entered weighted type frame

An entered nonterminal frame was created after a numeric ray-name
lookup missed its completed cache level. Its physical fields do not
store that name, so the semantic invariant retains an existential
supported tuple and stable registry name. Append-only ray discovery
preserves the witness. At finalization, exactness of the union row
puts the witnessed name in that row and proves the inserted type is
new at its level.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement

/-- A supported witness ray for one entered frame is absent from
every completed cache row at the frame's prefix level. -/
def IsFreshAdaptiveFrame
    {d n : ℕ} (P : Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (registry : ActualMarginalRayRegistry P f)
    (cache : List (List (List (Fin d))))
    (frame : PhysicalTypeStackFrame d) : Prop :=
  ∃ name : Fin d,
    ∃ hindex : name.val < registry.rows.length,
    ∃ tuple : Fin n → Fin d,
      nonplanarRowVector f tuple ≠ 0 ∧
      (List.ofFn tuple).take frame.2.1.length =
        frame.2.1 ∧
      projectiveRay P.K
        (nonplanarRowVector f tuple) =
          projectiveRay P.K
            (registry.rows[name.val]'hindex) ∧
      ∀ known ∈
        (cache[frame.2.1.length]?.getD []),
        name ∉ known

/-- A physical cache miss for a witnessed registry name gives the
freshness invariant at that level. -/
theorem IsFreshAdaptiveFrame.of_lookup_miss
    {d n : ℕ} (P : Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (registry : ActualMarginalRayRegistry P f)
    (cache : List (List (List (Fin d))))
    (frame : PhysicalTypeStackFrame d)
    (name : Fin d)
    (hindex : name.val < registry.rows.length)
    (tuple : Fin n → Fin d)
    (hnonzero : nonplanarRowVector f tuple ≠ 0)
    (hpre : (List.ofFn tuple).take
      frame.2.1.length = frame.2.1)
    (hray : projectiveRay P.K
      (nonplanarRowVector f tuple) =
        projectiveRay P.K
          (registry.rows[name.val]'hindex))
    (hmiss : (firstCachedTypeProgram d).run
      (name,
        cache[frame.2.1.length]?.getD []) = none) :
    IsFreshAdaptiveFrame P f registry
      cache frame := by
  refine ⟨name, hindex, tuple,
    hnonzero, hpre, hray, ?_⟩
  intro known hknown hname
  have hhit :=
    (firstCachedTypeProgram_isSome_iff
      d name
      (cache[frame.2.1.length]?.getD [])).2
        ⟨known, hknown, hname⟩
  rw [hmiss] at hhit
  simp at hhit

/-- Ray-name stability under append-only registry growth preserves
the freshness witness when this frame's cache level is unchanged. -/
theorem IsFreshAdaptiveFrame.of_registry_prefix
    {d n : ℕ} (P : Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (old newer : ActualMarginalRayRegistry P f)
    (hprefix : old.rows <+: newer.rows)
    (cache : List (List (List (Fin d))))
    (frame : PhysicalTypeStackFrame d)
    (hfresh : IsFreshAdaptiveFrame P f old
      cache frame) :
    IsFreshAdaptiveFrame P f newer
      cache frame := by
  obtain ⟨name, hindex, tuple, hnonzero,
    hpre, hray, hmissing⟩ := hfresh
  let hnew : name.val < newer.rows.length :=
    lt_of_lt_of_le hindex hprefix.length_le
  refine ⟨name, hnew, tuple, hnonzero,
    hpre, ?_, hmissing⟩
  simpa only [← hprefix.getElem hindex] using hray

/-- Inserting a completed child type at another prefix length
preserves the entered frame's miss witness. Nested child calls are
deeper than their parent frame. -/
theorem IsFreshAdaptiveFrame.of_insert_other_level
    {d n : ℕ} (P : Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (registry : ActualMarginalRayRegistry P f)
    (cache : List (List (List (Fin d))))
    (frame : PhysicalTypeStackFrame d)
    (hfresh : IsFreshAdaptiveFrame P f
      registry cache frame)
    (index : ℕ)
    (hindex : index ≠ frame.2.1.length)
    (row : List (Fin d)) :
    IsFreshAdaptiveFrame P f registry
      ((insertPhysicalTypeProgram d).run
        ((index, row), cache)) frame := by
  obtain ⟨name, hnameIndex, tuple,
    hnonzero, hpre, hray, hmissing⟩ := hfresh
  refine ⟨name, hnameIndex, tuple,
    hnonzero, hpre, hray, ?_⟩
  intro known hknown
  have hlevel :
      (((insertPhysicalTypeProgram d).run
        ((index, row), cache))[
          frame.2.1.length]?.getD []) =
        cache[frame.2.1.length]?.getD [] := by
    simp [insertPhysicalTypeProgram_run, hindex]
  rw [hlevel] at hknown
  exact hmissing known hknown

/-- Marking a frame as entered and recording its pending next values
does not change the prefix whose weighted ray was missing. -/
theorem IsFreshAdaptiveFrame.of_entered
    {d n : ℕ} (P : Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (registry : ActualMarginalRayRegistry P f)
    (cache : List (List (List (Fin d))))
    (frame : PhysicalTypeStackFrame d)
    (hfresh : IsFreshAdaptiveFrame P f
      registry cache frame)
    (nextValues : List (Fin d)) :
    IsFreshAdaptiveFrame P f registry cache
      (physicalTypeStackEnteredFrame frame
        nextValues) := by
  simpa [IsFreshAdaptiveFrame,
    physicalTypeStackEnteredFrame] using hfresh

/-- If a final union row is exact for the frame prefix, it contains
the witness's numeric name. Hence its set of names cannot equal any
previously completed row at that level. -/
theorem IsFreshAdaptiveFrame.new_type_of_exact
    {d n : ℕ} (P : Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (registry : ActualMarginalRayRegistry P f)
    (cache : List (List (List (Fin d))))
    (frame : PhysicalTypeStackFrame d)
    (hfresh : IsFreshAdaptiveFrame P f
      registry cache frame)
    (row : List (Fin d))
    (hexact : IsExactAdaptiveTypeRow P f
      registry frame.2.1 row) :
    row ≠ [] ∧
      row.toFinset ∉
        (cache[frame.2.1.length]?.getD []).map
          List.toFinset := by
  obtain ⟨name, hindex, tuple, hnonzero,
    hpre, hray, hmissing⟩ := hfresh
  have hname : name ∈ row :=
    hexact.contains_name P f registry
      frame.2.1 row tuple hnonzero
      hpre name hindex hray
  constructor
  · exact List.ne_nil_of_mem hname
  · intro hmember
    obtain ⟨known, hknown, heq⟩ :=
      List.mem_map.mp hmember
    have hknownName : name ∈ known := by
      have hset : name ∈ known.toFinset := by
        rw [heq]
        simpa only [List.mem_toFinset] using hname
      simpa only [List.mem_toFinset] using hset
    exact hmissing known hknown hknownName

/-- The saved miss witness discharges both insertion side
conditions at weighted finalization. The remaining frame alignment
and stack room are physical scheduler invariants. -/
theorem publicAdaptivePhysicalEnteredStepProgram_finalize_exact_of_fresh
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (base : CheckedRawCSP L × ℕ)
    (hcount :
      (originalMarginalPrefixArity P L base + 1) +
        base.2 = base.1.val.variableCount)
    (hpreserves : PreservesRelation operation
      (OriginalMarginalRowSupported P L base))
    (markers : List Unit)
    (hlen : markers.length =
      originalMarginalPrefixArity P L base)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows,
      row.length = originalMarginalPrefixArity P L base)
    (hframe : SymPlGH.Core.MalTsevFrame
      (OriginalMarginalRowSupported P L base)
      (fun tuple => List.ofFn tuple ∈ rows))
    (registry : ActualMarginalRayRegistry P
      (originalSplitMarginal P L base hcount))
    (frame : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (cache : List (List (List (Fin d))))
    (lastRow : List (Fin d))
    (hentered : frame.1 = true)
    (hpending : frame.2.2.1 = [])
    (hpreLength : frame.2.1.length <
      originalMarginalPrefixArity P L base)
    (haligned : AreExactAdaptiveChildRows P
      (originalSplitMarginal P L base hcount)
      registry frame.2.1
      ((physicalPinnedNextValuesProgram
        d default operation).run
          ((markers, rows), frame.2.1))
      frame.2.2.2)
    (hcache : IsExactAdaptiveTypeCache P
      (originalSplitMarginal P L base hcount)
      registry cache)
    (hstack : IsBoundedPhysicalTypeStack d
      (originalMarginalPrefixArity P L base)
      (frame :: rest))
    (hroom : ∀ parent tail,
      rest = parent :: tail →
        parent.2.2.2.length < d)
    (hfresh : IsFreshAdaptiveFrame P
      (originalSplitMarginal P L base hcount)
      registry cache frame) :
    let result :=
      (publicAdaptivePhysicalEnteredStepProgram
        P default).run
          (registry.rows.map List.ofFn,
            ((frame :: rest, cache), lastRow))
    IsExactAdaptivePhysicalSearchState P
      (originalSplitMarginal P L base hcount)
      registry result ∧
      AdaptivePhysicalAction d
        (originalMarginalPrefixArity P L base)
        ((frame :: rest, cache), lastRow)
        result.2 0 1 := by
  have hexact : IsExactAdaptiveTypeRow P
      (originalSplitMarginal P L base hcount)
      registry frame.2.1
      ((typeUnionProgram d).run frame.2.2.2) :=
    (originalMarginalSparseTypeUnion_exact
      P L default operation hmalTsev base hcount
      hpreserves markers hlen rows hrows hframe
      registry frame.2.1 hpreLength
      frame.2.2.2 haligned).1
  obtain ⟨hnonempty, hnew⟩ :=
    hfresh.new_type_of_exact P
      (originalSplitMarginal P L base hcount)
      registry cache frame _ hexact
  exact publicAdaptivePhysicalEnteredStepProgram_finalize_exact
    P L default operation hmalTsev
    base hcount hpreserves markers hlen
    rows hrows hframe registry frame rest
    cache lastRow hentered hpending hpreLength
    haligned hcache hstack hroom
    hnonempty hnew

end SymPlGH.Problem.CaiChen
