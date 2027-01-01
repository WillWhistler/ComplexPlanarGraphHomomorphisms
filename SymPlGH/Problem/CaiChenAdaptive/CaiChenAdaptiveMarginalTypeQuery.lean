module

public import SymPlGH.Problem.Nonplanar.NonplanarCSPMarginalTypedRayRegistry
public import SymPlGH.Problem.CaiChen.CaiChenTypeCacheProgram
public import SymPlGH.Problem.CaiChen.CaiChenBoundedLabelProgram
public import SymPlGH.Problem.CaiChen.CaiChenPrefixExtensionProgram
public import SymPlGH.Problem.CaiChen.CaiChenTypeUnionProgram
public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeCacheBounds
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.FramedListSingleton
public import SymPlGH.Complexity.Structured.OptionTag
public import SymPlGH.Complexity.Structured.Conditional

/-!
# One adaptive weighted-ray query at a type-cache level

The Cai–Chen type search needs a numeric name for the weighted row
of a supported full tuple. This query registers that exact row before
looking for its name in one physical cache level. Its output includes
the updated registry and name for the next query. No complete ray
table or stateless class-label oracle is an input.

The type-cache level may still be partial. A hit is certified only as
a physical row containing the newly registered class name; proving
that it is the full semantic prefix type requires the type-search
invariant for a growing registry. The last section gives that
invariant and a bounded closure step from exact child rows to their
parent, with the terminal and unsupported base cases.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Complexity.Structured

abbrev F_caiChenAdaptiveMarginalTypeQuery (d : ℕ) := finBitEncoding d
abbrev Row_caiChenAdaptiveMarginalTypeQuery (d : ℕ) := listBitEncoding (F_caiChenAdaptiveMarginalTypeQuery d)
abbrev Known (d : ℕ) := listBitEncoding (Row_caiChenAdaptiveMarginalTypeQuery d)
noncomputable abbrev CaiChenAdaptiveMarginalTypeQuery.FieldRow {d : ℕ}
    (P : Presentation d) := listBitEncoding P.bitEncoding
open CaiChenAdaptiveMarginalTypeQuery
noncomputable abbrev CaiChenAdaptiveMarginalTypeQuery.Registry {d : ℕ}
    (P : Presentation d) := listBitEncoding (FieldRow P)
abbrev Markers_caiChenAdaptiveMarginalTypeQuery := listBitEncoding unitBitEncoding
abbrev CaiChenAdaptiveMarginalTypeQuery.Frame (d : ℕ) :=
  prodBitEncoding Markers_caiChenAdaptiveMarginalTypeQuery (Known d)
abbrev CaiChenAdaptiveMarginalTypeQuery.Request (d : ℕ) :=
  prodBitEncoding (Frame d) (Row_caiChenAdaptiveMarginalTypeQuery d)
noncomputable abbrev Base_caiChenAdaptiveMarginalTypeQuery {d : ℕ}
    (P : Presentation d) (L : WeightedLanguage P.K d) :=
  prodBitEncoding (checkedRawCSPBitEncoding L) natBitEncoding
noncomputable abbrev OuterCache (d : ℕ) :=
  listBitEncoding (Known d)
noncomputable abbrev Payload_caiChenAdaptiveMarginalTypeQuery {d : ℕ}
    (P : Presentation d) (L : WeightedLanguage P.K d) :=
  prodBitEncoding
    (prodBitEncoding (Base_caiChenAdaptiveMarginalTypeQuery P L) (Request d))
    (OuterCache d)

/-- Register the exact weighted row of one supported full prefix,
then scan a supplied physical type-cache level for the new name. The
registry, numeric answer, and optional hit are all returned. -/
noncomputable def adaptiveMarginalTypeQueryProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (default : Fin d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding) :
    Program
      ((OriginalMarginalClassContext P L ×
          List (Fin d)) ×
        List (List (Fin d)))
      (List (List P.K) ×
        (ℕ × Option (List (Fin d))))
      (prodBitEncoding
        (prodBitEncoding
          (originalMarginalClassContextEncoding P L)
          (Row_caiChenAdaptiveMarginalTypeQuery d))
        (Known d))
      (prodBitEncoding
        (Registry P)
        (prodBitEncoding natBitEncoding
          (optionBitEncoding (Row_caiChenAdaptiveMarginalTypeQuery d)))) := by
  let Source := prodBitEncoding
    (originalMarginalClassContextEncoding P L) (Row_caiChenAdaptiveMarginalTypeQuery d)
  let In := prodBitEncoding Source (Known d)
  let Updated := prodBitEncoding (Registry P) natBitEncoding
  let source : Program _ _ In Source :=
    projectFirst Source (Known d)
  let known : Program _ (List (List (Fin d)))
      In (Known d) :=
    projectSecond Source (Known d)
  let updated : Program _ (List (List P.K) × ℕ)
      In Updated :=
    (originalMarginalIncrementalRayLabelProgram
      P L scalar).comp source
  let registry : Program _ (List (List P.K))
      In (Registry P) :=
    (projectFirst (Registry P) natBitEncoding).comp
      updated
  let name : Program _ ℕ In natBitEncoding :=
    (projectSecond (Registry P) natBitEncoding).comp
      updated
  let classId : Program _ (Fin d) In (F_caiChenAdaptiveMarginalTypeQuery d) :=
    ((optionGetD (F_caiChenAdaptiveMarginalTypeQuery d) default).comp
      (boundedLabelProgram d)).comp name
  let hit : Program _ (Option (List (Fin d)))
      In (optionBitEncoding (Row_caiChenAdaptiveMarginalTypeQuery d)) :=
    (firstCachedTypeProgram d).comp
      (classId.fanout known)
  exact registry.fanout (name.fanout hit)

/-- The adaptive type query first updates the ray registry with the incremental ray label of the
    marginal at the prefix, then returns the updated registry and label together with the first
    cached type at that label among the known types. -/
@[simp] theorem adaptiveMarginalTypeQueryProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (default : Fin d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (base : CheckedRawCSP L × ℕ)
    (registry : List (List P.K))
    (pre : List (Fin d))
    (known : List (List (Fin d))) :
    (adaptiveMarginalTypeQueryProgram P L default scalar).run
      ((((base, registry), pre), known)) =
        let updated :=
          (originalMarginalIncrementalRayLabelProgram
            P L scalar).run (((base, registry), pre))
        (updated.1,
          (updated.2,
            (firstCachedTypeProgram d).run
              (((boundedLabelProgram d).run
                updated.2).getD default, known))) := by
  rfl

/-- A type-search query first completes a supplied physical prefix
from its Mal'tsev frame. It then updates the weighted-ray registry
and scans the prefix-length cache level with the new numeric name.
The output retains the optional extension and the updated registry
so a subsequent query can use that registry. -/
noncomputable def adaptiveMarginalPrefixTypeQueryProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding) :
    Program
      ((((CheckedRawCSP L × ℕ) ×
          ((List Unit × List (List (Fin d))) ×
            List (Fin d))) ×
        List (List (List (Fin d)))) ×
        List (List P.K))
      (Option (List (Fin d)) ×
        (List (List P.K) ×
          (ℕ × Option (List (Fin d)))))
      (prodBitEncoding (Payload_caiChenAdaptiveMarginalTypeQuery P L) (Registry P))
      (prodBitEncoding
        (optionBitEncoding (Row_caiChenAdaptiveMarginalTypeQuery d))
        (prodBitEncoding (Registry P)
          (prodBitEncoding natBitEncoding
            (optionBitEncoding (Row_caiChenAdaptiveMarginalTypeQuery d))))) := by
  let BaseE := Base_caiChenAdaptiveMarginalTypeQuery P L
  let Req := Request d
  let CR := prodBitEncoding BaseE Req
  let Cache := OuterCache d
  let Pay := Payload_caiChenAdaptiveMarginalTypeQuery P L
  let Reg := Registry P
  let In := prodBitEncoding Pay Reg
  let payload : Program _ _ In Pay :=
    projectFirst Pay Reg
  let registry : Program _ (List (List P.K))
      In Reg :=
    projectSecond Pay Reg
  let contextRequest : Program _ _ In CR :=
    (projectFirst CR Cache).comp payload
  let base : Program _ (CheckedRawCSP L × ℕ)
      In BaseE :=
    (projectFirst BaseE Req).comp contextRequest
  let request : Program _
      ((List Unit × List (List (Fin d))) ×
        List (Fin d)) In Req :=
    (projectSecond BaseE Req).comp contextRequest
  let pre : Program _ (List (Fin d))
      In (Row_caiChenAdaptiveMarginalTypeQuery d) :=
    (projectSecond (Frame d) (Row_caiChenAdaptiveMarginalTypeQuery d)).comp request
  let cache : Program _
      (List (List (List (Fin d)))) In Cache :=
    (projectSecond CR Cache).comp payload
  let extension : Program _
      (Option (List (Fin d))) In
      (optionBitEncoding (Row_caiChenAdaptiveMarginalTypeQuery d)) :=
    (prefixExtensionProgram d default operation).comp
      request
  let fullRow : Program _ (List (Fin d))
      In (Row_caiChenAdaptiveMarginalTypeQuery d) :=
    (optionGetD (Row_caiChenAdaptiveMarginalTypeQuery d) []).comp extension
  let level : Program _ ℕ In natBitEncoding :=
    (lengthFramedList (F_caiChenAdaptiveMarginalTypeQuery d)).comp pre
  let known : Program _
      (List (List (Fin d))) In (Known d) :=
    (selectFramedListGetD (Known d) []).comp
      (level.fanout cache)
  let query : Program _
      (List (List P.K) ×
        (ℕ × Option (List (Fin d))))
      In
      (prodBitEncoding Reg
        (prodBitEncoding natBitEncoding
          (optionBitEncoding (Row_caiChenAdaptiveMarginalTypeQuery d)))) :=
    (adaptiveMarginalTypeQueryProgram P L default scalar).comp
      (((base.fanout registry).fanout fullRow).fanout
        known)
  exact extension.fanout query

/-- The adaptive prefix type query computes the Mal'tsev prefix extension of the prefix and runs
    the adaptive type query on the extension against the cache level of the prefix length. -/
@[simp] theorem adaptiveMarginalPrefixTypeQueryProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (base : CheckedRawCSP L × ℕ)
    (markers : List Unit)
    (rows : List (List (Fin d)))
    (pre : List (Fin d))
    (cache : List (List (List (Fin d))))
    (registry : List (List P.K)) :
    (adaptiveMarginalPrefixTypeQueryProgram P L default
      operation scalar).run
        (((base, ((markers, rows), pre)), cache),
          registry) =
      let extension :=
        (prefixExtensionProgram d default operation).run
          ((markers, rows), pre)
      (extension,
        (adaptiveMarginalTypeQueryProgram P L default
          scalar).run
            ((((base, registry), extension.getD []),
              cache[pre.length]?.getD []))) := by
  rfl

/-- Every name in this physical row points into the current weighted
ray registry and has a supported witness extending `pre`. The row may
omit other rays of the same prefix. -/
def IsSoundAdaptiveTypeRow
    {d n : ℕ} (P : Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (registry : ActualMarginalRayRegistry P f)
    (pre : List (Fin d))
    (names : List (Fin d)) : Prop :=
  ∀ name ∈ names,
    ∃ hindex : name.val < registry.rows.length,
      ∃ tuple : Fin n → Fin d,
        nonplanarRowVector f tuple ≠ 0 ∧
        (List.ofFn tuple).take pre.length = pre ∧
        projectiveRay P.K (nonplanarRowVector f tuple) =
          projectiveRay P.K
            (registry.rows[name.val]'hindex)

/-- A partial physical type-cache level is sound if each stored row
has some witness prefix of the indicated length. No row is asserted
to contain the entire semantic prefix type. -/
def IsSoundAdaptiveTypeLevel
    {d n : ℕ} (P : Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (registry : ActualMarginalRayRegistry P f)
    (level : ℕ)
    (known : List (List (Fin d))) : Prop :=
  ∀ names ∈ known,
    ∃ pre : List (Fin d),
      pre.length = level ∧
        IsSoundAdaptiveTypeRow P f registry pre names

/-- A registry extension preserves the meaning of every old numeric
name, so every sound partial type row remains sound. -/
theorem IsSoundAdaptiveTypeRow.of_registry_prefix
    {d n : ℕ} (P : Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (old newer : ActualMarginalRayRegistry P f)
    (hprefix : old.rows <+: newer.rows)
    (pre : List (Fin d))
    (names : List (Fin d))
    (hsound : IsSoundAdaptiveTypeRow P f old pre names) :
    IsSoundAdaptiveTypeRow P f newer pre names := by
  intro name hname
  obtain ⟨hindex, tuple, hnonzero, hpre,
    hray⟩ := hsound name hname
  let hnew : name.val < newer.rows.length :=
    lt_of_lt_of_le hindex hprefix.length_le
  refine ⟨hnew, tuple, hnonzero, hpre, ?_⟩
  simpa only [← hprefix.getElem hindex] using hray

/-- A sound adaptive type level stays sound when the ray registry is extended. -/
theorem IsSoundAdaptiveTypeLevel.of_registry_prefix
    {d n : ℕ} (P : Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (old newer : ActualMarginalRayRegistry P f)
    (hprefix : old.rows <+: newer.rows)
    (level : ℕ)
    (known : List (List (Fin d)))
    (hsound : IsSoundAdaptiveTypeLevel P f old level known) :
    IsSoundAdaptiveTypeLevel P f newer level known := by
  intro names hnames
  obtain ⟨pre, hlevel, hrow⟩ := hsound names hnames
  exact ⟨pre, hlevel,
    hrow.of_registry_prefix P f old newer hprefix pre names⟩

/-- A supported adaptive registration either leaves the registry
unchanged or appends its newly discovered row. -/
theorem ActualMarginalRayRegistry.rows_prefix_register
    {d n : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
    (f : (Fin (n + 1) → Fin d) → P.K)
    (hf : NonplanarRealizable L (n + 1) f)
    (registry : ActualMarginalRayRegistry P f)
    (tuple : Fin n → Fin d)
    (hnonzero : nonplanarRowVector f tuple ≠ 0) :
    registry.rows <+:
      (registry.register P L hfinite f hf
        tuple hnonzero).1.rows := by
  by_cases hhit :
      (firstNonzeroRowRayIndexProgram P).run
        (List.ofFn (nonplanarRowVector f tuple),
          registry.rows.map List.ofFn) <
        registry.rows.length
  · rw [(registry.register_hit P L hfinite f hf
      tuple hnonzero hhit).1]
  · rw [(registry.register_miss P L hfinite f hf
      tuple hnonzero hhit).1]
    exact List.prefix_append _ _

/-- All previously cached partial rows survive one supported
weighted-ray discovery step. -/
theorem IsSoundAdaptiveTypeLevel.after_register
    {d n : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
    (f : (Fin (n + 1) → Fin d) → P.K)
    (hf : NonplanarRealizable L (n + 1) f)
    (registry : ActualMarginalRayRegistry P f)
    (tuple : Fin n → Fin d)
    (hnonzero : nonplanarRowVector f tuple ≠ 0)
    (level : ℕ)
    (known : List (List (Fin d)))
    (hsound : IsSoundAdaptiveTypeLevel
      P f registry level known) :
    IsSoundAdaptiveTypeLevel P f
      (registry.register P L hfinite f hf tuple hnonzero).1
      level known :=
  hsound.of_registry_prefix P f registry
    (registry.register P L hfinite f hf tuple hnonzero).1
    (registry.rows_prefix_register P L hfinite f hf
      tuple hnonzero) level known

/-- One adaptive type-cache hit/miss step. A hit leaves the physical
cache level unchanged. A miss appends the singleton containing the
newly registered weighted-ray name. The singleton is a partial type
row; this program does not mark it as a complete prefix type. -/
noncomputable def adaptiveMarginalTypeHitMissProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (default : Fin d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding) :
    Program
      ((OriginalMarginalClassContext P L ×
          List (Fin d)) ×
        List (List (Fin d)))
      (List (List P.K) ×
        (ℕ × (Option (List (Fin d)) ×
          List (List (Fin d)))))
      (prodBitEncoding
        (prodBitEncoding
          (originalMarginalClassContextEncoding P L)
          (Row_caiChenAdaptiveMarginalTypeQuery d))
        (Known d))
      (prodBitEncoding
        (Registry P)
        (prodBitEncoding natBitEncoding
          (prodBitEncoding
            (optionBitEncoding (Row_caiChenAdaptiveMarginalTypeQuery d))
            (Known d)))) := by
  let Source := prodBitEncoding
    (originalMarginalClassContextEncoding P L) (Row_caiChenAdaptiveMarginalTypeQuery d)
  let In := prodBitEncoding Source (Known d)
  let Reg := Registry P
  let Hit := optionBitEncoding (Row_caiChenAdaptiveMarginalTypeQuery d)
  let Query := prodBitEncoding Reg
    (prodBitEncoding natBitEncoding Hit)
  let query : Program _
      (List (List P.K) ×
        (ℕ × Option (List (Fin d))))
      In Query :=
    adaptiveMarginalTypeQueryProgram P L default scalar
  let known : Program _ (List (List (Fin d)))
      In (Known d) :=
    projectSecond Source (Known d)
  let registry : Program _ (List (List P.K))
      In Reg :=
    (projectFirst Reg
      (prodBitEncoding natBitEncoding Hit)).comp query
  let result : Program _
      (ℕ × Option (List (Fin d)))
      In (prodBitEncoding natBitEncoding Hit) :=
    (projectSecond Reg
      (prodBitEncoding natBitEncoding Hit)).comp query
  let name : Program _ ℕ In natBitEncoding :=
    (projectFirst natBitEncoding Hit).comp result
  let hit : Program _ (Option (List (Fin d)))
      In Hit :=
    (projectSecond natBitEncoding Hit).comp result
  let present : Program _ Bool In boolBitEncoding :=
    (optionIsSome (Row_caiChenAdaptiveMarginalTypeQuery d)).comp hit
  let classId : Program _ (Fin d) In (F_caiChenAdaptiveMarginalTypeQuery d) :=
    ((optionGetD (F_caiChenAdaptiveMarginalTypeQuery d) default).comp
      (boundedLabelProgram d)).comp name
  let oneName : Program _ (List (Fin d))
      In (Row_caiChenAdaptiveMarginalTypeQuery d) :=
    (singletonFramedList (F_caiChenAdaptiveMarginalTypeQuery d)).comp classId
  let oneType : Program _ (List (List (Fin d)))
      In (Known d) :=
    (singletonFramedList (Row_caiChenAdaptiveMarginalTypeQuery d)).comp oneName
  let appended : Program _ (List (List (Fin d)))
      In (Known d) :=
    (appendFramedList (Row_caiChenAdaptiveMarginalTypeQuery d)).comp
      (known.fanout oneType)
  let updated : Program _ (List (List (Fin d)))
      In (Known d) :=
    (selectByBool (Known d)).comp
      (present.fanout (known.fanout appended))
  exact registry.fanout
    (name.fanout (hit.fanout updated))

/-- The hit-miss program returns the answer of the marginal type query and, on a miss, appends to
    `known` the singleton of the answer's bounded label (or `default`); on a hit it leaves `known`
    unchanged. -/
@[simp] theorem adaptiveMarginalTypeHitMissProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (default : Fin d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (base : CheckedRawCSP L × ℕ)
    (registry : List (List P.K))
    (row : List (Fin d))
    (known : List (List (Fin d))) :
    (adaptiveMarginalTypeHitMissProgram P L default scalar).run
      (((base, registry), row), known) =
      let answer :=
        (adaptiveMarginalTypeQueryProgram P L default
          scalar).run (((base, registry), row), known)
      (answer.1,
        (answer.2.1,
          (answer.2.2,
            if answer.2.2.isSome then known
            else known ++
              [[((boundedLabelProgram d).run
                answer.2.1).getD default]]))) := by
  rfl

/-- Every supported row extending `pre` has a name in this row. This
is the missing direction in a sound partial cache. It quantifies over
actual weighted rows, independently of future registry extensions. -/
def IsExhaustiveAdaptiveTypeRow
    {d n : ℕ} (P : Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (registry : ActualMarginalRayRegistry P f)
    (pre : List (Fin d))
    (names : List (Fin d)) : Prop :=
  ∀ tuple : Fin n → Fin d,
    nonplanarRowVector f tuple ≠ 0 →
    (List.ofFn tuple).take pre.length = pre →
    ∃ name ∈ names,
      ∃ hindex : name.val < registry.rows.length,
        projectiveRay P.K (nonplanarRowVector f tuple) =
          projectiveRay P.K
            (registry.rows[name.val]'hindex)

/-- A row is complete for one prefix when its names are witnessed at
that prefix and cover every nonzero weighted row extending it. -/
def IsExactAdaptiveTypeRow
    {d n : ℕ} (P : Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (registry : ActualMarginalRayRegistry P f)
    (pre : List (Fin d))
    (names : List (Fin d)) : Prop :=
  IsSoundAdaptiveTypeRow P f registry pre names ∧
    IsExhaustiveAdaptiveTypeRow P f registry pre names

/-- An unsupported child prefix has the exact empty weighted-ray
row, regardless of the current registry. -/
theorem adaptiveUnsupportedType_exact
    {d n : ℕ} (P : Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (registry : ActualMarginalRayRegistry P f)
    (pre : List (Fin d))
    (hunsupported : ∀ tuple : Fin n → Fin d,
      (List.ofFn tuple).take pre.length = pre →
        nonplanarRowVector f tuple = 0) :
    IsExactAdaptiveTypeRow P f registry pre [] := by
  constructor
  · intro name hname
    simp at hname
  · intro tuple hnonzero hpre
    exact False.elim (hnonzero (hunsupported tuple hpre))

/-- Exhaustiveness remains true when new rays are appended: all
actual extensions were already represented by stable old names. -/
theorem IsExhaustiveAdaptiveTypeRow.of_registry_prefix
    {d n : ℕ} (P : Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (old newer : ActualMarginalRayRegistry P f)
    (hprefix : old.rows <+: newer.rows)
    (pre : List (Fin d))
    (names : List (Fin d))
    (hexhaustive : IsExhaustiveAdaptiveTypeRow
      P f old pre names) :
    IsExhaustiveAdaptiveTypeRow P f newer pre names := by
  intro tuple hnonzero hpre
  obtain ⟨name, hname, hindex, hray⟩ :=
    hexhaustive tuple hnonzero hpre
  let hnew : name.val < newer.rows.length :=
    lt_of_lt_of_le hindex hprefix.length_le
  refine ⟨name, hname, hnew, ?_⟩
  simpa only [← hprefix.getElem hindex] using hray

/-- An exact adaptive type row stays exact when the ray registry is extended. -/
theorem IsExactAdaptiveTypeRow.of_registry_prefix
    {d n : ℕ} (P : Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (old newer : ActualMarginalRayRegistry P f)
    (hprefix : old.rows <+: newer.rows)
    (pre : List (Fin d))
    (names : List (Fin d))
    (hexact : IsExactAdaptiveTypeRow P f old pre names) :
    IsExactAdaptiveTypeRow P f newer pre names :=
  ⟨hexact.1.of_registry_prefix P f old newer
      hprefix pre names,
    hexact.2.of_registry_prefix P f old newer
      hprefix pre names⟩

/-- Every completed child type can be reused after one supported
adaptive registry update. -/
theorem IsExactAdaptiveTypeRow.after_register
    {d n : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
    (f : (Fin (n + 1) → Fin d) → P.K)
    (hf : NonplanarRealizable L (n + 1) f)
    (registry : ActualMarginalRayRegistry P f)
    (tuple : Fin n → Fin d)
    (hnonzero : nonplanarRowVector f tuple ≠ 0)
    (pre : List (Fin d))
    (names : List (Fin d))
    (hexact : IsExactAdaptiveTypeRow
      P f registry pre names) :
    IsExactAdaptiveTypeRow P f
      (registry.register P L hfinite f hf
        tuple hnonzero).1 pre names :=
  hexact.of_registry_prefix P f registry
    (registry.register P L hfinite f hf
      tuple hnonzero).1
    (registry.rows_prefix_register P L hfinite f hf
      tuple hnonzero) pre names

/-- At a supported full prefix, registration gives the sole possible
weighted ray. This is the base case for descending type closure. -/
theorem adaptiveTerminalType_exact
    {d n : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
    (f : (Fin (n + 1) → Fin d) → P.K)
    (hf : NonplanarRealizable L (n + 1) f)
    (registry : ActualMarginalRayRegistry P f)
    (tuple : Fin n → Fin d)
    (hnonzero : nonplanarRowVector f tuple ≠ 0) :
    let updated := registry.register P L hfinite f hf
      tuple hnonzero
    IsExactAdaptiveTypeRow P f updated.1
      (List.ofFn tuple) [updated.2] := by
  constructor
  · intro name hname
    have heq : name =
        (registry.register P L hfinite f hf
          tuple hnonzero).2 := by
      simpa using hname
    subst name
    exact ⟨registry.register_index_lt_rows
      P L hfinite f hf tuple hnonzero,
      tuple, hnonzero, by simp,
      registry.register_selected
        P L hfinite f hf tuple hnonzero⟩
  · intro other hother hpre
    have hwhole : List.ofFn other =
        List.ofFn tuple := by
      have htake :
          (List.ofFn other).take n =
            List.ofFn other := by
        simpa only [List.length_ofFn] using
          (List.take_length
            (l := List.ofFn other))
      exact htake.symm.trans (by
        simpa only [List.length_ofFn] using hpre)
    have heq : other = tuple :=
      List.ofFn_injective hwhole
    subst other
    exact ⟨(registry.register P L hfinite f hf
      tuple hnonzero).2,
      by simp,
      registry.register_index_lt_rows
        P L hfinite f hf tuple hnonzero,
      registry.register_selected
        P L hfinite f hf tuple hnonzero⟩

end SymPlGH.Problem.CaiChen
