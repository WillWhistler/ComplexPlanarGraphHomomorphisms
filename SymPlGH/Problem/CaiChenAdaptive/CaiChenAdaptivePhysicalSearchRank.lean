module

public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptiveExactCacheHit
public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeSearchRankCounters
public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeInitialState

/-!
# Reserve for a growing-ray physical type search

The uniform stack scheduler needs to keep the numeric ray registry and
the cache of completed weighted types in the same mutable state. A
completed cache row stays exact when the registry grows. The cache has
at most `2^d` rows at each level, even when incomplete. Counting a
live entered frame as one reserved insertion gives an explicit rank
ceiling for the adaptive controller.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- The registry is a list of field rows. The remaining components
are the physical stack, completed cache, and last returned type. -/
abbrev AdaptivePhysicalSearchState
    {d : ℕ} (P : Presentation d) :=
  List (List P.K) × PhysicalTypeSearchState d

/-- Direct physical encoding of a growing-registry search state. -/
noncomputable abbrev adaptivePhysicalSearchStateEncoding
    {d : ℕ} (P : Presentation d) :
    BitEncoding (AdaptivePhysicalSearchState P) :=
  prodBitEncoding
    (listBitEncoding (listBitEncoding P.bitEncoding))
    (physicalTypeSearchStateEncoding d)

/-- A physical registry and cache together represent the actual
weighted marginal. Only completed cache rows are required to be
exact; types not yet found may be absent. -/
def IsExactAdaptivePhysicalSearchState
    {d n : ℕ} (P : Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (registry : ActualMarginalRayRegistry P f)
    (state : AdaptivePhysicalSearchState P) : Prop :=
  state.1 = registry.rows.map List.ofFn ∧
    IsExactAdaptiveTypeCache P f registry
      state.2.1.2 ∧
    IsBoundedPhysicalTypeStack d n state.2.1.1

/-- Append-only registration preserves exact cached rows and leaves
the bounded physical stack unchanged. -/
theorem IsExactAdaptivePhysicalSearchState.of_registry_prefix
    {d n : ℕ} (P : Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (old newer : ActualMarginalRayRegistry P f)
    (hprefix : old.rows <+: newer.rows)
    (state : AdaptivePhysicalSearchState P)
    (hstate : IsExactAdaptivePhysicalSearchState
      P f old state) :
    IsExactAdaptivePhysicalSearchState P f newer
      (newer.rows.map List.ofFn, state.2) := by
  refine ⟨rfl, ?_, hstate.2.2⟩
  exact hstate.2.1.of_registry_prefix
    P f old newer hprefix state.2.1.2

/-- Completed entries plus live entered frames. -/
def adaptivePhysicalSearchReserve
    {d : ℕ} (state : PhysicalTypeSearchState d) : ℕ :=
  state.1.2.flatten.length +
    physicalTypeStackEnteredCount state.1.1

/-- Every level has at most `2^d` completed types, with one
additional slot for a live frame at that level. -/
def adaptivePhysicalSearchReserveLimit
    (d n : ℕ) : ℕ :=
  (n + 1) * (2 ^ d + 1)

/-- Potential for the adaptive physical controller. -/
def adaptivePhysicalSearchRank
    (d n : ℕ) (state : PhysicalTypeSearchState d) : ℕ :=
  (2 * d + 2) *
      (adaptivePhysicalSearchReserveLimit d n -
        adaptivePhysicalSearchReserve state) +
    2 * physicalTypeStackPendingCount state.1.1 +
    state.1.1.length

/-- An exact partial cache and a bounded stack keep the reserve
within the fixed-domain ceiling, without a complete-type premise. -/
theorem adaptivePhysicalSearchReserve_le_limit
    {d n : ℕ} (P : Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (registry : ActualMarginalRayRegistry P f)
    (state : PhysicalTypeSearchState d)
    (hcache : IsExactAdaptiveTypeCache P f
      registry state.1.2)
    (hstack : IsBoundedPhysicalTypeStack d n
      state.1.1) :
    adaptivePhysicalSearchReserve state ≤
      adaptivePhysicalSearchReserveLimit d n := by
  have hcacheCount :=
    exactAdaptiveTypeCache_total_rows_le
      P f registry state.1.2 hcache
  have hentered :
      physicalTypeStackEnteredCount state.1.1 ≤
        state.1.1.length := List.countP_le_length
  have hstackCount := hstack.1
  have hlimit :
      adaptivePhysicalSearchReserveLimit d n =
        (n + 1) * 2 ^ d + (n + 1) := by
    unfold adaptivePhysicalSearchReserveLimit
    ring
  simp only [adaptivePhysicalSearchReserve,
    hlimit]
  omega

/-- The empty aligned cache is an exact partial cache for every
actual marginal and every append-only registry. -/
theorem emptyPhysicalTypeCache_exactAdaptive
    {d n : ℕ} (P : Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (registry : ActualMarginalRayRegistry P f) :
    IsExactAdaptiveTypeCache P f registry
      (emptyPhysicalTypeCache d n) := by
  refine ⟨by simp [emptyPhysicalTypeCache], ?_⟩
  intro level
  simp [IsExactAdaptiveTypeLevel,
    emptyPhysicalTypeCache]

/-- The concrete empty-registry root is an exact partial-cache
state with one bounded unentered stack frame. -/
theorem adaptivePhysicalSearchState_root
    {d n : ℕ} (P : Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K) :
    IsExactAdaptivePhysicalSearchState P f
      (ActualMarginalRayRegistry.empty P f)
      ([], (([physicalTypeRootFrame d],
        emptyPhysicalTypeCache d n), [])) := by
  refine ⟨rfl, emptyPhysicalTypeCache_exactAdaptive
      P f (ActualMarginalRayRegistry.empty P f), ?_⟩
  exact physicalTypeRootFrame_bounded d n

/-- The physical root starts at the displayed rank. Its cache is
empty, and the one unentered root frame carries no pending child. -/
theorem adaptivePhysicalSearchRank_root
    (d n : ℕ) :
    adaptivePhysicalSearchRank d n
      (([physicalTypeRootFrame d],
          emptyPhysicalTypeCache d n), []) =
      (2 * d + 2) *
        adaptivePhysicalSearchReserveLimit d n + 1 := by
  simp [adaptivePhysicalSearchRank,
    adaptivePhysicalSearchReserve,
    adaptivePhysicalSearchReserveLimit,
    physicalTypeStackEnteredCount,
    physicalTypeStackPendingCount,
    physicalTypeRootFrame,
    emptyPhysicalTypeCache]

end SymPlGH.Problem.CaiChen
