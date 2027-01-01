module

public import SymPlGH.Even.Direct.Route.RouteClosureKeys

/-!
# The charts are not keys of the route catalogue

Lemma 14.37 (the bend `b_N` of the inclusion of `N` enters the island coefficient
only through the closure `Lambda_N`), Lemma 14.34 (every occurrence of a completed local map of
kind F carries a list variable).

The enlarged recipe of an island owner reads a chart only through the closure of the chart, an occurrence of the
catalogue with the closures (`RouteClosureKeys`). When the key data lists no type of a chart and no closure has the
label of a chart, the chart has no listed type in the key data with the closures
(`RouteKeyData.routeTypes_withClosures_chart`), so the tables of the charts read no entry.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} {lab : IslandShape → ℕ}
  {chartTypes : ℕ → List (Word × Word)} (κ : RouteKeyData (K := K))

/-- No closure has the label `l` when every closure label differs from `l`. -/
theorem closureTypes_eq_nil {l : ℕ} (hapart : ∀ s ch, ch ∈ T.charts s → lab (.cl (T.L.strand s) 0 ch) ≠ l) :
    closureTypes T lab chartTypes l = [] := by
  unfold closureTypes
  refine List.eq_nil_iff_forall_not_mem.mpr fun t ht => ?_
  obtain ⟨s, -, hs⟩ := List.mem_flatMap.mp ht
  obtain ⟨ch, hch, hc⟩ := List.mem_flatMap.mp hs
  rw [ite_eq_right (hapart s ch hch)] at hc
  exact List.not_mem_nil hc

/-- **A chart has no listed type in the key data with the closures** (for Lemma 14.13), when the key
data lists no type of
the chart and every closure label differs from the chart. -/
theorem RouteKeyData.routeTypes_withClosures_chart {s : Bool} {ch : ℕ} (hch : ch ∈ T.charts s)
    (hκ : κ.extraTypes ch = []) (hapart : ∀ s' ch', ch' ∈ T.charts s' → lab (.cl (T.L.strand s') 0 ch') ≠ ch) :
    routeTypes T (κ.withClosures T lab chartTypes).couponType (κ.withClosures T lab chartTypes).extraTypes ch = [] := by
  unfold routeTypes
  rw [ite_eq_right (T.chartsApart s ch hch).1]
  change κ.extraTypes ch ++ closureTypes T lab chartTypes ch = []
  rw [hκ, closureTypes_eq_nil hapart, List.nil_append]

end SymPlGH.Record.Direct
