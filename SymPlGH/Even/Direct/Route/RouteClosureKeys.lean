module

public import SymPlGH.Even.Direct.Route.RouteReps
public import SymPlGH.Even.Direct.IslandEnlargedValue

/-!
# The closures of the charts in the route catalogue

For Lemma 14.37: the completed island coefficient is `d_Q^(-1/2) u Λ_N`; the closure `[Nᵛ] → [Aᵛ, A]` of a chart is
the chart bent to the dual letter of its current, and the closure `Λ_N` is one more bounded local map before the row is
read on the input lines of `N`. See Section 14.

The closure of a chart is a coupon of the route catalogue. Its label `lab (.cl (T.L.strand s) 0 ch)` is blind to the
current, and its types are the closure types of the types `chartTypes ch` of the chart `ch` (`closureType`): a chart
on `[N, Aᵛ, A]` with no input closes to `[Nᵛ] → [Aᵛ, A]`. The route key data with the closures
(`RouteKeyData.withClosures`) adds these labels to the further labels at these types and keeps every other key
(`RouteKeyData.keys_subset_withClosures`).

* `closureType`, `closureLabels`, `closureTypes`, `RouteKeyData.withClosures`.
* `mem_closureLabels`, `mem_closureTypes`, `RouteKeyData.routeTypes_withClosures_of_mem`,
  `RouteKeyData.mem_routeTypes_withClosures`, `RouteKeyData.mem_routeTypes_withClosures_cl`,
  `RouteKeyData.mem_keys_withClosures`, `RouteKeyData.keys_subset_withClosures`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-- **The closure type of a chart type** (for Lemma 14.13): a chart on `[N, Aᵛ, A]` with no input closes to
`[Nᵛ] → [Aᵛ, A]`, its current bent to the input. -/
def closureType : Word × Word → Option (Word × Word)
  | ([], [n, x, y]) => some ([dualLetter n], [x, y])
  | _ => none

/-- The closure type of a chart type moves the first letter to the input. -/
theorem closureType_chart (N : ℕ) (a b : Letter) :
    closureType (([] : Word), [(N, false), a, b]) = some ([(N, true)], [a, b]) := rfl

section Keys

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (lab : IslandShape → ℕ)
  (chartTypes : ℕ → List (Word × Word))

/-- **The labels of the closures of the charts** (for Lemma 14.13): on the strand of each shore, one
label for every chart,
blind to the current. -/
def closureLabels : List ℕ :=
  [false, true].flatMap fun s => (T.charts s).map fun ch => lab (.cl (T.L.strand s) 0 ch)

/-- **The closure types at a label** (for Lemma 14.13): for every chart of a shore whose closure has
this label, the closure
types of the types of the chart. -/
def closureTypes (l : ℕ) : List (Word × Word) :=
  [false, true].flatMap fun s => (T.charts s).flatMap fun ch =>
    if lab (.cl (T.L.strand s) 0 ch) = l then (chartTypes ch).filterMap closureType else []

variable {T lab chartTypes}

/-- The closure labels of the charts are closure labels. -/
theorem mem_closureLabels {s : Bool} {ch : ℕ} (hch : ch ∈ T.charts s) :
    lab (.cl (T.L.strand s) 0 ch) ∈ closureLabels T lab := by
  unfold closureLabels
  refine List.mem_flatMap.mpr ⟨s, by cases s <;> simp, List.mem_map.mpr ⟨ch, hch, rfl⟩⟩

/-- The closure types of the charts are closure types. -/
theorem mem_closureTypes {s : Bool} {ch : ℕ} (hch : ch ∈ T.charts s) {t t' : Word × Word}
    (ht : t ∈ chartTypes ch) (hb : closureType t = some t') :
    t' ∈ closureTypes T lab chartTypes (lab (.cl (T.L.strand s) 0 ch)) := by
  unfold closureTypes
  refine List.mem_flatMap.mpr ⟨s, by cases s <;> simp, List.mem_flatMap.mpr ⟨ch, hch, ?_⟩⟩
  rw [ite_eq_left rfl]
  exact List.mem_filterMap.mpr ⟨t, ht, hb⟩

variable (T lab chartTypes) (κ : RouteKeyData (K := K))

/-- **The route key data with the closures of the charts** (for Lemma 14.13): the labels of the closures join
the further labels, at the closure types of the types of their charts. -/
def RouteKeyData.withClosures : RouteKeyData (K := K) :=
  { κ with
    extraLabels := κ.extraLabels ++ closureLabels T lab
    extraTypes := fun l => κ.extraTypes l ++ closureTypes T lab chartTypes l }

variable {T lab chartTypes}

/-- Adding closures keeps the coupon type. -/
@[simp] theorem RouteKeyData.withClosures_couponType :
    (κ.withClosures T lab chartTypes).couponType = κ.couponType := rfl

/-- Adding closures keeps the names. -/
@[simp] theorem RouteKeyData.withClosures_names : (κ.withClosures T lab chartTypes).names = κ.names := rfl

/-- Adding closures keeps the rail letters. -/
@[simp] theorem RouteKeyData.withClosures_railLetters :
    (κ.withClosures T lab chartTypes).railLetters = κ.railLetters := rfl

/-- Every listed type of a label stays listed with the closures. -/
theorem RouteKeyData.routeTypes_withClosures_of_mem {l : ℕ} {t : Word × Word}
    (ht : t ∈ routeTypes T κ.couponType κ.extraTypes l) :
    t ∈ routeTypes T (κ.withClosures T lab chartTypes).couponType (κ.withClosures T lab chartTypes).extraTypes l := by
  unfold routeTypes at ht ⊢
  by_cases hl : l ∈ T.oldLabels
  · rw [ite_eq_left hl] at ht ⊢
    exact ht
  · rw [ite_eq_right hl] at ht ⊢
    exact List.mem_append_left _ ht

/-- **A closure type is listed at the label of the closure** (for Lemma 14.13), when that label is not an old label. -/
theorem RouteKeyData.mem_routeTypes_withClosures {s : Bool} {ch : ℕ} (hch : ch ∈ T.charts s)
    (hold : lab (.cl (T.L.strand s) 0 ch) ∉ T.oldLabels) {t t' : Word × Word}
    (ht : t ∈ chartTypes ch) (hb : closureType t = some t') :
    t' ∈ routeTypes T (κ.withClosures T lab chartTypes).couponType (κ.withClosures T lab chartTypes).extraTypes
      (lab (.cl (T.L.strand s) 0 ch)) := by
  unfold routeTypes
  rw [ite_eq_right hold]
  exact List.mem_append_right _ (mem_closureTypes hch ht hb)

/-- **The closures keep every key** of the catalogue. -/
theorem RouteKeyData.keys_subset_withClosures {k : CouponKey} (hk : k ∈ κ.keys (T := T)) :
    k ∈ (κ.withClosures T lab chartTypes).keys (T := T) := by
  have hocc : k ∈ κ.occKeys (T := T) → k ∈ (κ.withClosures T lab chartTypes).occKeys (T := T) := by
    intro h
    unfold RouteKeyData.occKeys at h ⊢
    obtain ⟨l, hl, hm⟩ := List.mem_flatMap.mp h
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hm
    refine List.mem_flatMap.mpr ⟨l, ?_, List.mem_map.mpr ⟨t, κ.routeTypes_withClosures_of_mem ht, rfl⟩⟩
    rcases List.mem_append.mp hl with h' | h'
    · exact List.mem_append_left _ h'
    · exact List.mem_append_right _ (List.mem_append_left _ h')
  unfold RouteKeyData.keys at hk ⊢
  simp only [List.mem_append] at hk ⊢
  rcases hk with ((((h | h) | h) | h) | h) | h
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hocc h)))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
  · exact Or.inl (Or.inl (Or.inr h))
  · exact Or.inl (Or.inr h)
  · exact Or.inr h

end Keys

end SymPlGH.Record.Direct
