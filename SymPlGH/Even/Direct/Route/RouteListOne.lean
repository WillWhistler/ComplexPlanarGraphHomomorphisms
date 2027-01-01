module

public import SymPlGH.Even.Direct.Route.RouteTableReps
public import SymPlGH.Even.Direct.Route.RouteReps
public import SymPlGH.Even.Direct.SpineHeads

/-!
# The list-`1` coupons of a replay state sit at the shapes of the table

Section 14 (the transports through old words), Theorem 14.1 (COPY of the
rails), Section 14 (the strips).

A replay state has **shaped list-`1` coupons** (`MacroState.ListOneShaped`) when every coupon of an owner recipe
with a label of list `1` sits at a shape of the table: a transport from `X M` to `N' X` with `X` a word of old
letters and `N'` the running current, `N'` the first piece of the output word (Section 14: it starts a strand read by a
variable of the text) and `M` the last piece of the input word (Lemma 14.24: a position at each current of a
transport), COPY from the empty word to a word of rail letters of one strand, a strip at a strip shape, a
coupon of an island core at a type of its label (Section 14); no owner recipe holds a chart (Lemma 14.37: the island
owner reads its chart through the closure) or a corner (Section 14: the corners are coupon nodes of
the physical drawing,
read by no owner). An old coupon has the last of these clauses (`ReplayTable.lastClause_of_old`). The charts are of
list `1` too
(Lemma 14.37: they belong to the island coefficient, a node of the hierarchy); the table of the route with the chart
entries (`routeChartTable`) reads a chart by its own entry `chartAt` and every other label by `routeTable`. At a
shaped state whose charts sit at listed types, the list-`1` coupons have table entries with the entries of their table
coupons (`listOneEntries_of_shaped`), the hypothesis of `routeNodeRep`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-- **A word of rail letters of one strand** (for Lemma 14.13): every letter is a rail letter of the strand `A_s`
for one shore `s`. -/
def OnOneStrand {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (rail : Letter → Bool) (w : Word) : Prop :=
  ∃ s, ∀ a ∈ w, rail a = true ∧ a.1 = T.L.strand s

/-- **Shaped list-`1` coupons** (for Lemma 14.13): a transport through a
word of old letters from a current of the class `cur`, the new current the first piece of its output word and the old
current the last piece of its input word, the coupons of the island cores, at the island labels of a shore, at the
types `coreShape` of their labels, no chart and no corner. -/
def MacroState.ListOneShaped {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (transportLabel : ℕ)
    (tr : Letter → ℕ → ℕ) (rail : Letter → Bool) (stripShape : Bool → Word → Word → Prop)
    (coreShape : ℕ → Word × Word → Prop) (cur : ℕ → Prop) (m : MacroState) : Prop :=
  ∀ v ∈ m.1.2.2, ∀ recipe, v.1 = .inr recipe → ∀ c ∈ recipeTriples recipe,
    (c.1 = transportLabel → ∃ (X : Word) (M : ℕ), (∀ a ∈ X, a.1 ∈ T.oldLetters) ∧ cur M ∧
      m.1.1.word c.2.1 = X ++ [(M, false)] ∧ m.1.1.word c.2.2 = (trW tr X M, false) :: X) ∧
    (c.1 = T.L.copy → m.1.1.word c.2.1 = [] ∧ OnOneStrand T rail (m.1.1.word c.2.2)) ∧
    (∀ s, c.1 = T.strip s → stripShape s (m.1.1.word c.2.1) (m.1.1.word c.2.2)) ∧
    (∀ s, c.1 ∈ T.islandLabels s → coreShape c.1 (m.1.1.word c.2.1, m.1.1.word c.2.2)) ∧
    ((c.1 = transportLabel → TransportEnds m.1.1 c) ∧ (∀ s, c.1 ∉ T.charts s) ∧ ∀ s, c.1 ≠ T.L.corner s)

/-- A label apart from both corners is no corner of a shore. -/
theorem PhysicalLabels.ne_corner {L : PhysicalLabels} {l : ℕ} (hP : l ≠ L.cornerP) (hQ : l ≠ L.cornerQ) (s : Bool) :
    l ≠ L.corner s := by
  cases s
  · exact hP
  · exact hQ

/-- **An old label is no corner of a shore.** -/
theorem ReplayTable.oldLabel_ne_corner {K : Type} [Field K] [StarRing K] (T : ReplayTable K) {l : ℕ}
    (hold : l ∈ T.oldLabels) (s : Bool) : l ≠ T.L.corner s :=
  PhysicalLabels.ne_corner (fun h => T.physicalLabels.2.1 (h ▸ hold)) (fun h => T.physicalLabels.2.2 (h ▸ hold)) s

/-- **The last clause of the typing at an old coupon** (Lemma 14.37): an old label is not the
transport, no chart and no corner. -/
theorem ReplayTable.lastClause_of_old {K : Type} [Field K] [StarRing K] (T : ReplayTable K) {ws : WordProgram}
    {c : ℕ × ℕ × ℕ} (hold : c.1 ∈ T.oldLabels) :
    (c.1 = T.transportLabel → TransportEnds ws c) ∧ (∀ s, c.1 ∉ T.charts s) ∧ ∀ s, c.1 ≠ T.L.corner s :=
  ⟨fun h => absurd (h ▸ hold) T.transportApart.1, fun s h => (T.chartsApart s _ h).1 hold,
    T.oldLabel_ne_corner hold⟩

variable {L : ExactFieldPresentation} [StarRing L.K] {T : ReplayTable L.K} {κ : RouteKeyData (K := L.K)}
  {dimOf : ℕ → ℕ}

namespace RouteCoupons

variable {C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} (H : RouteCoupons κ (T := T) C)
  (f : ℂ → L.K) (conj : L.K →+* L.K) (nodup : κ.names.Nodup) (rail : Letter → Bool) (transportLabel : ℕ)
  (stripAt : Bool → (u v : Word) →
    Option (SymPlGH.Evaluation.Odd.Record.Expr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)))

/-- The route table at a copy node on one strand is defined. -/
theorem routeTable_copy_some (hct : T.L.copy ≠ transportLabel)
    (railIn : ∀ a, rail a = true → nameLetterOf (κ := κ) (C.lo a) ∈ κ.railLetters)
    (hstr : ∀ s, T.L.strand s ∈ κ.names) {v : Word} (hv : OnOneStrand T rail v) :
    ∃ e, H.routeTable f conj nodup rail transportLabel stripAt T.L.copy [] v = some e := by
  obtain ⟨s, hs⟩ := hv
  have hall : v.all rail = true := List.all_eq_true.mpr fun a ha => (hs a ha).1
  have hname : ∀ a ∈ v, (nameLetterOf (κ := κ) (C.lo a)).1 = T.L.strand s := fun a ha => by
    have hn : a.1 ∈ κ.names := by rw [(hs a ha).2]; exact hstr s
    rw [nameLetterOf_lo (C := C) hn]
    exact (hs a ha).2
  have hrn : ∀ a ∈ v, railName (C := C) v = T.L.strand s := by
    intro a ha
    cases v with
    | nil => cases ha
    | cons b v => exact hname b List.mem_cons_self
  have hr : ∀ a ∈ v, nameLetterOf (κ := κ) (C.lo a) ∈ κ.railLetters ∧
      (nameLetterOf (κ := κ) (C.lo a)).1 = railName (C := C) v :=
    fun a ha => ⟨railIn a (hs a ha).1, (hname a ha).trans (hrn a ha).symm⟩
  simp only [routeTable, hct, ↓reduceIte, copyAt, true_and, hall]
  rw [dite_eq_left hr]
  exact ⟨_, rfl⟩

variable (chartAt : ℕ → (u v : Word) →
    Option (SymPlGH.Evaluation.Odd.Record.Expr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)))

/-- **The table of the route with the chart entries** (for Lemma 14.13): a chart of either shore is read by its entry
`chartAt`, every other label by `routeTable`. -/
def routeChartTable (l : ℕ) (u v : Word) :
    Option (SymPlGH.Evaluation.Odd.Record.Expr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)) :=
  if l ∈ T.charts false ∨ l ∈ T.charts true then chartAt l u v
  else H.routeTable f conj nodup rail transportLabel stripAt l u v

/-- The route chart table at a label that is not a chart is the route table. -/
theorem routeChartTable_of_not {l : ℕ} (h : ¬(l ∈ T.charts false ∨ l ∈ T.charts true)) (u v : Word) :
    H.routeChartTable f conj nodup rail transportLabel stripAt chartAt l u v =
      H.routeTable f conj nodup rail transportLabel stripAt l u v := by
  unfold routeChartTable
  split_ifs
  rfl

/-- The route chart table at a chart label is the chart table. -/
theorem routeChartTable_chart {l : ℕ} (h : l ∈ T.charts false ∨ l ∈ T.charts true) (u v : Word) :
    H.routeChartTable f conj nodup rail transportLabel stripAt chartAt l u v = chartAt l u v := by
  unfold routeChartTable
  split_ifs
  rfl

/-- A label that is no chart of either side is not a chart. -/
theorem not_chart_of {l : ℕ} (h : ∀ s, l ∉ T.charts s) : ¬(l ∈ T.charts false ∨ l ∈ T.charts true) := by
  rintro (h' | h')
  exacts [h false h', h true h']

/-- The transport entry at the shape of a guarded word (for Lemma 14.13), the transport read, when the transport
label is no chart. -/
theorem routeChartTable_transport (tNot : ∀ s, transportLabel ∉ T.charts s) (X : Word) (M : ℕ)
    (hg : TransportGuard (routeTr κ) T.oldLetters (κ.transportRail rail) X M) :
    H.routeChartTable f conj nodup rail transportLabel stripAt chartAt transportLabel (X ++ [(M, false)])
      ((trW (routeTr κ) X M, false) :: X) = some (castSource List.map_append.symm (H.trRead f conj X M)) := by
  rw [H.routeChartTable_of_not f conj nodup rail transportLabel stripAt chartAt (not_chart_of tNot)]
  exact H.routeTable_transport f conj nodup rail transportLabel stripAt X M hg

/-- Every transport entry is a transport read at a transport shape (for Lemma 14.13). -/
theorem routeChartTable_transportTable (tNot : ∀ s, transportLabel ∉ T.charts s) :
    TransportTableRead
        (C.routeExpansion f conj rail (H.routeChartTable f conj nodup rail transportLabel stripAt chartAt))
      (fun N => C.lo (N, false)) (routeTr κ) (H.tp f conj) (H.tp_input f conj) (H.tp_output f conj) transportLabel := by
  intro u v e he
  change H.routeChartTable f conj nodup rail transportLabel stripAt chartAt transportLabel u v = some e at he
  rw [H.routeChartTable_of_not f conj nodup rail transportLabel stripAt chartAt (not_chart_of tNot)] at he
  exact H.routeTable_transportTable f conj nodup rail transportLabel stripAt u v e he

/-- **The list-`1` coupons of a shaped state have table entries with the entries of their table coupons**
(for Lemma 14.13): the strips, COPY and the transports by their shapes (from currents of the class
`cur`, currents of the key
data off the rails), the charts at their listed types. -/
theorem listOneEntries_of_shaped (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
    (transportApart : transportLabel ≠ T.L.copy ∧ ∀ s, transportLabel ≠ T.strip s)
    (railIn : ∀ a, rail a = true → nameLetterOf (κ := κ) (C.lo a) ∈ κ.railLetters)
    (hstr : ∀ s, T.L.strand s ∈ κ.names) {cur : ℕ → Prop}
    (transportEntries : ∀ (X : Word) (M : ℕ), (∀ a ∈ X, a.1 ∈ T.oldLetters) → cur M →
      T.alphabet.coupon transportLabel (X ++ [(M, false)]) ((trW (routeTr κ) X M, false) :: X) =
        transportEntry (fun M => C.lo (M, false)) (routeTr κ) (C.datum f conj).letterDim (leafE (κ := κ)) X M)
    (stripShape : Bool → Word → Word → Prop)
    (stripEntries : ∀ s u v, stripShape s u v → ∃ e, stripAt s u v = some e ∧
      MapRep (C.datum f conj).letterDim (C.datum f conj).signatureMat e (T.alphabet.coupon (T.strip s) u v))
    (types : ℕ → List (Word × Word))
    (chartEntries : ∀ s, ∀ l ∈ T.charts s, ∀ u v, (u, v) ∈ types l → ∃ e, chartAt l u v = some e ∧
      MapRep (C.datum f conj).letterDim (C.datum f conj).signatureMat e (T.alphabet.coupon l u v))
    (coreOf : ℕ → Option CoreKind) {p : MacroState} {coreShape : ℕ → Word × Word → Prop}
    (curClosed : ∀ M, cur M → ∀ x : Letter, cur (routeTr κ x M)) (curOffRail : ∀ M, cur M → rail (M, false) = false)
    (curKey : ∀ M, cur M → κ.isCurrent M = true)
    (shaped : p.ListOneShaped T transportLabel (routeTr κ) rail stripShape coreShape cur)
    (chartTyped : ∀ c ∈ macroTypedCoupons p.1, ∀ s, c.1 ∈ T.charts s → c.2 ∈ types c.1) :
    ∀ v ∈ p.1.2.2, ∀ recipe, v.1 = .inr recipe → ∀ c ∈ recipeTriples recipe,
      (H.routeNodeTables f conj transportLabel coreOf).listOne c.1 = true →
        ∃ e, H.routeChartTable f conj nodup rail transportLabel stripAt chartAt c.1 (p.1.1.word c.2.1)
            (p.1.1.word c.2.2) = some e ∧
          MapRep (C.datum f conj).letterDim (C.datum f conj).signatureMat e
            (T.alphabet.coupon c.1 (p.1.1.word c.2.1) (p.1.1.word c.2.2)) := by
  intro v hv recipe hr c hc hlo
  by_cases hch : c.1 ∈ T.charts false ∨ c.1 ∈ T.charts true
  · rw [H.routeChartTable_chart f conj nodup rail transportLabel stripAt chartAt hch]
    have hm := mem_macroTypedCoupons_recipe hv hr hc
    rcases hch with h | h
    · exact chartEntries false c.1 h _ _ (chartTyped _ hm false h)
    · exact chartEntries true c.1 h _ _ (chartTyped _ hm true h)
  rw [H.routeChartTable_of_not f conj nodup rail transportLabel stripAt chartAt hch]
  obtain ⟨htr, hcp, hst, -⟩ := shaped v hv recipe hr c hc
  rw [routeNodeTables_listOne, decide_eq_true_iff] at hlo
  simp only [routeListOne, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hlo
  have hsc : ∀ s, T.strip s ≠ T.L.copy := fun s => (T.stripDistinct.2 s).1
  rcases hlo with ((h | h | h | h) | h) | h
  rotate_left 4
  · exact absurd (Or.inl h) hch
  · exact absurd (Or.inr h) hch
  · obtain ⟨e, he, rep⟩ := stripEntries false _ _ (hst false h)
    refine ⟨e, ?_, by rw [h]; exact rep⟩
    rw [h]
    simp only [routeTable, (transportApart.2 false).symm, hsc false, ↓reduceIte]
    exact he
  · obtain ⟨e, he, rep⟩ := stripEntries true _ _ (hst true h)
    refine ⟨e, ?_, by rw [h]; exact rep⟩
    have hft : T.strip true ≠ T.strip false := fun e => T.stripDistinct.1 e.symm
    rw [h]
    simp only [routeTable, (transportApart.2 true).symm, hsc true, hft, ↓reduceIte]
    exact he
  · obtain ⟨hu, hv'⟩ := hcp h
    have hct : T.L.copy ≠ transportLabel := transportApart.1.symm
    rw [h, hu]
    obtain ⟨e, he⟩ := H.routeTable_copy_some f conj nodup rail transportLabel stripAt hct railIn hstr hv'
    exact ⟨e, he, H.routeTable_copy_mapRep f conj nodup rail transportLabel stripAt hf hct he⟩
  · obtain ⟨X, M, hX, hM, hu, hv'⟩ := htr h
    have hg : TransportGuard (routeTr κ) T.oldLetters (κ.transportRail rail) X M :=
      transportGuard_of_closed curClosed
        (fun N hN => RouteKeyData.transportRail_eq_false (curOffRail N hN) (curKey N hN)) hX hM
    rw [h, hu, hv', H.routeTable_transport f conj nodup rail transportLabel stripAt X M hg]
    refine ⟨_, rfl, ?_⟩
    refine H.routeTable_transport_mapRep f conj nodup rail transportLabel stripAt hf transportEntries
      (H.routeTable_transport f conj nodup rail transportLabel stripAt X M hg) ?_ ?_
    · rw [List.dropLast_concat]
      exact hX
    · intro Y N hYN
      obtain ⟨-, h2⟩ := List.append_inj' hYN rfl
      simp only [List.cons.injEq, Prod.mk.injEq, and_true] at h2
      exact h2 ▸ hM

end RouteCoupons

end SymPlGH.Record.Direct
