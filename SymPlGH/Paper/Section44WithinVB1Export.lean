module

public import SymPlGH.Paper.Section44QueryTrimValid
public import SymPlGH.Paper.Section44WithinBoundsVB1Defs
public import SymPlGH.Paper.Section44WithinBoundsInv
public import SymPlGH.Paper.Section44WithinVB1Conv

/-!
# Theorem 44.4: validity and the sentence with the queries that they read

Section 41.4, (VB1): the queries of the certificate of Theorem 44.4 are those that validity asks for. The shape of
the proof lists the queries of all pairs of words of a depth; with its queries kept at the required keys
(`Shape.trimQ`) it stays valid and its sentence is unchanged.

* `Shape.queriesPresent_trimQ`: a tested space has its queries at the kept keys exactly when it has them at all keys.
* `Shape.oddRV_withQueries_of_branch`: the checks of the odd branch at two query lists, read at the branch of the
  grading part.
* `Shape.gValid_trimQ`: validity at the kept queries.
* `Shape.compileVT_oddTests_trimQ`: the sentence at the kept queries.
* `reqQueries_sub_reqQueryKeys`, `readKeys_sub_reqQueryKeys`: the keys that validity and the sentence read are among
  the keys of the required queries.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Decision.Compile.Bal

open SymPlGH.Decision.Compile SymPlGH.Decision.Run SymPlGH.Decision.Compile.Bal.Graded
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Branch

set_option smartUnfolding false

namespace Shape

variable (s : Shape)

/-- The completion of the shape with the queries kept at the keys `K`. -/
theorem fillUniv_trimQ (K : List (List ℕ × List ℕ)) :
    (s.trimQ K).fillUniv = s.withQueries (((s.qKeys.filter fun k => decide (k ∈ K)).dedup).map
      fun k => (k.1, k.2, s.univQ k.1 k.2)) := by
  unfold trimQ fillUniv
  rw [queries_withQueries, List.map_map]
  rfl

/-- The completion of a shape, through the keys of its queries. -/
theorem fillUniv_eq_qKeys : s.fillUniv = s.withQueries (s.qKeys.map fun k => (k.1, k.2, s.univQ k.1 k.2)) := by
  unfold fillUniv qKeys
  rw [List.map_map]
  rfl

/-- The requests of a grading part do not read the queries. -/
theorem fillReq_withQueries (q : List (List ℕ × List ℕ × List (List ℕ))) (g : GPart) :
    fillReq (s.withQueries q) g = fillReq s g := rfl

/-- The test of a grading part does not read the queries. -/
theorem gpOK_withQueries (q : List (List ℕ × List ℕ × List (List ℕ))) (g : GPart) :
    gpOK (s.withQueries q) g = gpOK s g := rfl

/-- The listed generators of the plain calculus do not depend on the queries. -/
theorem plainGensListed_withQueries (q : List (List ℕ × List ℕ × List (List ℕ))) :
    (s.withQueries q).plainGensListed = s.plainGensListed := rfl

/-- Changing the queries is changing the queries alone. -/
theorem withQueries_eq_withMEQ (q : List (List ℕ × List ℕ × List (List ℕ))) :
    s.withQueries q = s.withMEQ s.mats s.extra q := rfl

/-- The tests of the branch do not read the queries. -/
theorem oddTests_withQueries (q : List (List ℕ × List ℕ × List (List ℕ))) (c : SheetCode) (w : PrimCert)
    (g : GPart) : oddTests c w (s.withQueries q) g = oddTests c w s g := by
  rw [withQueries_eq_withMEQ]
  unfold oddTests
  rw [SymPlGH.Paper.PrintedRows.layout_withMEQ_take s s.mats s.extra q rfl]
  refine congrArg (Option.elim (s.layout Cols.ColsLayout) []) (funext fun lay => ?_)
  split_ifs
  · rw [testsAtFn_withMEQ]
  · unfold decTests
    rw [OddCol.decEntsLay_withMEQ]
    rfl

/-- A key of `K` is a kept key exactly when it is a key of the queries. -/
theorem mem_trimKeys_iff {K : List (List ℕ × List ℕ)} {k : List ℕ × List ℕ} (hk : k ∈ K) :
    k ∈ (s.qKeys.filter fun k => decide (k ∈ K)).dedup ↔ k ∈ s.qKeys := by
  rw [List.mem_dedup, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun h => h.1, fun h => ⟨h, hk⟩⟩

/-- **A tested space has its queries at the kept keys** exactly when it has them at all keys, when its query keys
are kept. -/
theorem queriesPresent_trimQ (hn : ∀ e ∈ s.queries, Prog.nrm s e.1 = e.1 ∧ Prog.nrm s e.2.1 = e.2.1)
    {K : List (List ℕ × List ℕ)} (t : (ℕ × List ℕ) × (ℕ × List ℕ))
    (hK : ∀ k ∈ SymPlGH.Paper.PrintedRows.queriesOf s t, (Prog.nrm s k.1, k.2) ∈ K) :
    queriesPresent (s.withQueries (((s.qKeys.filter fun k => decide (k ∈ K)).dedup).map
        fun k => (k.1, k.2, s.univQ k.1 k.2))) t =
      queriesPresent (s.withQueries (s.qKeys.map fun k => (k.1, k.2, s.univQ k.1 k.2))) t := by
  have hn₁ : ∀ k ∈ s.qKeys, Prog.nrm s k.1 = k.1 ∧ Prog.nrm s k.2 = k.2 := by
    intro k hk
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hk
    exact hn e he
  have hn₂ : ∀ k ∈ (s.qKeys.filter fun k => decide (k ∈ K)).dedup, Prog.nrm s k.1 = k.1 ∧ Prog.nrm s k.2 = k.2 :=
    fun k hk => hn₁ k (List.mem_filter.1 (List.mem_dedup.1 hk)).1
  have key : ∀ v, (t.1.2, v) ∈ SymPlGH.Paper.PrintedRows.queriesOf s t →
      qHas (s.withQueries (((s.qKeys.filter fun k => decide (k ∈ K)).dedup).map
        fun k => (k.1, k.2, s.univQ k.1 k.2))) t.1.2 v =
      qHas (s.withQueries (s.qKeys.map fun k => (k.1, k.2, s.univQ k.1 k.2))) t.1.2 v := by
    intro v hv
    rw [s.qHas_fill hn₂, s.qHas_fill hn₁, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
    exact s.mem_trimKeys_iff (hK _ hv)
  unfold queriesPresent
  change ((s.bmaps.all fun b => !(decide (b.1 = ocN s t.1.1) && decide (b.2.1 = ocN s t.2.1)) ||
      qHas (s.withQueries _) t.1.2 (Prog.nrm s b.2.2.1 ++ Prog.nrm s t.2.2 ++ [1])) &&
      (!decide (ocN s t.1.1 = ocN s t.2.1) || qHas (s.withQueries _) t.1.2 ([0] ++ Prog.nrm s t.2.2 ++ [1]))) =
    ((s.bmaps.all fun b => !(decide (b.1 = ocN s t.1.1) && decide (b.2.1 = ocN s t.2.1)) ||
      qHas (s.withQueries _) t.1.2 (Prog.nrm s b.2.2.1 ++ Prog.nrm s t.2.2 ++ [1])) &&
      (!decide (ocN s t.1.1 = ocN s t.2.1) || qHas (s.withQueries _) t.1.2 ([0] ++ Prog.nrm s t.2.2 ++ [1])))
  congr 1
  · rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    refine forall₂_congr fun b hb => ?_
    by_cases hc : b.1 = ocN s t.1.1 ∧ b.2.1 = ocN s t.2.1
    · rw [key _ (List.mem_append_left _ (List.mem_map.2 ⟨b, List.mem_filter.2 ⟨hb, by simp [hc]⟩, rfl⟩))]
    · have hf : (decide (b.1 = ocN s t.1.1) && decide (b.2.1 = ocN s t.2.1)) = false := by
        rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
        exact not_and_or.1 hc
      rw [hf]
      rfl
  · by_cases hc : ocN s t.1.1 = ocN s t.2.1
    · rw [key _ (List.mem_append_right _ (by simp [hc]))]
    · rw [decide_eq_false hc]
      rfl

set_option maxHeartbeats 4000000 in
/-- **The checks of the odd branch at two query lists**, read at the branch of the grading part: they agree when
both lists carry their universal diagram lists and the queries of the tested spaces of the layout (no bridges) or of
the decoding entries (bridges) agree. -/
theorem oddRV_withQueries_of_branch {q₁ q₂ : List (List ℕ × List ℕ × List (List ℕ))} (c : SheetCode) (w : PrimCert)
    (g : GPart) (hu₁ : (s.withQueries q₁).univB = true) (hu₂ : (s.withQueries q₂).univB = true)
    (h : ∀ lay, s.layout Cols.ColsLayout = some lay →
      (g.brg = [] → ∀ t ∈ testsAtFn s lay.toRows [],
        queriesPresent (s.withQueries q₁) t.1 = queriesPresent (s.withQueries q₂) t.1) ∧
      (g.brg ≠ [] → ∀ e ∈ decEntsLay s g lay,
        queriesPresent (s.withQueries q₁) e.1 = queriesPresent (s.withQueries q₂) e.1)) :
    oddRV oddMoreW c w (s.withQueries q₁) g = oddRV oddMoreW c w (s.withQueries q₂) g := by
  unfold oddRV
  change (s.layout Cols.ColsLayout).elim false _ = (s.layout Cols.ColsLayout).elim false _
  cases hl : s.layout Cols.ColsLayout with
  | none => rfl
  | some lay =>
    obtain ⟨h1, h2⟩ := h lay hl
    simp only [Option.elim]
    split_ifs with hb
    · unfold oddRVplain
      rw [s.blkOK_withQueries lay.toRows hu₁ hu₂ (h1 hb)]
      unfold OddPal.oddCheckW
      rfl
    · unfold oddRVbrg
      rw [s.decOK_withQueries g lay (h2 hb)]
      unfold blkShapeOK OddPal.oddCheckW
      rw [hu₁, hu₂]
      rfl

/-- **Validity at the kept queries**: a certificate whose shape has queries with normalized keys stays valid when
the queries are kept at keys containing those of the tested spaces of its layout or of its decoding entries. -/
theorem gValid_trimQ {c : SheetCode} {w : PrimCert} {g : GPart} {K : List (List ℕ × List ℕ)}
    (hn : ∀ e ∈ s.queries, Prog.nrm s e.1 = e.1 ∧ Prog.nrm s e.2.1 = e.2.1)
    (hK : ∀ lay, s.layout Cols.ColsLayout = some lay →
      ∀ k ∈ SymPlGH.Paper.PrintedRows.reqQueries s g lay, (Prog.nrm s k.1, k.2) ∈ K)
    (hv : gValid (oddRV oddMoreW) c (s.fillUniv, fillReq s.fillUniv g, w) = true) :
    gValid (oddRV oddMoreW) c ((s.trimQ K).fillUniv, fillReq (s.trimQ K).fillUniv g, w) = true := by
  have e₁ : fillReq (s.trimQ K).fillUniv g = fillReq s g := by rw [fillUniv_trimQ, fillReq_withQueries]
  have e₂ : fillReq s.fillUniv g = fillReq s g := by rw [fillUniv_eq_qKeys, fillReq_withQueries]
  have hg : gpOK (s.trimQ K).fillUniv (fillReq s g) = gpOK s.fillUniv (fillReq s g) := by
    rw [fillUniv_trimQ, fillUniv_eq_qKeys, gpOK_withQueries, gpOK_withQueries]
  have hp : (s.trimQ K).fillUniv.plainGensListed = s.fillUniv.plainGensListed := by
    rw [fillUniv_trimQ, fillUniv_eq_qKeys, plainGensListed_withQueries, plainGensListed_withQueries]
  have hr : oddRV oddMoreW c w (s.trimQ K).fillUniv (fillReq s g) =
      oddRV oddMoreW c w s.fillUniv (fillReq s g) := by
    have hu₁ := univB_fillUniv (s.trimQ K)
    have hu₂ := univB_fillUniv s
    rw [fillUniv_trimQ] at hu₁ ⊢
    rw [fillUniv_eq_qKeys] at hu₂ ⊢
    refine s.oddRV_withQueries_of_branch c w (fillReq s g) hu₁ hu₂ fun lay hl => ⟨fun hb t ht => ?_, fun hb e he => ?_⟩
    · refine s.queriesPresent_trimQ hn t.1 fun k hk => hK lay hl k ?_
      unfold SymPlGH.Paper.PrintedRows.reqQueries
      split_ifs with h0
      · exact List.mem_flatMap.2 ⟨t, ht, hk⟩
      · exact absurd hb h0
    · refine s.queriesPresent_trimQ hn e.1 fun k hk => hK lay hl k ?_
      unfold SymPlGH.Paper.PrintedRows.reqQueries
      split_ifs with h0
      · exact absurd h0 hb
      · exact List.mem_flatMap.2 ⟨e, he, hk⟩
  unfold gValid at hv ⊢
  rw [e₂] at hv
  rw [e₁, hr, hg, hp]
  exact hv

/-- **The sentence at the kept queries**: for a shape whose queries have normalized keys, when the kept keys
contain the normalized keys that the sentence of the branch reads, the completed certificate with the kept queries
has a true sentence exactly when the completed certificate has. -/
theorem compileVT_oddTests_trimQ {c : SheetCode} {w : PrimCert} {g : GPart} {K : List (List ℕ × List ℕ)}
    (hn : ∀ e ∈ s.queries, Prog.nrm s e.1 = e.1 ∧ Prog.nrm s e.2.1 = e.2.1)
    (hK : ∀ k ∈ s.readKeys (oddTests c w s.fillUniv (fillReq s.fillUniv g)) ++
      (s.tableSpaces (fillReq s.fillUniv g)).flatMap s.spaceKeys, (Prog.nrm s k.1, k.2) ∈ K) (y : ℕ → ℝ) :
    ((s.trimQ K).fillUniv.compileVT (oddTests c w (s.trimQ K).fillUniv (fillReq (s.trimQ K).fillUniv g))
        (fillReq (s.trimQ K).fillUniv g)).Holds y ↔
      (s.fillUniv.compileVT (oddTests c w s.fillUniv (fillReq s.fillUniv g)) (fillReq s.fillUniv g)).Holds y := by
  have e₁ : fillReq (s.trimQ K).fillUniv g = fillReq s.fillUniv g := by
    rw [fillUniv_trimQ, fillUniv_eq_qKeys, fillReq_withQueries, fillReq_withQueries]
  have e₂ : oddTests c w (s.trimQ K).fillUniv (fillReq s.fillUniv g) =
      oddTests c w s.fillUniv (fillReq s.fillUniv g) := by
    rw [fillUniv_trimQ, oddTests_withQueries, fillUniv_eq_qKeys, oddTests_withQueries]
  rw [e₁, e₂]
  exact s.compileVT_trimQ_iff _ _ hn hK y

end Shape

end SymPlGH.Decision.Compile.Bal

namespace SymPlGH.Paper.PrintedRows

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Compile.Bal.Graded
open SymPlGH.Decision.Run SymPlGH.Decision.Branch

set_option smartUnfolding false

/-! ### The keys that validity and the sentence read are required -/

variable {s : Shape} {w : PrimCert} {g : GPart} {lay : Cols.ColsLayout}

/-- **The queries of the tested spaces are required**: at the layout of the shape, the normalized keys of the
queries asked for are among the keys of the required queries. -/
theorem reqQueries_sub_reqQueryKeys (hl : s.fillUniv.layout Cols.ColsLayout = some lay) :
    ∀ lay', s.layout Cols.ColsLayout = some lay' → ∀ k ∈ reqQueries s g lay',
      (Prog.nrm s k.1, k.2) ∈ reqQueryKeys w s.fillUniv g lay := by
  intro lay' hl' k hk
  rw [Shape.fillUniv_eq_qKeys, Shape.withQueries_eq_withMEQ, layout_withMEQ_take s s.mats s.extra _ rfl] at hl
  obtain rfl : lay' = lay := Option.some.inj (hl'.symm.trans hl)
  have hq : reqQueries s.fillUniv g lay' = reqQueries s g lay' := by
    rw [Shape.fillUniv_eq_qKeys, Shape.withQueries_eq_withMEQ, reqQueries_withMEQ]
  unfold reqQueryKeys
  rw [List.mem_dedup]
  have hk' : k ∈ reqQueries s.fillUniv g lay' := by
    rw [hq]
    exact hk
  exact List.mem_map.2 ⟨k, List.mem_append_left _ (List.mem_append_left _ hk'), rfl⟩

/-- **The keys that the sentence reads are required**: the keys of the tested spaces of the tests of the branch
and of the requests of the completed grading part are among the keys of the required queries. -/
theorem readKeys_sub_reqQueryKeys (c : SheetCode) (hl : s.fillUniv.layout Cols.ColsLayout = some lay) :
    ∀ k ∈ s.readKeys (oddTests c w s.fillUniv (fillReq s.fillUniv g)) ++
      (s.tableSpaces (fillReq s.fillUniv g)).flatMap s.spaceKeys,
      (Prog.nrm s k.1, k.2) ∈ reqQueryKeys w s.fillUniv g lay := by
  intro k hk
  have e₂ : fillReq s.fillUniv g = fillReq s g := by
    rw [Shape.fillUniv_eq_qKeys, Shape.fillReq_withQueries]
  unfold reqQueryKeys
  rw [List.mem_dedup]
  rcases List.mem_append.1 hk with hk | hk
  · refine List.mem_map.2 ⟨k, List.mem_append_right _ ?_, rfl⟩
    have ht : (oddTestsAt w s.fillUniv g lay).map Prod.fst =
        (oddTests c w s.fillUniv (fillReq s.fillUniv g)).map Prod.fst := by
      rw [oddTests_eq_oddTestsAt hl]
      rfl
    have hr : s.fillUniv.readKeys (oddTestsAt w s.fillUniv g lay) =
        s.readKeys (oddTests c w s.fillUniv (fillReq s.fillUniv g)) := by
      have := readKeys_withMEQ s s.extra (s.qKeys.map fun k => (k.1, k.2, s.univQ k.1 k.2)) ht
      rw [← Shape.withQueries_eq_withMEQ, ← Shape.fillUniv_eq_qKeys] at this
      exact this
    rw [hr]
    exact hk
  · refine List.mem_map.2 ⟨k, List.mem_append_left _ (List.mem_append_right _ ?_), rfl⟩
    rw [e₂, tableSpaces_fillReq] at hk
    have hm : s.fillUniv.memSpaces g = s.memSpaces g := by
      rw [Shape.fillUniv_eq_qKeys, Shape.withQueries_eq_withMEQ]
      exact memSpaces_withMEQ s s.extra _ g rfl
    show k ∈ (s.fillUniv.memSpaces g).flatMap s.fillUniv.spaceKeys
    rw [hm]
    exact hk

end SymPlGH.Paper.PrintedRows
