module

public import SymPlGH.Problem.Matching.MatchingEdgeCrossingPfaffian

/-!
# Crossing-signed principal Pfaffians on original edge occurrences

The induced graph enumerates surviving vertices and edge rows in their
original order. This file removes that intermediate enumeration from
the crossing-signed Pfaffian expansion.
-/

@[expose] public section

namespace SymPlGH.GHStatement

open SymPlGH.Algorithm.Pfaffian
open Finset
open scoped Classical

noncomputable section

private theorem strictlyAlternate_orderEmbedding {n N : ℕ}
    (placement : Fin n ↪o Fin N)
    (a b c d : Fin n) :
    MatchingChordsStrictlyAlternate a.val b.val c.val d.val ↔
      MatchingChordsStrictlyAlternate
        (placement a).val (placement b).val
        (placement c).val (placement d).val := by
  have hlt (x y : Fin n) :
      x.val < y.val ↔ (placement x).val < (placement y).val := by
    simpa only [Fin.lt_def] using
      (placement.lt_iff_lt (a := x) (b := y)).symm
  unfold MatchingChordsStrictlyAlternate
  constructor
  · rintro (⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩)
    · exact Or.inl ⟨(hlt a c).mp h₁,
        (hlt c b).mp h₂, (hlt b d).mp h₃⟩
    · exact Or.inr ⟨(hlt c a).mp h₁,
        (hlt a d).mp h₂, (hlt d b).mp h₃⟩
  · rintro (⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩)
    · exact Or.inl ⟨(hlt a c).mpr h₁,
        (hlt c b).mpr h₂, (hlt b d).mpr h₃⟩
    · exact Or.inr ⟨(hlt c a).mpr h₁,
        (hlt a d).mpr h₂, (hlt d b).mpr h₃⟩

private theorem induced_strictlyAlternate_iff_original
    {K : Type} {N e m : ℕ}
    (edges : Fin e → Edge K N)
    (active : Finset (Fin N)) (hactive : active.card = 2 * m)
    (first second : Fin (activeEdgeSet edges active).card) :
    MatchingChordsStrictlyAlternate
      (inducedEdgeFamily edges active hactive first).source.val
      (inducedEdgeFamily edges active hactive first).target.val
      (inducedEdgeFamily edges active hactive second).source.val
      (inducedEdgeFamily edges active hactive second).target.val ↔
    MatchingChordsStrictlyAlternate
      (edges (activeEdgePlacement edges active first)).source.val
      (edges (activeEdgePlacement edges active first)).target.val
      (edges (activeEdgePlacement edges active second)).source.val
      (edges (activeEdgePlacement edges active second)).target.val := by
  let placement := activeVertexPlacement active hactive
  have h := strictlyAlternate_orderEmbedding placement
    (inducedEdgeFamily edges active hactive first).source
    (inducedEdgeFamily edges active hactive first).target
    (inducedEdgeFamily edges active hactive second).source
    (inducedEdgeFamily edges active hactive second).target
  simpa only [placement, inducedEdgeFamily_source,
    inducedEdgeFamily_target] using h

/-- The crossing count on selected induced rows is the crossing count
on the corresponding selected original edge occurrences. -/
theorem matchingStrictCrossingPairs_liftInducedSelection_card
    {K : Type} {N e m : ℕ}
    (edges : Fin e → Edge K N)
    (active : Finset (Fin N)) (hactive : active.card = 2 * m)
    (selected : Finset (Fin (activeEdgeSet edges active).card)) :
    (matchingStrictCrossingPairs
      (inducedEdgeFamily edges active hactive) selected).card =
    (matchingStrictCrossingPairs edges
      (liftInducedSelection edges active selected)).card := by
  classical
  let placement := activeEdgePlacement edges active
  apply Finset.card_bij
    (fun pair _ => (placement pair.1, placement pair.2))
  · intro ⟨first, second⟩ hp
    obtain ⟨hlt, hfirst, hsecond, halt⟩ :=
      (mem_matchingStrictCrossingPairs _ _ first second).mp hp
    apply (mem_matchingStrictCrossingPairs _ _ _ _).mpr
    refine ⟨placement.strictMono hlt, ?_, ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨first, hfirst, rfl⟩
    · exact Finset.mem_image.mpr ⟨second, hsecond, rfl⟩
    · exact (induced_strictlyAlternate_iff_original
        edges active hactive first second).mp halt
  · intro ⟨first, second⟩ _ ⟨first', second'⟩ _ heq
    obtain ⟨hfirst, hsecond⟩ := Prod.mk.inj heq
    have hf := placement.injective hfirst
    have hs := placement.injective hsecond
    exact Prod.ext hf hs
  · intro ⟨first, second⟩ hp
    obtain ⟨hlt, hfirst, hsecond, halt⟩ :=
      (mem_matchingStrictCrossingPairs _ _ first second).mp hp
    obtain ⟨i, hi, hfi⟩ := Finset.mem_image.mp hfirst
    obtain ⟨j, hj, hsj⟩ := Finset.mem_image.mp hsecond
    change placement i = first at hfi
    change placement j = second at hsj
    have hij : i < j := by
      have hplaced : placement i < placement j := by
        simpa only [hfi, hsj] using hlt
      exact placement.lt_iff_lt.mp hplaced
    refine ⟨(i, j), ?_, ?_⟩
    · apply (mem_matchingStrictCrossingPairs _ _ i j).mpr
      refine ⟨hij, hi, hj, ?_⟩
      apply (induced_strictlyAlternate_iff_original
        edges active hactive i j).mpr
      have hfi' : activeEdgePlacement edges active i = first := hfi
      have hsj' : activeEdgePlacement edges active j = second := hsj
      simpa only [hfi', hsj'] using halt
    · exact Prod.ext hfi hsj

/-- The even principal Pfaffian is a crossing-signed sum over perfect
sets of *original* edge occurrences on the retained vertices. -/
theorem pfaffianSet_eq_edgeCrossingSignedOriginalMatchings_even
    {K : Type} [Field K] [CharZero K] {N e m : ℕ}
    (edges : Fin e → Edge K N)
    (active : Finset (Fin N)) (hactive : active.card = 2 * m)
    (hforward : ∀ row : Fin e,
      (edges row).source < (edges row).target) :
    pfaffianSet (skewAdjacency edges) active =
      ∑ selected : {selected : Finset (Fin e) //
          IsPerfectSelectionOn edges active selected},
        (-1 : K) ^
          (matchingStrictCrossingPairs edges selected.val).card *
          ∏ row ∈ selected.val, (edges row).weight := by
  rw [pfaffianSet_eq_edgeCrossingSignedInducedMatchings
    edges active hactive hforward]
  exact Fintype.sum_equiv
    (inducedPerfectSelectionEquiv edges active hactive)
    (fun selected =>
      (-1 : K) ^
        (matchingStrictCrossingPairs
          (inducedEdgeFamily edges active hactive)
          selected.val).card *
        ∏ row ∈ selected.val,
          (inducedEdgeFamily edges active hactive row).weight)
    (fun selected =>
      (-1 : K) ^
        (matchingStrictCrossingPairs edges selected.val).card *
        ∏ row ∈ selected.val, (edges row).weight)
    (fun selected => by
      change (-1 : K) ^
          (matchingStrictCrossingPairs
            (inducedEdgeFamily edges active hactive)
            selected.val).card *
          (∏ row ∈ selected.val,
            (inducedEdgeFamily edges active hactive row).weight) =
        (-1 : K) ^
          (matchingStrictCrossingPairs edges
            (liftInducedSelection edges active selected.val)).card *
          (∏ row ∈ liftInducedSelection edges active selected.val,
            (edges row).weight)
      rw [matchingStrictCrossingPairs_liftInducedSelection_card,
        liftInducedSelection_weightProduct])

/-- For any retained vertex set, including odd ones, the principal
Pfaffian is the crossing-signed matching sum on original edge occurrence
IDs. In the odd case both sides vanish because no perfect selection
can cover an odd number of retained vertices. -/
theorem pfaffianSet_eq_edgeCrossingSignedOriginalMatchings
    {K : Type} [Field K] [CharZero K] {N e : ℕ}
    (edges : Fin e → Edge K N)
    (active : Finset (Fin N))
    (hforward : ∀ row : Fin e,
      (edges row).source < (edges row).target) :
    pfaffianSet (skewAdjacency edges) active =
      ∑ selected : {selected : Finset (Fin e) //
          IsPerfectSelectionOn edges active selected},
        (-1 : K) ^
          (matchingStrictCrossingPairs edges selected.val).card *
          ∏ row ∈ selected.val, (edges row).weight := by
  by_cases heven : Even active.card
  · obtain ⟨m, hm⟩ := heven
    have hactive : active.card = 2 * m := by omega
    exact pfaffianSet_eq_edgeCrossingSignedOriginalMatchings_even
      edges active hactive hforward
  · have hodd : Odd active.card := Nat.not_even_iff_odd.mp heven
    have hno (selected : {selected : Finset (Fin e) //
        IsPerfectSelectionOn edges active selected}) : False := by
      have hcard := IsPerfectSelectionOn.card_eq_two_mul
        edges active selected.val selected.property
      obtain ⟨k, hk⟩ := hodd
      omega
    have hpfaff : pfaffianSet (skewAdjacency edges) active = 0 := by
      simp [pfaffianSet, heven]
    rw [hpfaff]
    symm
    apply Finset.sum_eq_zero
    intro selected _
    exact (hno selected).elim

end
end SymPlGH.GHStatement
