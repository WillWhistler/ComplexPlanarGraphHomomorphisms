module

public import SymPlGH.Algorithm.Pfaffian.MatchingChordInversionDecomposition

/-!
# Chord crossings indexed by the selected edge occurrences

The canonical pair-slot enumeration is a convenient way to prove the
permutation-sign identity. This file identifies its crossing count with
the count on the original selected edge occurrences.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open scoped Classical

private theorem alternate_comm (a b c d : ℕ) :
    MatchingChordsStrictlyAlternate a b c d ↔
      MatchingChordsStrictlyAlternate c d a b := by
  unfold MatchingChordsStrictlyAlternate
  constructor <;> intro h <;> omega

/-- One canonical pair slot lists exactly one selected original edge. -/
private noncomputable def canonicalSelectedEdge
    {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (selected : Finset (Fin e))
    (hperfect : IsPerfectSelection edges selected)
    (slot : Fin m) : {row : Fin e // row ∈ selected} :=
  ((Fintype.equivFinOfCardEq
    (by simpa only [Fintype.card_coe] using
      perfectSelection_card edges selected hperfect)).symm) slot

private theorem canonicalSelectedEdge_injective
    {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (selected : Finset (Fin e))
    (hperfect : IsPerfectSelection edges selected) :
    Function.Injective (fun slot : Fin m =>
      (canonicalSelectedEdge edges selected hperfect slot).val) := by
  intro i j h
  have hsub : canonicalSelectedEdge edges selected hperfect i =
      canonicalSelectedEdge edges selected hperfect j := Subtype.ext h
  exact (Fintype.equivFinOfCardEq
    (by simpa only [Fintype.card_coe] using
      perfectSelection_card edges selected hperfect)).symm.injective hsub

private theorem canonicalSelectedEdge_surjective
    {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (selected : Finset (Fin e))
    (hperfect : IsPerfectSelection edges selected)
    (row : Fin e) (hrow : row ∈ selected) :
    ∃ slot : Fin m,
      (canonicalSelectedEdge edges selected hperfect slot).val = row := by
  let enumeration : Fin m ≃ {row : Fin e // row ∈ selected} :=
    ((Fintype.equivFinOfCardEq
      (by simpa only [Fintype.card_coe] using
        perfectSelection_card edges selected hperfect)).symm)
  refine ⟨enumeration.symm ⟨row, hrow⟩, ?_⟩
  simp [canonicalSelectedEdge, enumeration]

private theorem slotCrossings_card_eq_edgeCrossings
    {m e : ℕ} (selected : Finset (Fin e))
    (row : Fin m → Fin e)
    (hinj : Function.Injective row)
    (hmem : ∀ slot, row slot ∈ selected)
    (hsurj : ∀ edge ∈ selected, ∃ slot, row slot = edge)
    (R : Fin e → Fin e → Prop)
    (hR : ∀ a b, R a b ↔ R b a) :
    (Finset.univ.filter (fun pair : Fin m × Fin m =>
      pair.2 < pair.1 ∧ R (row pair.2) (row pair.1))).card =
    (Finset.univ.filter (fun pair : Fin e × Fin e =>
      pair.1 < pair.2 ∧ pair.1 ∈ selected ∧
        pair.2 ∈ selected ∧ R pair.1 pair.2)).card := by
  classical
  let source : Finset (Fin m × Fin m) :=
    Finset.univ.filter (fun pair =>
      pair.2 < pair.1 ∧ R (row pair.2) (row pair.1))
  let target : Finset (Fin e × Fin e) :=
    Finset.univ.filter (fun pair =>
      pair.1 < pair.2 ∧ pair.1 ∈ selected ∧
        pair.2 ∈ selected ∧ R pair.1 pair.2)
  let sorted (pair : Fin m × Fin m) : Fin e × Fin e :=
    if row pair.2 < row pair.1 then
      (row pair.2, row pair.1)
    else (row pair.1, row pair.2)
  change source.card = target.card
  apply Finset.card_bij (fun pair _ => sorted pair)
  · intro ⟨later, earlier⟩ hp
    obtain ⟨_, hlt, hrel⟩ := Finset.mem_filter.mp hp
    have hne : row earlier ≠ row later := by
      intro h
      exact (ne_of_lt hlt) (hinj h)
    by_cases horder : row earlier < row later
    · simp [sorted, target, horder, hmem, hrel]
    · have hreverse : row later < row earlier :=
        (lt_or_gt_of_ne hne).resolve_left horder
      simp [sorted, target, horder, hreverse,
        hmem, (hR _ _).mp hrel]
  · intro ⟨later, earlier⟩ hp ⟨later', earlier'⟩ hp' heq
    obtain ⟨_, hlt, _⟩ := Finset.mem_filter.mp hp
    obtain ⟨_, hlt', _⟩ := Finset.mem_filter.mp hp'
    change sorted (later, earlier) = sorted (later', earlier') at heq
    by_cases horder : row earlier < row later
    · by_cases horder' : row earlier' < row later'
      · simp [sorted, horder, horder'] at heq
        obtain ⟨hfirst, hsecond⟩ := heq
        have hearlier := hinj hfirst
        have hlater := hinj hsecond
        simp [hearlier, hlater]
      · simp [sorted, horder, horder'] at heq
        obtain ⟨hfirst, hsecond⟩ := heq
        have hearlier : earlier = later' := hinj hfirst
        have hlater : later = earlier' := hinj hsecond
        have hbad : later' < earlier' := by
          simpa [hearlier, hlater] using hlt
        exact (lt_asymm hbad hlt').elim
    · by_cases horder' : row earlier' < row later'
      · simp [sorted, horder, horder'] at heq
        obtain ⟨hfirst, hsecond⟩ := heq
        have hlater : later = earlier' := hinj hfirst
        have hearlier : earlier = later' := hinj hsecond
        have hbad : later' < earlier' := by
          simpa [hearlier, hlater] using hlt
        exact (lt_asymm hbad hlt').elim
      · simp [sorted, horder, horder'] at heq
        obtain ⟨hfirst, hsecond⟩ := heq
        have hlater := hinj hfirst
        have hearlier := hinj hsecond
        simp [hlater, hearlier]
  · intro ⟨first, second⟩ hp
    obtain ⟨_, hlt, hfirst, hsecond, hrel⟩ :=
      Finset.mem_filter.mp hp
    obtain ⟨i, hi⟩ := hsurj first hfirst
    obtain ⟨j, hj⟩ := hsurj second hsecond
    have hij : i ≠ j := by
      intro heq
      subst j
      exact (ne_of_lt hlt) (hi.symm.trans hj)
    rcases lt_or_gt_of_ne hij with hij | hji
    · refine ⟨(j, i), ?_, ?_⟩
      · simp [source, hij, hi, hj, hrel]
      · simp [sorted, hi, hj, hlt]
    · refine ⟨(i, j), ?_, ?_⟩
      · simp [source, hji, hi, hj, (hR _ _).mpr hrel]
      · have hnot : ¬ second < first := not_lt_of_ge (le_of_lt hlt)
        simp [sorted, hi, hj, hnot]

/-- The pair-slot crossing count is exactly the count of unordered
pairs of selected original edge occurrences. Parallel occurrences
remain distinct because the target pairs retain their `Fin e` IDs. -/
theorem matchingPairSlotCrossings_card_eq_strictEdgeCrossings
    {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (selected : Finset (Fin e))
    (hperfect : IsPerfectSelection edges selected) :
    (matchingPairSlotCrossings
      (matchingCanonicalPermutation edges selected hperfect)).card =
      (matchingStrictCrossingPairs edges selected).card := by
  classical
  let row : Fin m → Fin e := fun slot =>
    (canonicalSelectedEdge edges selected hperfect slot).val
  let σ := matchingCanonicalPermutation edges selected hperfect
  let R : Fin e → Fin e → Prop := fun first second =>
    MatchingChordsStrictlyAlternate
      (edges first).source.val (edges first).target.val
      (edges second).source.val (edges second).target.val
  have hinj : Function.Injective row :=
    canonicalSelectedEdge_injective edges selected hperfect
  have hmem : ∀ slot, row slot ∈ selected := by
    intro slot
    exact (canonicalSelectedEdge edges selected hperfect slot).property
  have hsurj : ∀ edge ∈ selected, ∃ slot, row slot = edge :=
    canonicalSelectedEdge_surjective edges selected hperfect
  have hR : ∀ a b, R a b ↔ R b a := by
    intro a b
    exact alternate_comm _ _ _ _
  have hfirst (slot : Fin m) :
      σ (blockFirst slot) = (edges (row slot)).source := by
    simp [σ, row, matchingCanonicalPermutation,
      canonicalSelectedEdge, orderedPermutation_first, orientedSource]
  have hsecond (slot : Fin m) :
      σ (blockSecond slot) = (edges (row slot)).target := by
    simp [σ, row, matchingCanonicalPermutation,
      canonicalSelectedEdge, orderedPermutation_second, orientedTarget]
  calc
    (matchingPairSlotCrossings σ).card =
        (Finset.univ.filter (fun pair : Fin m × Fin m =>
          pair.2 < pair.1 ∧ R (row pair.2) (row pair.1))).card := by
      congr 1
      ext pair
      simp [matchingPairSlotCrossings, R,
        hfirst, hsecond]
    _ = (matchingStrictCrossingPairs edges selected).card :=
      slotCrossings_card_eq_edgeCrossings selected row
        hinj hmem hsurj R hR

/-- The intrinsic sign can be read directly from unordered pairs of
selected original edge occurrence IDs. -/
theorem matchingSetSign_eq_negOne_pow_strictEdgeCrossings
    {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (selected : Finset (Fin e))
    (hperfect : IsPerfectSelection edges selected)
    (hforward : ∀ row ∈ selected,
      (edges row).source < (edges row).target) :
    matchingSetSign edges selected hperfect =
      (-1 : ℤ) ^ (matchingStrictCrossingPairs edges selected).card := by
  rw [matchingSetSign_eq_negOne_pow_chordCrossings
    edges selected hperfect hforward,
    matchingPairSlotCrossings_card_eq_strictEdgeCrossings]

end SymPlGH.Algorithm.Pfaffian
