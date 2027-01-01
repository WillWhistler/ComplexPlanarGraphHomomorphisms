module

public import SymPlGH.Algorithm.Pfaffian.MatchingChordInversionParity

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open scoped Classical
open Finset

private theorem matchingPermutationInversions_card_eq_doubleSum
    {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (matchingPermutationInversions σ).card =
      ∑ a : Fin n, ∑ b : Fin n,
        if b < a ∧ σ a ≤ σ b then 1 else 0 := by
  classical
  let productInversions : Finset (Fin n × Fin n) :=
    Finset.univ.filter (fun pair =>
      pair.2 < pair.1 ∧ σ pair.1 ≤ σ pair.2)
  have hcard : (matchingPermutationInversions σ).card =
      productInversions.card := by
    apply Finset.card_bij (fun pair _ => (pair.1, pair.2))
    · intro pair hmem
      obtain ⟨hpair, hσ⟩ := Finset.mem_filter.mp hmem
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Equiv.Perm.mem_finPairsLT.mp hpair), hσ⟩
    · intro ⟨a, b⟩ _ ⟨c, d⟩ _ h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      rfl
    · intro ⟨a, b⟩ hmem
      obtain ⟨_, hlt, hσ⟩ := Finset.mem_filter.mp hmem
      refine ⟨⟨a, b⟩, ?_, rfl⟩
      exact Finset.mem_filter.mpr
        ⟨Equiv.Perm.mem_finPairsLT.mpr hlt, hσ⟩
  rw [hcard]
  change productInversions.card = _
  simp only [productInversions, Finset.card_filter,
    ← Finset.univ_product_univ, Finset.sum_product]

private theorem matchingPermutationInversions_card_eq_blockSum
    {m : ℕ} (σ : Equiv.Perm (Fin (2 * m))) :
    (matchingPermutationInversions σ).card =
      ∑ i : Fin m, ∑ bit : Fin 2,
        ∑ j : Fin m, ∑ other : Fin 2,
          if blockIndexEquiv m (j, other) <
                blockIndexEquiv m (i, bit) ∧
              σ (blockIndexEquiv m (i, bit)) ≤
                σ (blockIndexEquiv m (j, other))
          then 1 else 0 := by
  rw [matchingPermutationInversions_card_eq_doubleSum]
  let indicator : Fin (2 * m) → Fin (2 * m) → ℕ :=
    fun a b => if b < a ∧ σ a ≤ σ b then 1 else 0
  have houter := Fintype.sum_equiv (blockIndexEquiv m)
    (fun p : Fin m × Fin 2 =>
      ∑ b : Fin (2 * m), indicator (blockIndexEquiv m p) b)
    (fun a : Fin (2 * m) =>
      ∑ b : Fin (2 * m), indicator a b)
    (fun _ => rfl)
  rw [← houter]
  have hinner (p : Fin m × Fin 2) :=
    Fintype.sum_equiv (blockIndexEquiv m)
      (fun q : Fin m × Fin 2 =>
        indicator (blockIndexEquiv m p) (blockIndexEquiv m q))
      (fun b : Fin (2 * m) => indicator (blockIndexEquiv m p) b)
      (fun _ => rfl)
  simp_rw [← hinner]
  simp only [Fintype.sum_prod_type, indicator]

/-- Four comparisons between an earlier pair slot and a later one. -/
def crossSlotInversions {m : ℕ}
    (σ : Equiv.Perm (Fin (2 * m))) (earlier later : Fin m) : ℕ :=
  (if σ (blockFirst later) ≤ σ (blockFirst earlier) then 1 else 0) +
  (if σ (blockSecond later) ≤ σ (blockFirst earlier) then 1 else 0) +
  (if σ (blockFirst later) ≤ σ (blockSecond earlier) then 1 else 0) +
  (if σ (blockSecond later) ≤ σ (blockSecond earlier) then 1 else 0)

private theorem blockIndexEquiv_val {m : ℕ}
    (i : Fin m) (bit : Fin 2) :
    (blockIndexEquiv m (i, bit)).val = 2 * i.val + bit.val := by
  fin_cases bit <;>
    simp [blockIndexEquiv, finProdFinEquiv]; omega

private theorem blockIndex_lt_iff_slot_lt_of_ne
    {m : ℕ} (later earlier : Fin m)
    (hne : later ≠ earlier) (bit other : Fin 2) :
    blockIndexEquiv m (earlier, other) <
      blockIndexEquiv m (later, bit) ↔ earlier < later := by
  rw [Fin.lt_def, Fin.lt_def,
    blockIndexEquiv_val, blockIndexEquiv_val]
  have hdiff : earlier.val ≠ later.val := by
    intro h
    exact hne (Fin.ext h).symm
  omega

private theorem blockIndex_inversion_local
    {m : ℕ} (σ : Equiv.Perm (Fin (2 * m)))
    (horiented : ∀ i : Fin m,
      σ (blockFirst i) < σ (blockSecond i))
    (later earlier : Fin m) :
    (∑ bit : Fin 2, ∑ other : Fin 2,
      if blockIndexEquiv m (earlier, other) <
            blockIndexEquiv m (later, bit) ∧
          σ (blockIndexEquiv m (later, bit)) ≤
            σ (blockIndexEquiv m (earlier, other))
      then 1 else 0) =
      if earlier < later then crossSlotInversions σ earlier later else 0 := by
  rcases lt_trichotomy earlier later with hlt | heq | hgt
  · have hne : later ≠ earlier := hlt.ne'
    simp_rw [blockIndex_lt_iff_slot_lt_of_ne later earlier hne]
    simp only [hlt, true_and, ite_true, Fin.sum_univ_two,
      blockIndexEquiv_zero, blockIndexEquiv_one,
      crossSlotInversions]
    omega
  · subst earlier
    simp only [lt_irrefl, ite_false, Fin.sum_univ_two]
    simp [blockIndexEquiv_zero, blockIndexEquiv_one,
      blockFirst, blockSecond]
    simpa only [blockFirst, blockSecond] using horiented later
  · have hne : later ≠ earlier := hgt.ne
    simp_rw [blockIndex_lt_iff_slot_lt_of_ne later earlier hne]
    simp [hgt.not_gt]

theorem matchingPermutationInversions_card_eq_pairSum
    {m : ℕ} (σ : Equiv.Perm (Fin (2 * m)))
    (horiented : ∀ i : Fin m,
      σ (blockFirst i) < σ (blockSecond i)) :
    (matchingPermutationInversions σ).card =
      ∑ later : Fin m, ∑ earlier : Fin m,
        if earlier < later then
          crossSlotInversions σ earlier later else 0 := by
  rw [matchingPermutationInversions_card_eq_blockSum]
  apply Finset.sum_congr rfl
  intro later _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro earlier _
  exact blockIndex_inversion_local σ horiented later earlier

private theorem crossSlotInversions_mod_two_eq_alternation
    {m : ℕ} (σ : Equiv.Perm (Fin (2 * m)))
    (horiented : ∀ i : Fin m,
      σ (blockFirst i) < σ (blockSecond i))
    (earlier later : Fin m) (hlt : earlier < later) :
    (crossSlotInversions σ earlier later) % 2 =
      if MatchingChordsStrictlyAlternate
          (σ (blockFirst earlier)).val
          (σ (blockSecond earlier)).val
          (σ (blockFirst later)).val
          (σ (blockSecond later)).val
      then 1 else 0 := by
  let a := (σ (blockFirst earlier)).val
  let b := (σ (blockSecond earlier)).val
  let c := (σ (blockFirst later)).val
  let d := (σ (blockSecond later)).val
  have hne (u v : Fin 2) :
      σ (blockIndexEquiv m (later, u)) ≠
        σ (blockIndexEquiv m (earlier, v)) := by
    intro h
    have hp := (blockIndexEquiv m).injective (σ.injective h)
    exact hlt.ne (congrArg Prod.fst hp).symm
  have hca : σ (blockFirst later) ≠ σ (blockFirst earlier) := by
    simpa only [blockIndexEquiv_zero] using hne 0 0
  have hda : σ (blockSecond later) ≠ σ (blockFirst earlier) := by
    simpa only [blockIndexEquiv_zero,
      blockIndexEquiv_one] using hne 1 0
  have hcb : σ (blockFirst later) ≠ σ (blockSecond earlier) := by
    simpa only [blockIndexEquiv_zero,
      blockIndexEquiv_one] using hne 0 1
  have hdb : σ (blockSecond later) ≠ σ (blockSecond earlier) := by
    simpa only [blockIndexEquiv_one] using hne 1 1
  have hle (x y : Fin (2 * m)) (hxy : x ≠ y) :
      x ≤ y ↔ x.val < y.val := by
    constructor
    · intro h
      have hs : x.val ≠ y.val := fun hv => hxy (Fin.ext hv)
      exact lt_of_le_of_ne (Fin.le_def.mp h) hs
    · intro h
      exact Fin.le_def.mpr h.le
  have hpairwise := matchingChords_crossSlotInversions_mod_two
    a b c d (Fin.lt_def.mp (horiented earlier))
      (Fin.lt_def.mp (horiented later))
      (fun h => hca (Fin.ext h.symm))
      (fun h => hda (Fin.ext h.symm))
      (fun h => hcb (Fin.ext h.symm))
      (fun h => hdb (Fin.ext h.symm))
  simpa only [crossSlotInversions,
    hle _ _ hca, hle _ _ hda,
    hle _ _ hcb, hle _ _ hdb,
    a, b, c, d] using hpairwise

/-- One unordered pair of directed matching slots is counted when its
four endpoint labels alternate in the ambient vertex order. -/
noncomputable def matchingPairSlotCrossings {m : ℕ}
    (σ : Equiv.Perm (Fin (2 * m))) :
    Finset (Fin m × Fin m) :=
  Finset.univ.filter (fun pair =>
    pair.2 < pair.1 ∧
      MatchingChordsStrictlyAlternate
        (σ (blockFirst pair.2)).val
        (σ (blockSecond pair.2)).val
        (σ (blockFirst pair.1)).val
        (σ (blockSecond pair.1)).val)

theorem matchingPermutationInversions_mod_two_eq_slotCrossings
    {m : ℕ} (σ : Equiv.Perm (Fin (2 * m)))
    (horiented : ∀ i : Fin m,
      σ (blockFirst i) < σ (blockSecond i)) :
    ((matchingPermutationInversions σ).card : ZMod 2) =
      ((matchingPairSlotCrossings σ).card : ZMod 2) := by
  classical
  let alternate (earlier later : Fin m) : Prop :=
    MatchingChordsStrictlyAlternate
      (σ (blockFirst earlier)).val (σ (blockSecond earlier)).val
      (σ (blockFirst later)).val (σ (blockSecond later)).val
  have hterm (earlier later : Fin m) :
      ((if earlier < later then crossSlotInversions σ earlier later
        else 0 : ℕ) : ZMod 2) =
      (if earlier < later ∧ alternate earlier later then 1 else 0 : ZMod 2) := by
    by_cases hlt : earlier < later
    · have hmod := crossSlotInversions_mod_two_eq_alternation
        σ horiented earlier later hlt
      have hcast : ((crossSlotInversions σ earlier later : ℕ) : ZMod 2) =
          (if alternate earlier later then 1 else 0 : ZMod 2) := by
        have hcast' :=
          (ZMod.natCast_eq_natCast_iff'
            (crossSlotInversions σ earlier later)
            (if alternate earlier later then 1 else 0) 2).2
            (by
              by_cases halt : alternate earlier later
              · simpa [alternate, halt] using hmod
              · simpa [alternate, halt] using hmod)
        simpa only [Nat.cast_ite, Nat.cast_one,
          Nat.cast_zero] using hcast'
      simpa [hlt, alternate] using hcast
    · simp [hlt]
  calc
    ((matchingPermutationInversions σ).card : ZMod 2) =
        ∑ later : Fin m, ∑ earlier : Fin m,
          ((if earlier < later then crossSlotInversions σ earlier later
            else 0 : ℕ) : ZMod 2) := by
      rw [matchingPermutationInversions_card_eq_pairSum σ horiented]
      simp
    _ = ∑ later : Fin m, ∑ earlier : Fin m,
          (if earlier < later ∧ alternate earlier later
            then 1 else 0 : ZMod 2) := by
      apply Finset.sum_congr rfl
      intro later _
      apply Finset.sum_congr rfl
      intro earlier _
      exact hterm earlier later
    _ = ((matchingPairSlotCrossings σ).card : ZMod 2) := by
      simp only [matchingPairSlotCrossings, Finset.card_filter,
        Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      rw [← Finset.univ_product_univ, Finset.sum_product]

/-- The permutation sign of a sorted-pair endpoint word is the parity
of its strictly alternating unordered chord pairs. -/
theorem matchingPermutation_sign_eq_crossingParity
    {m : ℕ} (σ : Equiv.Perm (Fin (2 * m)))
    (horiented : ∀ i : Fin m,
      σ (blockFirst i) < σ (blockSecond i)) :
    Equiv.Perm.sign σ =
      (-1 : ℤˣ) ^ (matchingPairSlotCrossings σ).card := by
  rw [matchingPermutation_sign_eq_negOne_pow_inversions]
  have hmod := (ZMod.natCast_eq_natCast_iff'
    (matchingPermutationInversions σ).card
    (matchingPairSlotCrossings σ).card 2).mp
      (matchingPermutationInversions_mod_two_eq_slotCrossings
        σ horiented)
  have htwo : (-1 : ℤˣ) ^ 2 = 1 := by norm_num
  exact pow_eq_pow_of_modEq hmod htwo

/-- The directed-pair permutation chosen by the canonical ordered
representation of one selected perfect edge set. -/
noncomputable def matchingCanonicalPermutation
    {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (selected : Finset (Fin e))
    (hperfect : IsPerfectSelection edges selected) :
    Equiv.Perm (Fin (2 * m)) :=
  orderedPermutation edges selected hperfect
    ((Fintype.equivFinOfCardEq
      (by simpa only [Fintype.card_coe] using
        perfectSelection_card edges selected hperfect)).symm)
    (fun _ => 0)

/-- Intrinsic matching sign equals the crossing parity of unordered
selected chord pairs, counted in the canonical pair-slot enumeration.
Only increasing endpoint orientation is required; no planar embedding
or Kasteleyn orientation enters this identity. -/
theorem matchingSetSign_eq_negOne_pow_chordCrossings
    {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (selected : Finset (Fin e))
    (hperfect : IsPerfectSelection edges selected)
    (hforward : ∀ row ∈ selected,
      (edges row).source < (edges row).target) :
    matchingSetSign edges selected hperfect =
      (-1 : ℤ) ^
        (matchingPairSlotCrossings
          (matchingCanonicalPermutation edges selected hperfect)).card := by
  let σ := matchingCanonicalPermutation edges selected hperfect
  have hsign : matchingSetSign edges selected hperfect =
      ((Equiv.Perm.sign σ : ℤˣ) : ℤ) := by
    exact matchingSetSign_eq_canonicalPermutationSign
      edges selected hperfect
  have horiented : ∀ i : Fin m,
      σ (blockFirst i) < σ (blockSecond i) := by
    intro i
    let enumeration : Fin m ≃ {row : Fin e // row ∈ selected} :=
      ((Fintype.equivFinOfCardEq
        (by simpa only [Fintype.card_coe] using
          perfectSelection_card edges selected hperfect)).symm)
    simpa [σ, matchingCanonicalPermutation,
      orderedPermutation_first, orderedPermutation_second,
      orientedSource, orientedTarget] using
      hforward (enumeration i).val (enumeration i).property
  have hcross := matchingPermutation_sign_eq_crossingParity
    σ horiented
  rw [hsign, hcross]
  simp [σ]

end SymPlGH.Algorithm.Pfaffian
