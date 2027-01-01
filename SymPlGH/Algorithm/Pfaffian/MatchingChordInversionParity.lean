module

public import SymPlGH.Algorithm.Pfaffian.MatchingChordCrossingParity
public import SymPlGH.Algorithm.Pfaffian.MatchingRepresentationSign

/-!
# Four-endpoint inversion parity of two sorted matching chords

For two matched pairs listed as `(a,b),(c,d)` with `a<b` and `c<d`,
their contribution to the inversion count of the endpoint word is odd
exactly when the endpoints strictly alternate. The result is stated
without edge weights and remains valid for nested or disjoint chords.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open scoped Classical

/-- Strict alternation of two chords, each oriented by increasing
endpoint labels. -/
def MatchingChordsStrictlyAlternate (a b c d : ℕ) : Prop :=
  (a < c ∧ c < b ∧ b < d) ∨
    (c < a ∧ a < d ∧ d < b)

/-- The chord-crossing relation `Edge.crossesChordVia` is strict alternation when both
edges point from their smaller endpoint to their larger endpoint. -/
theorem Edge.crossesChordVia_iff_strictlyAlternate
    {K : Type} {n : ℕ} (first second : Edge K n)
    (hfirst : first.source < first.target)
    (hsecond : second.source < second.target) :
    second.CrossesChordVia (fun vertex => vertex)
        first.source first.target ↔
      MatchingChordsStrictlyAlternate first.source.val first.target.val
        second.source.val second.target.val := by
  simp only [Edge.CrossesChordVia, MatchingChordsStrictlyAlternate,
    Fin.lt_def]
  constructor <;> intro h <;> omega

/-- The four cross-slot comparisons have odd inversion parity exactly
for alternating chords. A nested pair contributes two inversions,
and swapping the pair slots changes the count by four. -/
theorem matchingChords_crossSlotInversions_mod_two
    (a b c d : ℕ) (hab : a < b) (hcd : c < d)
    (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) :
    ((if c < a then 1 else 0) +
      (if d < a then 1 else 0) +
      (if c < b then 1 else 0) +
      (if d < b then 1 else 0)) % 2 =
      if MatchingChordsStrictlyAlternate a b c d then 1 else 0 := by
  classical
  unfold MatchingChordsStrictlyAlternate
  split_ifs <;> omega

/-- Inverted position pairs of a permutation of ordered vertices. -/
def matchingPermutationInversions {n : ℕ}
    (σ : Equiv.Perm (Fin n)) :
    Finset (Σ _ : Fin n, Fin n) :=
  (Equiv.Perm.finPairsLT n).filter
    (fun pair => σ pair.1 ≤ σ pair.2)

/-- Mathlib's permutation sign agrees with its inversion-product
presentation on a finite ordered vertex set. -/
theorem matchingPermutation_sign_eq_signAux {n : ℕ}
    (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign σ = Equiv.Perm.signAux σ := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one =>
      simp [Equiv.Perm.signAux_one]
  | swap_mul σ x y hxy ih =>
      rw [map_mul, Equiv.Perm.signAux_mul,
        Equiv.Perm.sign_swap hxy,
        Equiv.Perm.signAux_swap hxy, ih]

theorem matchingPermutation_sign_eq_negOne_pow_inversions {n : ℕ}
    (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign σ =
      (-1 : ℤˣ) ^ (matchingPermutationInversions σ).card := by
  rw [matchingPermutation_sign_eq_signAux]
  change (∏ pair ∈ Equiv.Perm.finPairsLT n,
      if σ pair.1 ≤ σ pair.2 then (-1 : ℤˣ) else 1) = _
  rw [← Finset.prod_filter]
  exact Finset.prod_const _

/-- Unordered pairs of selected edge occurrences whose oriented
endpoints strictly alternate. The strict edge-index inequality counts
each pair once, including in a multigraph with parallel edge labels. -/
noncomputable def matchingStrictCrossingPairs {K : Type} {N e : ℕ}
    (edges : Fin e → Edge K N)
    (selected : Finset (Fin e)) : Finset (Fin e × Fin e) :=
  Finset.univ.filter (fun pair =>
    pair.1 < pair.2 ∧ pair.1 ∈ selected ∧ pair.2 ∈ selected ∧
      MatchingChordsStrictlyAlternate
        (edges pair.1).source.val (edges pair.1).target.val
        (edges pair.2).source.val (edges pair.2).target.val)

theorem mem_matchingStrictCrossingPairs {K : Type} {N e : ℕ}
    (edges : Fin e → Edge K N)
    (selected : Finset (Fin e)) (first second : Fin e) :
    (first, second) ∈ matchingStrictCrossingPairs edges selected ↔
      first < second ∧ first ∈ selected ∧ second ∈ selected ∧
        MatchingChordsStrictlyAlternate
          (edges first).source.val (edges first).target.val
          (edges second).source.val (edges second).target.val := by
  simp [matchingStrictCrossingPairs]

/-- The intrinsic matching sign is the ordinary permutation sign of
its canonical directed-pair word. No orientation assumption is needed
for this exact intermediate identity. -/
theorem matchingSetSign_eq_canonicalPermutationSign
    {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (selected : Finset (Fin e))
    (hperfect : IsPerfectSelection edges selected) :
    matchingSetSign edges selected hperfect =
      ((Equiv.Perm.sign
        (orderedPermutation edges selected hperfect
          ((Fintype.equivFinOfCardEq
            (by simpa only [Fintype.card_coe] using
              perfectSelection_card edges selected hperfect)).symm)
          (fun _ => 0)) : ℤˣ) : ℤ) := by
  unfold matchingSetSign canonicalOrderedRepresentation
  exact matchingSign_representationOf_zeroFlip edges selected hperfect _

end SymPlGH.Algorithm.Pfaffian
