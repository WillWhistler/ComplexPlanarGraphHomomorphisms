module

public import SymPlGH.Algorithm.Pfaffian.MatchingSupportedCycleParity
public import SymPlGH.Algorithm.Pfaffian.MatchingCycleDirectionReorientation

/-!
# Reoriented matching signs from supported cycle parity

An odd-face orientation is a row flip applied after the original
alternating cycles have been constructed. State the required cycle
condition on those original cycles, with the flip character included,
and derive constant reoriented Pfaffian signs by induction. This
avoids transporting tagged factors through edge reversal.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open scoped Classical symmDiff

noncomputable section

/-- The direction condition for contributing alternating factors after
reorienting their original labelled edges by `flip`. -/
def HasNegativeSupportedReorientedDirections
    {K : Type} [Field K] {m e : ℕ}
    (edges : Fin e → Edge K (2 * m)) (flip : Fin e → Bool) : Prop :=
  ∀ (first second : Finset (Fin e))
    (hfirst : IsPerfectSelection edges first)
    (hsecond : IsPerfectSelection edges second)
    (_hfirstWeight : (∏ row ∈ first, (edges row).weight) ≠ 0)
    (_hsecondWeight : (∏ row ∈ second, (edges row).weight) ≠ 0)
    (cycle : Equiv.Perm
      {state : Fin (2 * m) × Bool //
        DiffersAt edges first second hfirst hsecond state.1})
    (hcycle : cycle ∈
      (alternatingDifferenceStep edges first second hfirst hsecond).cycleFactorsFinset)
    (state : {state : Fin (2 * m) × Bool //
      DiffersAt edges first second hfirst hsecond state.1})
    (hstate : state ∈ cycle.supportFinset)
    (k : ℕ) (hcard : cycle.supportFinset.card = 2 * k),
    state.val.2 = false →
      orientationCharacter flip
          (alternatingFactorEdges edges first second hfirst hsecond cycle) *
        alternatingFactorDirectionProduct edges first second
          hfirst hsecond cycle hcycle state hstate hcard = -1

/-- One cycle satisfying the reoriented direction condition preserves
the reoriented intrinsic sign of its two perfect selections. -/
theorem reorientedMatchingSetSign_cycleFlip_eq_of_negativeDirections
    {K : Type} {m e k : ℕ}
    (edges : Fin e → Edge K (2 * m)) (flip : Fin e → Bool)
    (first second : Finset (Fin e))
    (hfirst : IsPerfectSelection edges first)
    (hsecond : IsPerfectSelection edges second)
    (cycle : Equiv.Perm
      {state : Fin (2 * m) × Bool //
        DiffersAt edges first second hfirst hsecond state.1})
    (hcycle : cycle ∈
      (alternatingDifferenceStep edges first second hfirst hsecond).cycleFactorsFinset)
    (state : {state : Fin (2 * m) × Bool //
      DiffersAt edges first second hfirst hsecond state.1})
    (hstate : state ∈ cycle.supportFinset)
    (hcard : cycle.supportFinset.card = 2 * k)
    (hstart : state.val.2 = false)
    (hnegative :
      orientationCharacter flip
          (alternatingFactorEdges edges first second hfirst hsecond cycle) *
        alternatingFactorDirectionProduct edges first second
          hfirst hsecond cycle hcycle state hstate hcard = -1) :
    orientationCharacter flip first * matchingSetSign edges first hfirst =
      orientationCharacter flip
          (first ∆ alternatingFactorEdges edges first second
            hfirst hsecond cycle) *
        matchingSetSign edges
          (first ∆ alternatingFactorEdges edges first second
            hfirst hsecond cycle)
          (alternatingFactor_flip_perfect edges first second
            hfirst hsecond cycle hcycle) := by
  let cycleEdges := alternatingFactorEdges edges first second
    hfirst hsecond cycle
  let flipped := first ∆ cycleEdges
  let hflipped := alternatingFactor_flip_perfect edges first second
    hfirst hsecond cycle hcycle
  have hchar : orientationCharacter flip flipped =
      orientationCharacter flip first * orientationCharacter flip cycleEdges :=
    orientationCharacter_symmDiff flip first cycleEdges
  have hsign := matchingSetSign_alternatingFactor_flip_anySize
    edges first second hfirst hsecond cycle hcycle state hstate hcard hstart
  have hfirstSq :
      (orientationCharacter flip first * matchingSetSign edges first hfirst) *
        (orientationCharacter flip first * matchingSetSign edges first hfirst) = 1 := by
    calc
      _ = (orientationCharacter flip first * orientationCharacter flip first) *
          (matchingSetSign edges first hfirst *
            matchingSetSign edges first hfirst) := by ring
      _ = 1 := by rw [orientationCharacter_sq_one,
        matchingSetSign_sq_one]; norm_num
  have hflippedSq :
      (orientationCharacter flip flipped * matchingSetSign edges flipped hflipped) *
        (orientationCharacter flip flipped * matchingSetSign edges flipped hflipped) =
          1 := by
    calc
      _ = (orientationCharacter flip flipped * orientationCharacter flip flipped) *
          (matchingSetSign edges flipped hflipped *
            matchingSetSign edges flipped hflipped) := by ring
      _ = 1 := by rw [orientationCharacter_sq_one,
        matchingSetSign_sq_one]; norm_num
  apply (signs_eq_iff_mul_eq_one _ _ hfirstSq hflippedSq).mpr
  calc
    (orientationCharacter flip first * matchingSetSign edges first hfirst) *
        (orientationCharacter flip flipped * matchingSetSign edges flipped hflipped) =
      (orientationCharacter flip first * orientationCharacter flip first) *
        (orientationCharacter flip cycleEdges *
          (matchingSetSign edges first hfirst *
            matchingSetSign edges flipped hflipped)) := by rw [hchar]; ring
    _ = 1 * (orientationCharacter flip cycleEdges *
          (-alternatingFactorDirectionProduct edges first second
            hfirst hsecond cycle hcycle state hstate hcard)) := by
      rw [orientationCharacter_sq_one, hsign]
    _ = 1 := by
      nlinarith

/-- The reoriented intrinsic Pfaffian sign is constant on all
contributing perfect selections under the original-cycle criterion. -/
theorem reorientedMatchingSetSign_constant_on_supported_of_negativeDirections
    {K : Type} [Field K] {m e : ℕ}
    (edges : Fin e → Edge K (2 * m)) (flip : Fin e → Bool)
    (hnegative : HasNegativeSupportedReorientedDirections edges flip)
    (first second : Finset (Fin e))
    (hfirst : IsPerfectSelection edges first)
    (hsecond : IsPerfectSelection edges second)
    (hfirstWeight : (∏ row ∈ first, (edges row).weight) ≠ 0)
    (hsecondWeight : (∏ row ∈ second, (edges row).weight) ≠ 0) :
    orientationCharacter flip first * matchingSetSign edges first hfirst =
      orientationCharacter flip second * matchingSetSign edges second hsecond := by
  classical
  have main : ∀ n : ℕ,
      ∀ (left right : Finset (Fin e))
        (hleft : IsPerfectSelection edges left)
        (hright : IsPerfectSelection edges right),
        (∏ row ∈ left, (edges row).weight) ≠ 0 →
        (∏ row ∈ right, (edges row).weight) ≠ 0 →
        (left ∆ right).card = n →
          orientationCharacter flip left * matchingSetSign edges left hleft =
            orientationCharacter flip right * matchingSetSign edges right hright := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        intro left right hleft hright hleftWeight hrightWeight hcardDifference
        by_cases hempty : left ∆ right = ∅
        · have heq : left = right := Finset.symmDiff_eq_empty.mp hempty
          subst right
          rfl
        obtain ⟨row, hrow⟩ : (left ∆ right).Nonempty :=
          Finset.nonempty_iff_ne_empty.mpr hempty
        obtain ⟨initialState, hlabel⟩ :=
          symmDiff_edge_has_alternatingState
            edges left right hleft hright row hrow
        let step := alternatingDifferenceStep edges left right hleft hright
        let cycle := step.cycleOf initialState
        have hcycle : cycle ∈ step.cycleFactorsFinset :=
          alternatingDifference_cycleOf_mem_factors
            edges left right hleft hright initialState
        have hstate : initialState ∈ cycle.supportFinset := by
          rw [Equiv.Perm.mem_supportFinset_cycleOf_iff'
            (alternatingDifferenceStep_ne_self edges left right
              hleft hright initialState)]
        let cycleEdges := alternatingFactorEdges edges left right
          hleft hright cycle
        have hcycleRow : row ∈ cycleEdges :=
          Finset.mem_image.mpr ⟨initialState, hstate, hlabel⟩
        have hcycleNonempty : cycleEdges.Nonempty :=
          ⟨row, hcycleRow⟩
        have hcycleSubset : cycleEdges ⊆ left ∆ right :=
          alternatingFactorEdges_subset_symmDiff
            edges left right hleft hright cycle
        obtain ⟨start, hstartSupport, hstartTag⟩ :=
          alternatingFactor_exists_false_start edges left right
            hleft hright cycle hcycle
        obtain ⟨k, heven⟩ :=
          (alternatingDifference_factor_even_card
            edges left right hleft hright cycle hcycle).2
        have hcycleCard : cycle.supportFinset.card = 2 * k := by omega
        let flipped := left ∆ cycleEdges
        have hflipped : IsPerfectSelection edges flipped :=
          alternatingFactor_flip_perfect edges left right
            hleft hright cycle hcycle
        have hflippedWeight :
            (∏ row ∈ flipped, (edges row).weight) ≠ 0 :=
          weightProduct_flip_subset_symmDiff_ne_zero
            edges left right cycleEdges hcycleSubset
              hleftWeight hrightWeight
        have hdirection :
            orientationCharacter flip cycleEdges *
              alternatingFactorDirectionProduct edges left right
                hleft hright cycle hcycle start hstartSupport hcycleCard = -1 :=
          hnegative left right hleft hright hleftWeight hrightWeight
            cycle hcycle start
            hstartSupport k hcycleCard hstartTag
        have hsignStep :
            orientationCharacter flip left * matchingSetSign edges left hleft =
              orientationCharacter flip flipped *
                matchingSetSign edges flipped hflipped :=
          reorientedMatchingSetSign_cycleFlip_eq_of_negativeDirections
            edges flip left right hleft hright cycle hcycle start
              hstartSupport hcycleCard hstartTag hdirection
        have hremaining : (flipped ∆ right).card < n := by
          have hset : flipped ∆ right = (left ∆ right) \
              cycleEdges := by
            calc
              flipped ∆ right = (left ∆ right) ∆ cycleEdges := by
                dsimp only [flipped]
                ac_rfl
              _ = (left ∆ right) \ cycleEdges :=
                symmDiff_of_ge hcycleSubset
          rw [hset, Finset.card_sdiff_of_subset hcycleSubset,
            hcardDifference]
          have hpositive := Finset.card_pos.mpr hcycleNonempty
          have hle : cycleEdges.card ≤ n := by
            rw [← hcardDifference]
            exact Finset.card_le_card hcycleSubset
          omega
        exact hsignStep.trans
          (ih _ hremaining flipped right hflipped hright
            hflippedWeight hrightWeight rfl)
  exact main (first ∆ second).card first second hfirst hsecond
    hfirstWeight hsecondWeight rfl

end
end SymPlGH.Algorithm.Pfaffian
