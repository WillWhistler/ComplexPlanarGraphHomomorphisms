module

public import SymPlGH.Core.MalTsevFrameGeneration

/-!
# Pinning the first coordinate with one ternary round

A set of full witnesses for each value available under the pin,
plus the input frame, can be closed under one ternary step and
filtered by the pin. The result is a frame for the pinned relation.
Two-coordinate projected saturation supplies the availability
hypothesis. This theorem is semantic; the source-paid programs are
separate.
-/

@[expose] public section

namespace SymPlGH.Core

open SymPlGH

variable {D : Type*} {n : ℕ}

/-- A tuple is a seed when it lies in the frame or is available. -/
def PinRoundSeed
    (frame available : (Fin n → D) → Prop)
    (tuple : Fin n → D) : Prop :=
  frame tuple ∨ available tuple

/-- The tuples obtained from seeds by at most one coordinatewise application of the ternary
    operation. -/
def PinRoundCandidates
    (operation : D → D → D → D)
    (frame available : (Fin n → D) → Prop)
    (tuple : Fin n → D) : Prop :=
  PinRoundSeed frame available tuple ∨
    ∃ first second third,
      PinRoundSeed frame available first ∧
      PinRoundSeed frame available second ∧
      PinRoundSeed frame available third ∧
      tuple = tupleTernaryOperation operation first second third

/-- The same one-round construction pins the next coordinate of a
prefix already fixed by the relation. The explicit constant-prefix
hypothesis is needed when the common-prefix query index is before
the newly pinned coordinate. -/
def IndexedPinRoundFrame
    (operation : D → D → D → D)
    (frame available : (Fin n → D) → Prop)
    (pinIndex : Fin n) (value : D)
    (tuple : Fin n → D) : Prop :=
  PinRoundCandidates operation frame available tuple ∧
    tuple pinIndex = value

/-- One round of pinning produces a frame. -/
theorem indexedPinRoundFrame_isFrame
    (operation : D → D → D → D)
    (hmalTsev : IsMalTsev operation)
    (relation frame available : (Fin n → D) → Prop)
    (hpreserves : PreservesRelation operation relation)
    (hframe : MalTsevFrame relation frame)
    (havailable : ∀ tuple, available tuple → relation tuple)
    (pinIndex : Fin n) (value : D)
    (hconstant : ∀ first second,
      relation first → relation second →
      ∀ j : Fin n, j.val < pinIndex.val →
        first j = second j)
    (hcoverage : ∀ (i : Fin n) (tuple : Fin n → D),
      relation tuple → tuple pinIndex = value →
      ∃ witness, available witness ∧
        witness pinIndex = value ∧
        witness i = tuple i) :
    MalTsevFrame
      (fun tuple => relation tuple ∧
        tuple pinIndex = value)
      (IndexedPinRoundFrame operation frame available
        pinIndex value) := by
  have hseed : ∀ tuple,
      PinRoundSeed frame available tuple → relation tuple := by
    intro tuple htuple
    rcases htuple with hframeTuple | havailableTuple
    · exact hframe.subset tuple hframeTuple
    · exact havailable tuple havailableTuple
  have hcandidates : ∀ tuple,
      PinRoundCandidates operation frame available tuple →
        relation tuple := by
    intro tuple htuple
    rcases htuple with hseedTuple |
      ⟨first, second, third, hfirst, hsecond,
        hthird, rfl⟩
    · exact hseed tuple hseedTuple
    · exact hpreserves first second third
        (hseed first hfirst) (hseed second hsecond)
        (hseed third hthird)
  refine ⟨?_, ?_, ?_⟩
  · intro tuple htuple
    exact ⟨hcandidates tuple htuple.1, htuple.2⟩
  · intro tuple htuple
    obtain ⟨witness, hwitness, hpin, _⟩ :=
      hcoverage pinIndex tuple htuple.1 htuple.2
    exact ⟨witness, Or.inl (Or.inr hwitness), hpin⟩
  · intro i first second hfirst hsecond hprefix
    obtain ⟨current, hcurrent, hcurrentPin,
      hcurrentValue⟩ :=
      hcoverage i first hfirst.1 hfirst.2
    by_cases hi : i.val ≤ pinIndex.val
    · have hsecondValue : current i = second i := by
        by_cases hlt : i.val < pinIndex.val
        · rw [hcurrentValue,
            hconstant first second
              hfirst.1 hsecond.1 i hlt]
        · have heq : i = pinIndex := by
            apply Fin.ext
            omega
          subst i
          rw [hcurrentPin, hsecond.2]
      refine ⟨current, current,
        ⟨Or.inl (Or.inr hcurrent), hcurrentPin⟩,
        ⟨Or.inl (Or.inr hcurrent), hcurrentPin⟩,
        hcurrentValue, hsecondValue, ?_⟩
      intro j hj
      rfl
    · have hpinEarlier : pinIndex.val < i.val := by
        omega
      obtain ⟨pairFirst, pairSecond,
        hpairFirst, hpairSecond, hpairFirstValue,
        hpairSecondValue, hpairPrefix⟩ :=
        hframe.commonPrefix i first second
          hfirst.1 hsecond.1 hprefix
      let next := tupleTernaryOperation operation
        current pairFirst pairSecond
      have hnextPin : next pinIndex = value := by
        change operation (current pinIndex)
          (pairFirst pinIndex)
          (pairSecond pinIndex) = value
        rw [hpairPrefix pinIndex hpinEarlier,
          hmalTsev.2, hcurrentPin]
      refine ⟨current, next,
        ⟨Or.inl (Or.inr hcurrent), hcurrentPin⟩,
        ⟨Or.inr ⟨current, pairFirst, pairSecond,
          Or.inr hcurrent, Or.inl hpairFirst,
          Or.inl hpairSecond, rfl⟩, hnextPin⟩,
        hcurrentValue, ?_, ?_⟩
      · change operation (current i) (pairFirst i)
          (pairSecond i) = second i
        rw [hcurrentValue, hpairFirstValue,
          hmalTsev.1, hpairSecondValue]
      · intro j hj
        change current j = operation (current j)
          (pairFirst j) (pairSecond j)
        rw [hpairPrefix j hj, hmalTsev.2]

end SymPlGH.Core
