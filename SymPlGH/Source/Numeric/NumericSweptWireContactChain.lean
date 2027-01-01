module

public import SymPlGH.Source.Numeric.NumericSweptWireContactRows

/-!
# The active suffix of one measured directed wire

The active flag always pairs to the same original target.
The preceding intervals stay attached to their issued arms as
the next cut shortens that suffix.
-/

@[expose] public section

namespace SymPlGH.Source

/-- The uncut suffix of the wire still has its original target. -/
structure NumericSweptWireTail (target : ℕ) (state : NumericSweptWireContactState) : Prop where
  sameLength : state.1.2.length = state.1.1.length
  active : state.2 < state.1.1.length
  endsAt : target < state.1.1.length
  apart : state.2 ≠ target
  forward : state.1.2[state.2]? = some target
  backward : state.1.2[target]? = some state.2

/-- Advance the contact state past a gate without inserting a contact. -/
abbrev numericSweptWireAdvance (state : NumericSweptWireContactState) (gate : SweptWireAddress) :
    NumericSweptWireContactState :=
  numericSweptWireContactStep state ((false,0),gate)

namespace NumericSweptWireTail

variable {state : NumericSweptWireContactState} {target : ℕ}
  (tail : NumericSweptWireTail target state) (gate : SweptWireAddress)

/-- An advance keeps the old rotation entries. -/
theorem advance_oldRotation {a : ℕ} (old : a < state.1.1.length) :
    (numericSweptWireAdvance state gate).1.1[a]? = state.1.1[a]? :=
  numericSweptContactInsert_oldRotation _ _ old

include tail

/-- An advance repairs the mates of the target and the active dart. -/
theorem advance_oldMate {a : ℕ} (old : a < state.1.1.length) :
    (numericSweptWireAdvance state gate).1.2[a]? =
      if a = target then some (state.1.1.length+1)
      else if a = state.2 then some state.1.1.length else state.1.2[a]? := by
  simpa [tail.forward,numericSweptWireContactStep,numericSweptContactJobSource] using
    (numericSweptContactInsert_oldMate state.1 (state.2,gate) (d := a) (tail.sameLength.symm ▸ old))

/-- An advance appends two fresh darts paired with the active dart and the target. -/
theorem advance_freshRows :
    let next := numericSweptWireAdvance state gate
    let n := state.1.1.length
    next.1.1[n]? = some (n+1) ∧ next.1.1[n+1]? = some n ∧
      next.1.2[n]? = some state.2 ∧ next.1.2[n+1]? = some target := by
  simpa [tail.forward,numericSweptWireContactStep,numericSweptContactJobSource] using
    numericSweptContactInsert_newRows state.1 (state.2,gate) tail.sameLength

/-- The new forward arm keeps the original far mate of the cut segment. -/
theorem advance : NumericSweptWireTail target (numericSweptWireAdvance state gate) := by
  let next := numericSweptWireAdvance state gate
  obtain ⟨length,pairLength,active⟩ := numericSweptWireContactStep_lengths state ((false,0),gate)
  change next.1.1.length = state.1.1.length+2 at length
  change next.1.2.length = state.1.2.length+2 at pairLength
  change next.2 = state.1.1.length+1 at active
  have oldTarget := tail.advance_oldMate gate (a := target) tail.endsAt
  have fresh := tail.advance_freshRows gate
  have below := tail.endsAt
  refine ⟨pairLength.trans ((congrArg (·+2) tail.sameLength).trans length.symm),?_,?_,?_,?_,?_⟩
  · change next.2 < next.1.1.length
    omega
  · change target < next.1.1.length
    omega
  · change next.2 ≠ target
    omega
  · change next.1.2[next.2]? = some target
    rw [active]
    exact fresh.2.2.2
  · change next.1.2[target]? = some next.2
    rw [active]
    rw [ite_eq_left (Eq.refl target)] at oldTarget
    exact oldTarget

end NumericSweptWireTail

/-- Read both mate columns at every issued cut. The new backward
arm points to the preceding forward end, and the new forward arm
points to the next cut or to the original target. -/
structure NumericSweptWireChainRead (before : NumericSweptWireContactState) (target count : ℕ)
    (after : NumericSweptWireContactState) : Prop where
  tail : NumericSweptWireTail target after
  length : after.1.1.length = before.1.1.length+2*count
  active : after.2 = if count = 0 then before.2 else before.1.1.length+2*count-1
  oldRotation : ∀ a < before.1.1.length, after.1.1[a]? = before.1.1[a]?
  oldMate : ∀ a < before.1.1.length, a ≠ before.2 → a ≠ target → after.1.2[a]? = before.1.2[a]?
  firstMate : after.1.2[before.2]? = some (if count = 0 then target else before.1.1.length)
  freshRotation : ∀ i < count,
    let b := before.1.1.length+2*i
    after.1.1[b]? = some (b+1) ∧ after.1.1[b+1]? = some b
  freshBackward : ∀ i < count,
    after.1.2[before.1.1.length+2*i]? = some (if i = 0 then before.2 else before.1.1.length+2*i-1)
  freshForward : ∀ i < count,
    after.1.2[before.1.1.length+2*i+1]? = some (if i+1 = count then target else before.1.1.length+2*(i+1))

namespace NumericSweptWireChainRead

variable {before after : NumericSweptWireContactState} {target count : ℕ}
  (read : NumericSweptWireChainRead before target count after) (gate : SweptWireAddress)

include read

/-- Append one more measured contact to the same original suffix. -/
theorem advance (first : NumericSweptWireTail target before) :
    NumericSweptWireChainRead before target (count+1) (numericSweptWireAdvance after gate) := by
  let next := numericSweptWireAdvance after gate
  obtain ⟨newLength,_,newActive⟩ := numericSweptWireContactStep_lengths after ((false,0),gate)
  change next.1.1.length = after.1.1.length+2 at newLength
  change next.2 = after.1.1.length+1 at newActive
  let n := before.1.1.length
  have size : after.1.1.length = n+2*count := read.length
  have targetSmall : target < n := first.endsAt
  have firstSmall : before.2 < n := first.active
  have atActive : after.2 = if count = 0 then before.2 else n+2*count-1 := read.active
  obtain ⟨freshRotLeft,freshRotRight,freshMateLeft,freshMateRight⟩ := read.tail.advance_freshRows gate
  have nonempty : count+1 ≠ 0 := by omega
  refine ⟨read.tail.advance gate,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change next.1.1.length = n+2*(count+1)
    omega
  · change next.2 = (if count+1 = 0 then before.2 else n+2*(count+1)-1)
    rw [ite_eq_right nonempty]
    omega
  · intro a aOld
    have onPrior : a < after.1.1.length := by omega
    exact (NumericSweptWireTail.advance_oldRotation gate onPrior).trans (read.oldRotation a aOld)
  · intro a aOld offStart offTarget
    have onPrior : a < after.1.1.length := by omega
    have offActive : a ≠ after.2 := by
      by_cases zero : count = 0
      · rw [atActive,ite_eq_left zero]
        exact offStart
      · rw [atActive,ite_eq_right zero]
        omega
    rw [read.tail.advance_oldMate gate onPrior,ite_eq_right offTarget,ite_eq_right offActive]
    exact read.oldMate a aOld offStart offTarget
  · have onPrior : before.2 < after.1.1.length := by omega
    rw [read.tail.advance_oldMate gate onPrior,ite_eq_right first.apart,ite_eq_right nonempty]
    by_cases zero : count = 0
    · have same : before.2 = after.2 := by rw [atActive,ite_eq_left zero]
      rw [ite_eq_left same, size,zero,Nat.mul_zero,Nat.add_zero]
    · have different : before.2 ≠ after.2 := by rw [atActive,ite_eq_right zero]; omega
      rw [ite_eq_right different,read.firstMate,ite_eq_right zero]
  · intro i bound
    change next.1.1[n+2*i]? = some (n+2*i+1) ∧ next.1.1[n+2*i+1]? = some (n+2*i)
    by_cases newest : i = count
    · subst i
      rw [← size]
      exact ⟨freshRotLeft,freshRotRight⟩
    · have earlier : i < count := by omega
      obtain ⟨left,right⟩ := read.freshRotation i earlier
      have atLeft : n+2*i < after.1.1.length := by omega
      have atRight : n+2*i+1 < after.1.1.length := by omega
      exact ⟨(NumericSweptWireTail.advance_oldRotation gate atLeft).trans left,
        (NumericSweptWireTail.advance_oldRotation gate atRight).trans right⟩
  · intro i bound
    change next.1.2[n+2*i]? = some (if i = 0 then before.2 else n+2*i-1)
    by_cases newest : i = count
    · subst i
      calc
        _ = next.1.2[after.1.1.length]? := by rw [size]
        _ = some after.2 := freshMateLeft
        _ = _ := congrArg some atActive
    · have earlier : i < count := by omega
      have nonzero : count ≠ 0 := by omega
      have onPrior : n+2*i < after.1.1.length := by omega
      have offTarget : n+2*i ≠ target := by omega
      have offActive : n+2*i ≠ after.2 := by rw [atActive,ite_eq_right nonzero]; omega
      rw [read.tail.advance_oldMate gate onPrior,ite_eq_right offTarget,ite_eq_right offActive]
      exact read.freshBackward i earlier
  · intro i bound
    change next.1.2[n+2*i+1]? = some (if i+1 = count+1 then target else n+2*(i+1))
    by_cases newest : i = count
    · subst i
      rw [ite_eq_left rfl,← size]
      exact freshMateRight
    · have earlier : i < count := by omega
      have nonzero : count ≠ 0 := by omega
      have onPrior : n+2*i+1 < after.1.1.length := by omega
      have offTarget : n+2*i+1 ≠ target := by omega
      have offNewest : i+1 ≠ count+1 := by omega
      rw [read.tail.advance_oldMate gate onPrior,ite_eq_right offTarget,ite_eq_right offNewest]
      by_cases last : i+1 = count
      · have atLast : n+2*i+1 = after.2 := by rw [atActive,ite_eq_right nonzero]; omega
        rw [ite_eq_left atLast]
        congr 1
        omega
      · have offActive : n+2*i+1 ≠ after.2 := by rw [atActive,ite_eq_right nonzero]; omega
        rw [ite_eq_right offActive, read.freshForward i earlier, ite_eq_right last]

end NumericSweptWireChainRead

end SymPlGH.Source
