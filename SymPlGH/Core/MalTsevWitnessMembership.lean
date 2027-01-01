module

public import SymPlGH.Core.MalTsevWitnessFrame

/-!
# Membership from a Mal'tsev witness table

A common-prefix witness table supports a direct membership scan.
Starting at its base witness, process coordinates from left to right.
At coordinate `i`, query witnesses for the current and requested
values. If their prefixes agree, a Mal'tsev combination changes the
current value while preserving the earlier coordinates. A failed
query or prefix test rejects the requested tuple.

The algorithm below is a finite executable recursion over the tuple
length. Its exact correctness is proved; a standard TM2 implementation
and bit-cost bound remain separate.
-/

@[expose] public section

namespace SymPlGH.Core

open SymPlGH

variable {D : Type*} [DecidableEq D] {n : ℕ}
variable {relation : (Fin n → D) → Prop}

/-- One coordinate update, returning `none` when the two witness
values have no common-prefix certificate. -/
def MalTsevWitnessTable.membershipStep
    (table : MalTsevWitnessTable relation)
    (operation : D → D → D → D)
    (target current : Fin n → D)
    (i : Fin n) : Option (Fin n → D) :=
  match table.query i (current i), table.query i (target i) with
  | some first, some second =>
      if ∀ j : Fin n, j.val < i.val → first j = second j then
        some (tupleTernaryOperation operation current first second)
      else none
  | _, _ => none

/-- A successful update stays inside every relation preserved by the
operation, provided the current tuple was inside it. -/
theorem MalTsevWitnessTable.membershipStep_sound
    (table : MalTsevWitnessTable relation)
    (operation : D → D → D → D)
    (hpreserves : PreservesRelation operation relation)
    (target current next : Fin n → D)
    (i : Fin n)
    (hcurrent : relation current)
    (hstep : table.membershipStep operation target current i =
      some next) :
    relation next := by
  unfold membershipStep at hstep
  cases hfirst : table.query i (current i) with
  | none => simp [hfirst] at hstep
  | some first =>
      cases hsecond : table.query i (target i) with
      | none => simp [hfirst, hsecond] at hstep
      | some second =>
          have hdetails : (∀ j : Fin n, j < i →
              first j = second j) ∧
              tupleTernaryOperation operation current first second = next := by
            simpa [hfirst, hsecond] using hstep
          rw [← hdetails.2]
          exact hpreserves current first second hcurrent
            (table.sound i (current i) first hfirst).1
            (table.sound i (target i) second hsecond).1

/-- A successful step preserves the already matched prefix and
matches the requested value at its new coordinate. -/
theorem MalTsevWitnessTable.membershipStep_prefix
    (table : MalTsevWitnessTable relation)
    (operation : D → D → D → D)
    (hmalTsev : IsMalTsev operation)
    (target current next : Fin n → D)
    (i : Fin n)
    (hmatched : ∀ j : Fin n, j.val < i.val →
      current j = target j)
    (hstep : table.membershipStep operation target current i =
      some next) :
    ∀ j : Fin n, j.val ≤ i.val → next j = target j := by
  unfold membershipStep at hstep
  cases hfirst : table.query i (current i) with
  | none => simp [hfirst] at hstep
  | some first =>
      cases hsecond : table.query i (target i) with
      | none => simp [hfirst, hsecond] at hstep
      | some second =>
          have hdetails : (∀ j : Fin n, j < i →
              first j = second j) ∧
              tupleTernaryOperation operation current first second = next := by
            simpa [hfirst, hsecond] using hstep
          obtain ⟨hprefix, heq⟩ := hdetails
          subst next
          intro j hj
          by_cases hlt : j.val < i.val
          · change operation (current j) (first j) (second j) = target j
            rw [hprefix j (Fin.lt_def.mpr hlt),
              hmalTsev.2, hmatched j hlt]
          · have hji : j = i := by
              apply Fin.ext
              omega
            subst j
            change operation (current i) (first i) (second i) = target i
            rw [(table.sound i (current i) first hfirst).2,
              hmalTsev.1,
              (table.sound i (target i) second hsecond).2]

/-- If the target belongs to the relation, every prefix-matching
current tuple has a successful next step. -/
theorem MalTsevWitnessTable.membershipStep_complete
    (table : MalTsevWitnessTable relation)
    (operation : D → D → D → D)
    (target current : Fin n → D)
    (i : Fin n)
    (htarget : relation target)
    (hcurrent : relation current)
    (hmatched : ∀ j : Fin n, j.val < i.val →
      current j = target j) :
    ∃ next, table.membershipStep operation target current i =
      some next := by
  obtain ⟨first, hfirst⟩ := table.complete i current hcurrent
  obtain ⟨second, hsecond⟩ := table.complete i target htarget
  have hprefix : ∀ j : Fin n, j.val < i.val →
      first j = second j :=
    table.commonPrefix i (current i) (target i)
      first second hfirst hsecond
      ⟨current, target, hcurrent, htarget, rfl, rfl, hmatched⟩
  have hcondition : ∀ j : Fin n, j < i →
      first j = second j := by
    intro j hj
    exact hprefix j (Fin.lt_def.mp hj)
  exact ⟨tupleTernaryOperation operation current first second,
    by simpa [membershipStep, hfirst, hsecond] using hcondition⟩

/-- Process a specified number of initial coordinates. The extra
`k<n` check makes the recursion total at every natural input. -/
def MalTsevWitnessTable.membershipPrefix
    (table : MalTsevWitnessTable relation)
    (operation : D → D → D → D)
    (target : Fin n → D) : ℕ → Option (Fin n → D)
  | 0 => table.base
  | k + 1 =>
      (table.membershipPrefix operation target k).bind fun current =>
        if h : k < n then
          table.membershipStep operation target current ⟨k, h⟩
        else some current

/-- The complete scan decides membership by the presence of a final
tuple. The output tuple itself equals the requested target. -/
def MalTsevWitnessTable.decideMembership
    (table : MalTsevWitnessTable relation)
    (operation : D → D → D → D)
    (target : Fin n → D) : Bool :=
  (table.membershipPrefix operation target n).isSome

/-- Every successful partial scan is a relation tuple matching the
requested prefix. -/
theorem MalTsevWitnessTable.membershipPrefix_sound
    (table : MalTsevWitnessTable relation)
    (operation : D → D → D → D)
    (hmalTsev : IsMalTsev operation)
    (hpreserves : PreservesRelation operation relation)
    (target : Fin n → D)
    (length : ℕ) (hle : length ≤ n)
    (current : Fin n → D)
    (hrun : table.membershipPrefix operation target length =
      some current) :
    relation current ∧
      ∀ j : Fin n, j.val < length → current j = target j := by
  induction length generalizing current with
  | zero =>
      change table.base = some current at hrun
      exact ⟨table.base_sound current hrun, by simp⟩
  | succ length ih =>
      have hlt : length < n := by omega
      cases hprevious : table.membershipPrefix operation target length with
      | none =>
          simp [membershipPrefix, hprevious] at hrun
      | some previous =>
          have hstep : table.membershipStep operation target previous
              ⟨length, hlt⟩ = some current := by
            simpa [membershipPrefix, hprevious, hlt] using hrun
          obtain ⟨hrelation, hmatched⟩ :=
            ih (by omega) previous hprevious
          refine ⟨table.membershipStep_sound operation hpreserves
            target previous current ⟨length, hlt⟩ hrelation hstep, ?_⟩
          intro j hj
          exact table.membershipStep_prefix operation hmalTsev
            target previous current ⟨length, hlt⟩
            (by intro q hq; exact hmatched q hq)
            hstep j (by change j.val ≤ length; omega)

/-- A member never causes the scan to reject at an intermediate
coordinate. -/
theorem MalTsevWitnessTable.membershipPrefix_complete
    (table : MalTsevWitnessTable relation)
    (operation : D → D → D → D)
    (hmalTsev : IsMalTsev operation)
    (hpreserves : PreservesRelation operation relation)
    (target : Fin n → D) (htarget : relation target)
    (length : ℕ) (hle : length ≤ n) :
    ∃ current,
      table.membershipPrefix operation target length =
        some current := by
  induction length with
  | zero =>
      obtain ⟨witness, hwitness⟩ :=
        table.base_complete target htarget
      exact ⟨witness, hwitness⟩
  | succ length ih =>
      have hlt : length < n := by omega
      obtain ⟨previous, hprevious⟩ := ih (by omega)
      obtain ⟨hrelation, hmatched⟩ :=
        table.membershipPrefix_sound operation hmalTsev
          hpreserves target length (by omega)
          previous hprevious
      obtain ⟨current, hstep⟩ :=
        table.membershipStep_complete operation target previous
          ⟨length, hlt⟩ htarget hrelation hmatched
      refine ⟨current, ?_⟩
      simpa [membershipPrefix, hprevious, hlt] using hstep

/-- The finite scan decides membership in the represented relation.
For an empty relation it returns false; for a nullary nonempty
relation it uses the base witness and performs no coordinate steps. -/
theorem MalTsevWitnessTable.decideMembership_eq_true_iff
    (table : MalTsevWitnessTable relation)
    (operation : D → D → D → D)
    (hmalTsev : IsMalTsev operation)
    (hpreserves : PreservesRelation operation relation)
    (target : Fin n → D) :
    table.decideMembership operation target = true ↔
      relation target := by
  constructor
  · intro hyes
    cases hrun : table.membershipPrefix operation target n with
    | none =>
        simp [decideMembership, hrun] at hyes
    | some current =>
        obtain ⟨hcurrent, hmatched⟩ :=
          table.membershipPrefix_sound operation hmalTsev
            hpreserves target n le_rfl current hrun
        have heq : current = target := by
          funext j
          exact hmatched j (by omega)
        simpa [heq] using hcurrent
  · intro htarget
    obtain ⟨current, hrun⟩ :=
      table.membershipPrefix_complete operation hmalTsev
        hpreserves target htarget n le_rfl
    simp [decideMembership, hrun]

end SymPlGH.Core
