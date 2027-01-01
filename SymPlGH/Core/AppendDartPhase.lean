module

public import SymPlGH.Core.AppendDartPositions

/-!
# Odd inversion phase of an appended letter list

An appended list has internal inversions in each part and cross
inversions from a first-part letter to a second-part letter. The
opposite cross direction contributes nothing. This finite-sum lemma
is independent of graph incidence and applies to the source-letter
and pairing-block concatenation of hyperbolic subdivision.
-/

@[expose] public section

namespace SymPlGH.Statement.OddInversions

variable {α : Type}

/-- Inversion parity of a list of odd/even ranked letters. -/
def listOddPhase (odd : α → Bool) (rank : α → ℕ)
    (letters : List α) : ZMod 2 :=
  ∑ first : Fin letters.length,
    ∑ second : Fin letters.length,
      if first < second ∧
          odd (letters.get first) ∧
          odd (letters.get second) ∧
          rank (letters.get first) >
            rank (letters.get second)
      then 1 else 0

/-- Cross inversions from a first list to a later second list. -/
def listCrossPhase (odd : α → Bool) (rank : α → ℕ)
    (first second : List α) : ZMod 2 :=
  ∑ left : Fin first.length,
    ∑ right : Fin second.length,
      if odd (first.get left) ∧ odd (second.get right) ∧
          rank (first.get left) > rank (second.get right)
      then 1 else 0

/-- The odd inversion phase of a concatenation is the sum of the phases of the parts and the phase
    of the cross inversions. -/
theorem listOddPhase_append
    (odd : α → Bool) (rank : α → ℕ)
    (first second : List α) :
    listOddPhase odd rank (first ++ second) =
      listOddPhase odd rank first +
        listOddPhase odd rank second +
        listCrossPhase odd rank first second := by
  let positionEquiv := appendIndexEquiv first second
  unfold listOddPhase listCrossPhase
  calc
    (∑ i : Fin (first ++ second).length,
      ∑ j : Fin (first ++ second).length,
        if i < j ∧ odd ((first ++ second).get i) ∧
            odd ((first ++ second).get j) ∧
            rank ((first ++ second).get i) >
              rank ((first ++ second).get j)
        then (1 : ZMod 2) else 0) =
      ∑ i : Fin first.length ⊕ Fin second.length,
        ∑ j : Fin first.length ⊕ Fin second.length,
          if positionEquiv.symm i < positionEquiv.symm j ∧
              odd ((first ++ second).get (positionEquiv.symm i)) ∧
              odd ((first ++ second).get (positionEquiv.symm j)) ∧
              rank ((first ++ second).get (positionEquiv.symm i)) >
                rank ((first ++ second).get (positionEquiv.symm j))
          then 1 else 0 := by
      apply Fintype.sum_equiv positionEquiv
      intro i
      apply Fintype.sum_equiv positionEquiv
      intro j
      simp [positionEquiv]
    _ = (∑ i : Fin first.length,
          ∑ j : Fin first.length,
            if i < j ∧ odd (first.get i) ∧
                odd (first.get j) ∧
                rank (first.get i) > rank (first.get j)
            then (1 : ZMod 2) else 0) +
        (∑ i : Fin second.length,
          ∑ j : Fin second.length,
            if i < j ∧ odd (second.get i) ∧
                odd (second.get j) ∧
                rank (second.get i) > rank (second.get j)
            then (1 : ZMod 2) else 0) +
        (∑ i : Fin first.length,
          ∑ j : Fin second.length,
            if odd (first.get i) ∧ odd (second.get j) ∧
                rank (first.get i) > rank (second.get j)
            then (1 : ZMod 2) else 0) := by
      simp only [Fintype.sum_sum_type]
      simp [positionEquiv]
      rw [Finset.sum_add_distrib]
      ring

end SymPlGH.Statement.OddInversions
