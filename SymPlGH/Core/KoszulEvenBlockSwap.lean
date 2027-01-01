module

public import SymPlGH.Core.AppendDartPhase
public import SymPlGH.Core.EvenFlow

/-!
# Interchanging even blocks in a Koszul source order

Swapping two contiguous blocks changes the odd inversion parity by the
product of their total odd parities. This elementary fact is independent
of graph topology. It applies to changing the order of two whole even
tensor vertices, provided their destination dart ranks are distinct.
-/

@[expose] public section

namespace SymPlGH.Statement.OddInversions

variable {α : Type}

/-- Total parity of a list of homogeneous letters. -/
def listOddMass (odd : α → Bool) (letters : List α) : ZMod 2 :=
  ∑ i : Fin letters.length,
    if odd (letters.get i) then 1 else 0

/-- The cross phase of a concatenation `first ++ second` against `third` is the sum of the cross
    phases of `first` and of `second` against `third`. -/
theorem listCrossPhase_append_left
    (odd : α → Bool) (rank : α → ℕ)
    (first second third : List α) :
    listCrossPhase odd rank (first ++ second) third =
      listCrossPhase odd rank first third +
        listCrossPhase odd rank second third := by
  let e := appendIndexEquiv first second
  unfold listCrossPhase
  calc
    (∑ i : Fin (first ++ second).length,
      ∑ j : Fin third.length,
        if odd ((first ++ second).get i) ∧ odd (third.get j) ∧
            rank ((first ++ second).get i) > rank (third.get j)
        then (1 : ZMod 2) else 0) =
      ∑ i : Fin first.length ⊕ Fin second.length,
        ∑ j : Fin third.length,
          if odd ((first ++ second).get (e.symm i)) ∧
              odd (third.get j) ∧
              rank ((first ++ second).get (e.symm i)) >
                rank (third.get j)
          then 1 else 0 := by
      apply Fintype.sum_equiv e
      intro i
      simp
    _ = (∑ i : Fin first.length,
          ∑ j : Fin third.length,
            if odd (first.get i) ∧ odd (third.get j) ∧
                rank (first.get i) > rank (third.get j)
            then (1 : ZMod 2) else 0) +
        (∑ i : Fin second.length,
          ∑ j : Fin third.length,
            if odd (second.get i) ∧ odd (third.get j) ∧
                rank (second.get i) > rank (third.get j)
            then 1 else 0) := by
      simp [e]

/-- The cross phase against a concatenation is the sum of the cross phases against the parts. -/
theorem listCrossPhase_append_right
    (odd : α → Bool) (rank : α → ℕ)
    (first second third : List α) :
    listCrossPhase odd rank first (second ++ third) =
      listCrossPhase odd rank first second +
        listCrossPhase odd rank first third := by
  let e := appendIndexEquiv second third
  unfold listCrossPhase
  calc
    (∑ i : Fin first.length,
      ∑ j : Fin (second ++ third).length,
        if odd (first.get i) ∧ odd ((second ++ third).get j) ∧
            rank (first.get i) > rank ((second ++ third).get j)
        then (1 : ZMod 2) else 0) =
      ∑ i : Fin first.length,
        ∑ j : Fin second.length ⊕ Fin third.length,
          if odd (first.get i) ∧
              odd ((second ++ third).get (e.symm j)) ∧
              rank (first.get i) >
                rank ((second ++ third).get (e.symm j))
          then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      apply Fintype.sum_equiv e
      intro j
      simp
    _ = (∑ i : Fin first.length,
          ∑ j : Fin second.length,
            if odd (first.get i) ∧ odd (second.get j) ∧
                rank (first.get i) > rank (second.get j)
            then (1 : ZMod 2) else 0) +
        (∑ i : Fin first.length,
          ∑ j : Fin third.length,
            if odd (first.get i) ∧ odd (third.get j) ∧
                rank (first.get i) > rank (third.get j)
            then 1 else 0) := by
      simp only [e, Fintype.sum_sum_type,
        append_get_inl, append_get_inr,
        Finset.sum_add_distrib]

end SymPlGH.Statement.OddInversions
