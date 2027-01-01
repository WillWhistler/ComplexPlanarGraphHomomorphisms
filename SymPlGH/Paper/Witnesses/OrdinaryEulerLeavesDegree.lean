module

public import SymPlGH.Paper.Witnesses.OrdinaryEulerLeaves
public import SymPlGH.Paper.Witnesses.OrdinaryEulerLeavesDouble

/-!
# Degrees after adding leaves

Adding `c v` right leaves at every left vertex `v` raises the degree of `v` by `c v`
(`Leaves.leftDegree_addLeaves`).
-/

@[expose] public section

namespace SymPlGH.Paper.Witnesses

namespace Leaves

variable {Q : SymPlGH.TwoSorted.GraphCode}

theorem sum_indicator_eq_count {l : ℕ} (L : List (Fin l)) (v : Fin l) :
    (L.map fun u => if u.val = v.val then 1 else 0).sum = L.count v := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.map_cons, List.sum_cons, ih, List.count_cons]
    by_cases h : a = v
    · subst h
      simp [Nat.add_comm]
    · have : a.val ≠ v.val := fun e => h (Fin.ext e)
      simp [this, h]

theorem leftDegree_withLeaves (L : List (Fin Q.leftVertices)) (v : Fin Q.leftVertices) :
    leftDegree (withLeaves Q L) v = leftDegree Q v + L.count v := by
  unfold leftDegree
  rw [Finset.card_filter, Finset.card_filter,
    ← Fintype.sum_equiv (leafEdge Q L) _ _ (fun _ => rfl), Fintype.sum_sum_type]
  simp only [get_old, get_leaf]
  congr 1
  rw [← sum_indicator_eq_count L v, ← Fin.sum_univ_fun_getElem]
  simp only [List.get_eq_getElem]

/-- **Leaves raise the degree**: after adding `c v` leaves at every left vertex `v`, the degree of
`v` is its old degree plus `c v`. -/
theorem leftDegree_addLeaves (c : ℕ → ℕ) (v : Fin Q.leftVertices) :
    leftDegree (addLeaves Q c) v = leftDegree Q v + c v.val := by
  exact (leftDegree_withLeaves (rootList Q.leftVertices c) v).trans (by rw [rootList_count])

end Leaves

end SymPlGH.Paper.Witnesses
