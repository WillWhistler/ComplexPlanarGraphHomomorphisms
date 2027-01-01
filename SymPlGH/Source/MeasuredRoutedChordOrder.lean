module

public import SymPlGH.Source.CyclicPortShift
public import SymPlGH.Source.OrientedCyclePairing

/-!
# Preserve chord order when a geometric cut reads a rotation

The measured successor can read either the printed successor or its
inverse. The same numeric interleaving test gives the physical
noncrossing condition in either orientation and at every cut.
-/

@[expose] public section

namespace SymPlGH.Source

variable {n : ℕ}

/-- A rank map commuting with the cyclic successor becomes the
original numbering when cut at its own image of the first port. -/
theorem cyclicPortShift_rank_of_commutes (f : Fin n → Fin n) (positive : 0 < n)
    (forward : Function.Semiconj f (finRotate n) (finRotate n)) (i : Fin n) :
    cyclicPortShift (f ⟨0,positive⟩) (f i) = i := by
  let root : Fin n := ⟨0,positive⟩
  let start := f root
  have zero : (root : ℕ) = 0 := rfl
  have visit : finCycle i root = i := Fin.ext (by
    rw [finCycle_apply,Fin.val_add,zero,zero_add,Nat.mod_eq_of_lt i.isLt])
  have read : f i = finCycle i start := by
    have equal := forward.iterate_right i.val root
    rw [← finCycle_eq_finRotate_iterate (k := i),visit] at equal
    exact equal
  change cyclicPortShift start (f i) = i
  apply Fin.ext
  rw [cyclicPortShift_val,read,finCycle_apply,Fin.val_add]
  have startLt := start.isLt
  have iLt := i.isLt
  by_cases small : start.val+i.val < n
  · rw [Nat.mod_eq_of_lt small,ite_eq_left (by omega)]
    omega
  · have wrapped : (start.val+i.val)%n = start.val+i.val-n := by
      rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    rw [wrapped,ite_eq_right (by omega)]
    omega

end SymPlGH.Source
