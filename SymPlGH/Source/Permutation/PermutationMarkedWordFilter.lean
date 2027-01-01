module

public import SymPlGH.Source.Permutation.PermutationMarkedWordDropSuffix

/-!
# Filter a cyclic word of exact marked returns

Rotate an omitted point to the head, erase it from the marked
return, and rotate the surviving word back. The surviving order
therefore describes the true first return for any Boolean filter.
-/

@[expose] public section

namespace SymPlGH.Source.Permutation

open Equiv Equiv.Perm

variable {A : Type*} [DecidableEq A]

/-- Changing the starting point of a distinct marked word preserves
its successor permutation and its marked set. -/
theorem FirstReturnOnMarked.append_rotate
    (permutation : Equiv.Perm A) (first second : List A)
    (distinct : (first ++ second).Nodup)
    (known : FirstReturnOnMarked permutation {a | a ∈ first ++ second}
      (List.formPerm (first ++ second))) :
    FirstReturnOnMarked permutation {a | a ∈ second ++ first}
      (List.formPerm (second ++ first)) := by
  have sameSet : {a | a ∈ second ++ first} = {a | a ∈ first ++ second} := by
    ext a
    simp [List.mem_append, or_comm]
  have sameCycle : List.formPerm (second ++ first) = List.formPerm (first ++ second) := by
    rw [← List.rotate_append_length_eq first second]
    exact List.formPerm_rotate _ distinct _
  rw [sameSet, sameCycle]
  exact known

/-- The marked return on the retained points follows their original
cyclic order, including empty and singleton results. -/
theorem FirstReturnOnMarked.filter_formPerm
    (permutation : Equiv.Perm A) (keep : A → Bool) (word : List A)
    (distinct : word.Nodup)
    (known : FirstReturnOnMarked permutation {a | a ∈ word} (List.formPerm word)) :
    FirstReturnOnMarked permutation {a | a ∈ word.filter keep}
      (List.formPerm (word.filter keep)) := by
  by_cases omitPoint : ∃ point ∈ word, keep point = false
  · obtain ⟨point, member, omitThis⟩ := omitPoint
    obtain ⟨before, after, shape⟩ := List.append_of_mem member
    have beforeDistinct : (before ++ point :: after).Nodup := shape ▸ distinct
    have beforeReturn : FirstReturnOnMarked permutation {a | a ∈ before ++ point :: after}
        (List.formPerm (before ++ point :: after)) := shape ▸ known
    have shift := beforeReturn.append_rotate permutation before (point :: after) beforeDistinct
    have shiftedDistinct : (point :: (after ++ before)).Nodup :=
      (List.perm_append_comm (l₁ := before) (l₂ := point :: after)).nodup_iff.mp beforeDistinct
    have dropped := FirstReturnOnMarked.dropHead_formPerm permutation point (after ++ before)
      shiftedDistinct shift
    have oldTailDistinct := (List.nodup_cons.mp shiftedDistinct).2
    have reshift := dropped.append_rotate permutation after before oldTailDistinct
    have newDistinct : (before ++ after).Nodup :=
      (List.perm_append_comm (l₁ := after) (l₂ := before)).nodup_iff.mp oldTailDistinct
    have shorter : (before ++ after).length < word.length := by
      rw [shape]
      simp
    have rest := FirstReturnOnMarked.filter_formPerm permutation keep (before ++ after) newDistinct reshift
    rw [shape]
    simpa only [List.filter_append, List.filter_cons, omitThis, Bool.false_eq_true, ite_false] using rest
  · have hkeep (point : A) (member : point ∈ word) : keep point = true := by
      cases value : keep point
      · exact (omitPoint ⟨point, member, value⟩).elim
      · rfl
    have identity : word.filter keep = word := List.filter_eq_self.mpr hkeep
    rw [identity]
    exact known
termination_by word.length
decreasing_by exact shorter

end SymPlGH.Source.Permutation
