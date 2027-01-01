module

public import SymPlGH.Problem.Chronological.ChronologicalDegreeTwoRootReplay
public import SymPlGH.Source.Permutation.PermutationFormPermMappedWord

/-!
# Read the support and turn of a live decorated root

Cutting a root at an original dart identifies its cyclic row.
The same row contains exactly the flags on that physical root.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Source.Permutation

variable {n : ℕ} {turn : Equiv.Perm (Fin n)} {name : Fin n → ℕ}
  {words : List (List DecoratedRootSlot)} {word : List DecoratedRootSlot} {d : Fin n}

/-- The undecorated flags of a read root are the original orbit
starting at any of its marked flags, up to cyclic rotation. -/
theorem LiveRootContoursRead.rotated (read : LiveRootContoursRead turn name words)
    (member : word ∈ words) (atRoot : (false,name d) ∈ word) :
    rootContourFlags word ~r (orbitPortList turn d).map name := by
  obtain ⟨before,after,selected,_,rest⟩ := read d
  have found := List.mem_filter.mpr ⟨member,decide_eq_true atRoot⟩
  change word ∈ words.filter (fun w => decide ((false,name d) ∈ w)) at found
  change words.filter (fun w => decide ((false,name d) ∈ w)) = _ at selected
  rw [selected,List.mem_singleton] at found
  have first : d :: (orbitPortList turn d).drop 1 = orbitPortList turn d := by
    have nonempty := List.ne_nil_of_length_pos (orbitPortList_nonempty turn d)
    simpa only [List.drop_one,orbitPortList_head] using List.cons_head_tail nonempty
  rw [found]
  have projected : rootContourFlags (before ++ (false,name d) :: after) =
      rootContourFlags before ++ name d :: rootContourFlags after := List.filterMap_append
  have cyclic : (name d :: rootContourFlags after) ++ rootContourFlags before = (orbitPortList turn d).map name := by
    change name d :: (rootContourFlags after ++ rootContourFlags before) = _
    have flags : rootContourFlags (after ++ before) = rootContourFlags after ++ rootContourFlags before :=
      List.filterMap_append
    rw [← flags,rest]
    exact congrArg (List.map name) first
  rw [projected,← cyclic]
  exact List.isRotated_append

end SymPlGH.Record
