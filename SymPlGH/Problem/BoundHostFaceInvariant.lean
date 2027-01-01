module

public import SymPlGH.Problem.Initial.InitialBoundHostContours
public import SymPlGH.Problem.Fielded.FieldedRootRosterReplay
public import SymPlGH.Source.Map.MapOrbitPortListCyclicRow
public import SymPlGH.Source.FinRotateFirstReturn

/-!
# Read the original face contours in the live host roster

A based host row keeps its full ordered list of mixed slots.
Projecting to corners reads the exact positive face orbit in
original names. Deleting a different host leaves the row intact.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Source.Permutation
open SymPlGH.Algorithm.Pfaffian SymPlGH.TwoSorted SymPlGH.Record.BoundHostSlot Equiv.Perm
open SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold

/-- The based row at each live black flag has its own ordered
original corner projection. Non-corner occurrences are retained
in the same physical row. -/
def LiveBoundHostContoursRead {n : ℕ} (turn : Equiv.Perm (Fin n)) (black : Fin n → Bool)
    (socket : Fin n → CheckerboardSocketPair) (hosts : List (List BoundHostSlot)) : Prop :=
  ∀ d, black d = true →
    let mark := corner (socket d)
    ∃ before after : List BoundHostSlot,
      hosts.filter (fun row => decide (mark ∈ row)) = [before ++ mark :: after] ∧
      (before ++ mark :: after).Nodup ∧
      boundHostCorners (after ++ before) = ((orbitPortList turn d).drop 1).map socket

/-- The orbit port list maps along a successor. -/
theorem orbitPortList_map_of_successor {m n : ℕ} (old : Equiv.Perm (Fin m)) (next : Equiv.Perm (Fin n))
    (keep : Fin n ↪ Fin m) (d : Fin n)
    (turn : ∀ j ∈ orbitPortList next d, keep (next j) = old (keep j)) :
    (orbitPortList next d).map keep = orbitPortList old (keep d) := by
  let orbit := orbitPortList next d
  let row := orbit.map keep
  have positive : 0 < row.length := by simpa only [row,List.length_map] using orbitPortList_nonempty next d
  have distinct := (orbitPortList_nodup next d).map keep.injective
  have step (i : Fin row.length) : old (row.get i) = row.get (finRotate row.length i) := by
    let j : Fin orbit.length := ⟨i.val,by simpa only [row,List.length_map] using i.isLt⟩
    let k : Fin orbit.length := ⟨(finRotate row.length i).val,
      by simpa only [row,List.length_map] using (finRotate row.length i).isLt⟩
    have here : orbit.get j ∈ orbit := List.get_mem _ _
    have same := orbitPortList_next_eq_rotation next d (orbit.get j) here
    change orbit.next orbit[j.val] _ = next orbit[j.val] at same
    rw [List.next_getElem orbit (orbitPortList_nodup next d) j.val j.isLt] at same
    simp only [List.get_eq_getElem,row,List.getElem_map]
    change old (keep orbit[j.val]) = keep orbit[k.val]
    have ordered := (turn (orbit.get j) here).symm
    change old (keep orbit[j.val]) = keep (next orbit[j.val]) at ordered
    rw [ordered,← same]
    have sameIndex : (j.val+1)%orbit.length = k.val := by
      change _ = (finRotate row.length i).val
      symm
      simpa only [pow_one,row,List.length_map,j] using finRotate_pow_value i 1
    exact congrArg (fun a : Fin orbit.length => keep (orbit.get a)) (Fin.ext sameIndex)
  have result := orbitPortList_eq_of_cyclicRow old row positive distinct step
  have first : row.get ⟨0,positive⟩ = keep d := by
    simp only [List.get_eq_getElem,row,List.getElem_map]
    exact congrArg keep (by rw [← List.head_eq_getElem]; exact orbitPortList_head next d)
  rw [first] at result
  exact result.symm

/-- If an edit preserves a black orbit on all of its surviving
flags, removing the retired host leaves its entire mixed row
and its based corner order untouched. -/
theorem LiveBoundHostContoursRead.retire {m n : ℕ} {hosts : List (List BoundHostSlot)}
    {old : Equiv.Perm (Fin m)} {next : Equiv.Perm (Fin n)}
    {black : Fin m → Bool} {live : Fin n → Bool}
    {oldSocket : Fin m → CheckerboardSocketPair} {nextSocket : Fin n → CheckerboardSocketPair}
    (read : LiveBoundHostContoursRead old black oldSocket hosts)
    (keep : Fin n ↪ Fin m) (retired : Fin m) (away : ∀ j, keep j ≠ retired)
    (named : ∀ j, nextSocket j = oldSocket (keep j))
    (injective : Function.Injective oldSocket)
    (colour : ∀ j, live j = true → black (keep j) = true)
    (turn : ∀ d, live d = true → ∀ j ∈ orbitPortList next d, keep (next j) = old (keep j)) :
    LiveBoundHostContoursRead next live nextSocket
      (hosts.filter (fun row => !decide (corner (oldSocket retired) ∈ row))) := by
  intro d active
  let a := corner (oldSocket (keep d))
  let gone := corner (oldSocket retired)
  obtain ⟨before,after,selected,distinct,placed⟩ := read (keep d) (colour d active)
  let row := before ++ a :: after
  have orbit := orbitPortList_map_of_successor old next keep d (turn d active)
  have different : a ≠ gone := fun h => away d (injective (Sum.inl.inj h))
  have noGone : gone ∉ row := by
    intro seen
    have inside : gone ∈ after ++ before := by
      rcases List.mem_append.mp seen with front | tail
      · exact List.mem_append_right _ front
      · rcases List.mem_cons.mp tail with eq | back
        · exact (different eq.symm).elim
        · exact List.mem_append_left _ back
    have inOrbit : oldSocket retired ∈ ((orbitPortList old (keep d)).drop 1).map oldSocket :=
      placed ▸ mem_boundHostCorners.mpr inside
    rw [← orbit,← List.map_drop,List.map_map] at inOrbit
    obtain ⟨j,_,hit⟩ := List.mem_map.mp inOrbit
    exact away j (injective hit)
  have selectedAgain :
      (hosts.filter (fun row => !decide (gone ∈ row))).filter (fun row => decide (a ∈ row)) = [row] := by
    rw [List.filter_comm,selected]
    change [row].filter (fun row => !decide (gone ∈ row)) = [row]
    simp [noGone]
  have sameTail :
      ((orbitPortList old (keep d)).drop 1).map oldSocket =
        ((orbitPortList next d).drop 1).map nextSocket := by
    rw [← orbit,← List.map_drop,List.map_map]
    exact List.map_congr_left (fun j _ => (named j).symm)
  change ∃ before after : List BoundHostSlot, _ ∧ _ ∧ _
  rw [named d]
  exact ⟨before,after,selectedAgain,distinct,placed.trans sameTail⟩

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} (D : FramedProductData P R)

private abbrev Input := FieldedNonzeroConnectedInput D.residuePalette
private abbrev graph (x : Input D) := x.val.val.val.val.graph
private abbrev source (x : Input D) := publicBlockFaceMap (graph D x)

attribute [local irreducible] publicBoundaryDiscMap

end SymPlGH.Record
