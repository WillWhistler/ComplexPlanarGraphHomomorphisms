module

public import SymPlGH.Problem.BoundHostFirstReturn

/-!
# Preserve live host reads through a first-return splice

A host row may retain arbitrary non-corner occurrences. Its
projected cyclic order follows the first return to the kept
flags. Reading at a retained corner fixes the start of that row.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Source.MapCode SymPlGH.Source.Permutation Equiv.Perm SymPlGH.Record.BoundHostSlot

/-- Filtering two cyclic rotations of a list gives cyclic rotations. -/
theorem filter_rotated {A : Type*} {xs ys : List A} (rotated : xs ~r ys)
    (keep : A → Bool) : xs.filter keep ~r ys.filter keep := by
  obtain ⟨index,inside,moved⟩ := List.isRotated_iff_mod.mp rotated
  rw [← moved,List.rotate_eq_drop_append_take inside,List.filter_append]
  conv_lhs => rw [← List.take_append_drop index xs, List.filter_append]
  exact List.isRotated_append

/-- The corners of a bound host row are distinct. -/
theorem boundHostCorners_nodup {row : List BoundHostSlot} (distinct : row.Nodup) :
    (boundHostCorners row).Nodup := by
  unfold boundHostCorners
  apply List.Nodup.filterMap _ distinct
  intro x y s left right
  cases x <;> cases y <;> simp_all

/-- The corners of a rotated host row are a rotation of the original corners. -/
theorem boundHostCorners_rotate (before after : List BoundHostSlot)
    (s : CheckerboardSocketPair) :
    boundHostCorners (before ++ corner s :: after) ~r s :: boundHostCorners (after ++ before) := by
  simp only [boundHostCorners,List.filterMap_append,List.filterMap_cons,Sum.getLeft?_inl]
  simpa only [List.cons_append] using
    (List.isRotated_append (l := before.filterMap Sum.getLeft?) (l' := s :: after.filterMap Sum.getLeft?))

/-- An exact cyclic projection for each written row implies the
based live-contour invariant on the numbered first return. -/
theorem LiveBoundHostContoursRead.splice {m n : ℕ} {hosts : List (List BoundHostSlot)}
    {old : Equiv.Perm (Fin m)} {next : Equiv.Perm (Fin n)}
    {black : Fin m → Bool} {live : Fin n → Bool}
    {oldSocket : Fin m → CheckerboardSocketPair} {nextSocket : Fin n → CheckerboardSocketPair}
    (read : LiveBoundHostContoursRead old black oldSocket hosts)
    (keep : Fin n ↪ Fin m) (retains : Fin m → Bool)
    (marked : ∀ x, retains x = true ↔ x ∈ Set.range keep)
    (named : ∀ j, nextSocket j = oldSocket (keep j))
    (colour : ∀ j, live j = true → black (keep j) = true)
    (sameBlack : ∀ a b, old.SameCycle a b → black a = true → black b = true)
    (retainSocket : CheckerboardSocketPair → Bool)
    (retainMarked : ∀ j, black j = true → retainSocket (oldSocket j) = retains j)
    (returned : ∀ j, black (keep j) = true → FirstReturnSegment old (Set.range keep) (keep j) (keep (next j)))
    (write : List BoundHostSlot → List BoundHostSlot)
    (projects : ∀ w ∈ hosts, boundHostCorners (write w) ~r (boundHostCorners w).filter retainSocket)
    (distinct : ∀ w ∈ hosts, w.Nodup → (write w).Nodup) :
    LiveBoundHostContoursRead next live nextSocket (hosts.map write) := by
  intro d active
  let site := nextSocket d
  let mark := corner site
  let oldOrbit := orbitPortList old (keep d)
  let nextOrbit := orbitPortList next d
  have blackHere := colour d active
  have keptHere : retainSocket site = true :=
    (congrArg retainSocket (named d)).trans
      ((retainMarked (keep d) blackHere).trans ((marked _).mpr (Set.mem_range_self d)))
  have owns (w : List BoundHostSlot) (there : w ∈ hosts) : mark ∈ write w ↔ mark ∈ w := by
    change corner site ∈ write w ↔ corner site ∈ w
    rw [← mem_boundHostCorners,← mem_boundHostCorners,(projects w there).mem_iff,List.mem_filter,keptHere]
    simp
  obtain ⟨before,after,selected,once,tail⟩ := read (keep d) blackHere
  change boundHostCorners (after ++ before) = (oldOrbit.drop 1).map oldSocket at tail
  change hosts.filter (fun row => decide (corner (oldSocket (keep d)) ∈ row)) =
    [before ++ corner (oldSocket (keep d)) :: after] at selected
  rw [← named d] at selected once
  let row := before ++ mark :: after
  change hosts.filter (fun w => decide (mark ∈ w)) = [row] at selected
  have present : row ∈ hosts := List.mem_of_mem_filter (selected.symm ▸ List.mem_cons_self)
  have printed : (hosts.map write).filter (fun w => decide (mark ∈ w)) = [write row] := by
    rw [List.filter_map]
    change (hosts.filter (fun w => decide (mark ∈ write w))).map write = [write row]
    conv_lhs => rw [List.filter_congr (fun w there => Bool.decide_congr (owns w there))]
    rw [selected,List.map_cons,List.map_nil]
  have original : boundHostCorners row ~r oldOrbit.map oldSocket := by
    have ordered := boundHostCorners_rotate before after site
    rw [tail] at ordered
    have turn := orbitPortList_cons_head old (keep d)
    change oldOrbit = keep d :: oldOrbit.drop 1 at turn
    have starts : oldOrbit.map oldSocket = site :: (oldOrbit.drop 1).map oldSocket := by
      conv_lhs => rw [turn,List.map_cons,← named d]
    rw [starts]
    exact ordered
  have faceBlack (j : Fin m) (seen : old.SameCycle (keep d) j) : black j = true :=
    sameBlack _ _ seen blackHere
  have comparison := orbitPortList_map_firstReturn old next keep d retains marked
    (fun j same => returned j (faceBlack _ same))
  change nextOrbit.map keep = oldOrbit.filter retains at comparison
  have projected : (oldOrbit.map oldSocket).filter retainSocket = nextOrbit.map nextSocket := by
    rw [List.filter_map]
    have same : oldOrbit.filter (retainSocket ∘ oldSocket) = oldOrbit.filter retains := by
      apply List.filter_congr
      intro j seen
      exact retainMarked j (faceBlack _ ((mem_orbitPortList_iff_sameCycle old (keep d) j).mp seen))
    rw [same,← comparison,List.map_map]
    exact List.map_congr_left (fun j _ => (named j).symm)
  have newOrder : boundHostCorners (write row) ~r nextOrbit.map nextSocket := by
    rw [← projected]
    exact (projects row present).trans (filter_rotated original retainSocket)
  have newDistinct := distinct row present once
  have atMark : mark ∈ write row := (owns row present).mpr (List.mem_append_right _ List.mem_cons_self)
  obtain ⟨head,rear,cut⟩ := List.append_of_mem atMark
  refine ⟨head,rear,printed.trans (congrArg List.singleton cut),cut ▸ newDistinct,?_⟩
  rw [cut] at newOrder newDistinct
  have rotateNew := (boundHostCorners_rotate head rear site).symm.trans newOrder
  have headNext := orbitPortList_cons_head next d
  change nextOrbit = d :: nextOrbit.drop 1 at headNext
  have starts : nextOrbit.map nextSocket = site :: (nextOrbit.drop 1).map nextSocket := by
    conv_lhs => rw [headNext,List.map_cons]
  rw [starts] at rotateNew
  exact rotated_cons_tail_eq site _ _
    ((boundHostCorners_rotate head rear site).nodup_iff.mp (boundHostCorners_nodup newDistinct)) rotateNew

end SymPlGH.Record
