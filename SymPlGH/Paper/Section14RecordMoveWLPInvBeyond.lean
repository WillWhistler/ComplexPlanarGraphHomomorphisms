module

public import SymPlGH.Paper.Section14RecordMoveWLPInvWords

/-!
# The content of the face beyond after the move at an unshaded doubled leaf (proof of Lemma 14.23)

The old content of the face beyond has items spelling the strings of its reading `A F C` (`F` the far side of `U`),
and the emitted vector has items spelling the new items and then the near side of `U` (`LeafLegsLaw`). The items
before and after `U` keep their strings after the move, since they are no sides of `U`, and so do the new items. So
the new content of the face beyond has items spelling the strings of its reading `A N C`, one block for each item,
and its target is the string of its reading (`wlpStep_beyond`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

variable {K : RecordKit} {Kt : SymPlGH.Decision.Even.Open.OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop}
  {Gen : NVal → Prop} {ops : KitFormOps K Kt letters bank Gen} {lk : LeafEmission} {r r' : Record} {d : ℕ}

/-- The string of an item of the program stays when nodes are appended to the program. -/
theorem itemWord_progExt (r : Record) (more : WordProgram) (it : RItem) (hn : it.node < r.program.length) :
    ({ r with program := r.program ++ more } : Record).itemWord it = r.itemWord it := by
  unfold Record.itemWord
  rcases it with ⟨key, side, node⟩
  rcases side with _ | (_ | _) <;>
    simp [crossWord, WordProgram.word_append _ _ (show node < r.program.length from hn)] <;> rfl

theorem item_word_ne_of_inProgram {ws : WordProgram} (hne : ∀ p < ws.length, ws.word p ≠ []) {it : Item} (h : it.InProgram ws) :
    it.word ws ≠ [] := by
  cases it with
  | node i b =>
    have hi : i < ws.length := h
    cases b
    · exact hne i hi
    · simp only [Item.word, WordNode.dualWord, ne_eq, List.map_eq_nil_iff, List.reverse_eq_nil_iff]
      exact hne i hi
  | wire a => simp [Item.word]

/-- **No item before or after the far side of `U`, nor a new one, is a side of `U`.** -/
theorem beyond_not_U (hI : StageInv K letters r) {U : Option (ℕ × ℕ × Bool)} (hF : LeafFaces r d U)
    {it : RItem} (hit : it ∈ r.wlpPre d ∨ it ∈ r.wlpSuf d U ∨ it ∈ (r.leafInterval d).flatMap (fun t => t.2.ritems)) :
    it.side.isSome → it.key ∉ leafUKey U := by
  intro hside hk
  rcases U with _ | ⟨k, p, inv⟩
  · simp [leafUKey] at hk
  simp only [leafUKey, List.mem_singleton] at hk
  have hnd := items_blocks_nodup hI hF
  have hsplit := (beyond_split (lk := ⟨fun _ _ => [], fun _ _ => [], fun _ _ => [], fun _ _ => none⟩) hI hF).1
  have hperm : (Record.faceReading (r.faceWith (r.graph.leafKi d))).Perm
      (r.faceWith (r.graph.leafKi d)).2.1.flatten := flatten_reverse_perm _
  -- the reading of the face beyond has distinct keys and sides
  have hY : ((r.faceWith (r.graph.leafKi d)).2.1.flatten.map RItem.ks).Nodup :=
    (List.nodup_append.mp (List.nodup_append.mp hnd).1).2.1
  have hR : ((r.wlpPre d ++ leafFar (some (k, p, inv)) ++ r.wlpSuf d (some (k, p, inv))).map RItem.ks).Nodup := by
    rw [← hsplit]; exact (hperm.map RItem.ks).nodup_iff.mpr hY
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hside
  rcases hit with hit | hit | hit
  · cases b
    · -- the near side lies in the bigon
      have hin : it ∈ (r.faceWith (r.graph.leafKi d)).2.1.flatten :=
        hperm.subset (by rw [hsplit]; simp [hit])
      exact ne_of_mem_append_nodup hnd (List.mem_append_right _ (List.mem_map_of_mem hin))
        (List.mem_append_right _ (List.mem_map_of_mem (show (⟨k, some false, p⟩ : RItem) ∈ leafNear (some (k, p, inv))
          by simp [leafNear]))) (by simp [RItem.ks, hk, hb])
    · rw [List.map_append, List.map_append] at hR
      exact ne_of_mem_append_nodup (List.nodup_append.mp hR).1 (List.mem_map_of_mem hit)
        (List.mem_map_of_mem (show (⟨k, some true, p⟩ : RItem) ∈ leafFar (some (k, p, inv)) by simp [leafFar]))
        (by simp [RItem.ks, hk, hb])
  · cases b
    · have hin : it ∈ (r.faceWith (r.graph.leafKi d)).2.1.flatten :=
        hperm.subset (by rw [hsplit]; simp [hit])
      exact ne_of_mem_append_nodup hnd (List.mem_append_right _ (List.mem_map_of_mem hin))
        (List.mem_append_right _ (List.mem_map_of_mem (show (⟨k, some false, p⟩ : RItem) ∈ leafNear (some (k, p, inv))
          by simp [leafNear]))) (by simp [RItem.ks, hk, hb])
    · rw [List.map_append, List.map_append] at hR
      exact (ne_of_mem_append_nodup hR (List.mem_append_right _ (List.mem_map_of_mem
        (show (⟨k, some true, p⟩ : RItem) ∈ leafFar (some (k, p, inv)) by simp [leafFar])))
        (List.mem_map_of_mem hit) (by simp [RItem.ks, hk, hb])).elim
  · cases b
    · have hn2 := (List.nodup_append.mp hnd).2.1
      exact ne_of_mem_append_nodup hn2 (List.mem_map_of_mem hit)
        (List.mem_map_of_mem (show (⟨k, some false, p⟩ : RItem) ∈ leafNear (some (k, p, inv)) by simp [leafNear]))
        (by simp [RItem.ks, hk, hb])
    · have hfar : (⟨k, some true, p⟩ : RItem) ∈ (r.faceWith (r.graph.leafKi d)).2.1.flatten :=
        hF.far_mem _ (by simp [leafFar])
      exact ne_of_mem_append_nodup hnd (List.mem_append_right _ (List.mem_map_of_mem hfar))
        (List.mem_append_left _ (List.mem_map_of_mem hit)) (by simp [RItem.ks, hk, hb])

end SymPlGH.Paper.Section14Record
