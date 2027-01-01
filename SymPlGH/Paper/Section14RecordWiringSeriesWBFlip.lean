module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStageFlip
public import SymPlGH.Paper.Section14RecordWiringSeriesOccs

/-!
# The crossing on the stem read by the passage keeps the occurrences of the old nodes (Lemma 14.39 (b))

The crossing `κ` by the inverse passage on `p` read by the passage on `p^∨` (`Record.flipCrossing`) appends `p^∨` to
the program and renames the letters by the identity, the old nodes being all but `p^∨`; so it keeps the occurrences of
the old nodes (`flipCrossing_occsKept`), and so does the crossing on the stem (`flipStem_occsKept`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

section Flip

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {κ p : ℕ}

/-- **The crossing `κ` by the inverse passage on `p` read by the passage keeps the occurrences of the old nodes.** -/
theorem flipCrossing_occsKept (hF : Cat.FlatCat) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew)
    (hK : K.DetachedLocal) {letters : List ℕ} {r : Record} (hS : StageInv K letters r) (hp : p < r.program.length)
    (hkey : ∀ t ∈ r.rtrees, t.KeyAt κ p) (hsome : ∃ t ∈ r.rtrees, t.invOf κ = some true)
    (hP : PlusInv Cat K r ∧ FaceCover Cat K r) :
    Record.OccsKept Cat K r (r.flipCrossing κ p) := by
  have hG : Record.ProgGrow r (r.pushWords ([.dual p] : WordProgram)) := ⟨⟨_, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩
  have hPs := plusInvCover_extend hCat hNew hK hS.growInv hG hP
  have E : Record.ExtOK Cat K r (r.pushWords ([.dual p] : WordProgram)) :=
    ⟨hCat, hNew, hK, hS.growInv, hP.1.covered, hG⟩
  have hlen : (r.pushWords ([.dual p] : WordProgram)).program.length = r.program.length + 1 := by
    simp [Record.pushWords]
  have habs := E.absent (q := r.program.length) le_rfl (by omega)
  have H : (r.pushWords ([.dual p] : WordProgram)).FlipSpot κ p r.program.length :=
    { backward := hS.backward.snoc_dual' hp
      node := by simp [Record.pushWords]
      word := Record.word_dual_new hp
      lt := by omega
      plt := hp
      keys := hS.keysNodup
      key := hkey
      inv := hsome
      items := fun it hit hk hsd => by
        obtain ⟨t, ht, hit'⟩ := List.mem_flatMap.mp (hS.itemsOfTrees it hit)
        exact RTree.KeyAt.ritems_node (hkey t ht) it hit' hk hsd
      faceItems := fun f hf it hit => by
        unfold Record.faceReading at hit
        exact List.mem_flatMap.mpr ⟨f, hf, (List.reverse_perm _).flatten.subset hit⟩ }
  rw [Record.flipCrossing_eq]
  refine ⟨E.prefix, fun N hN => (E.oldOccBack hN).trans ?_⟩
  exact (H.runIso hF habs).oldOccBack fun q hq => ⟨by omega, by omega⟩

/-- **The crossing on the stem at the root `j` read by the passage keeps the occurrences of the old nodes.** -/
theorem flipStem_occsKept (hF : Cat.FlatCat) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew)
    (hK : K.DetachedLocal) {letters : List ℕ} {r : Record} (hS : StageInv K letters r) (j : ℕ)
    (hP : PlusInv Cat K r ∧ FaceCover Cat K r) :
    Record.OccsKept Cat K r (r.flipStem j) := by
  cases hx : r.stemInv j with
  | none =>
    have hf : r.flipStem j = r := by simp [Record.flipStem, hx]
    rw [hf]; exact Record.OccsKept.refl r
  | some x =>
    obtain ⟨κ, p⟩ := x
    have hf : r.flipStem j = r.flipCrossing κ p := by simp [Record.flipStem, hx]
    rw [hf]
    obtain ⟨c, hst⟩ : ∃ c, r.stemAt j = .crossing κ p true c := by
      unfold Record.stemInv at hx
      split at hx
      · rename_i κ' p' c' h'; cases hx; exact ⟨c', h'⟩
      · cases hx
    have hWst : ∃ W ∈ r.rtrees, (W = .crossing κ p true c ∨ ∃ rest, W = .equality (.cons (.crossing κ p true c) rest)) := by
      unfold Record.stemAt at hst
      rcases Record.wbTreeAt_mem_or r j with h | ⟨w, hw, -, h⟩
      · rw [h] at hst; cases hst
      · refine ⟨w.2, List.mem_append_left _ (List.mem_map_of_mem hw), ?_⟩
        rw [h] at hst
        rcases hw2 : w.2 with cs | ⟨k, q, b, c'⟩ | _ | _ <;> rw [hw2] at hst
        · cases cs with
          | nil => cases hst
          | cons T rest => exact .inr ⟨rest, by simp only at hst; rw [hst]⟩
        · exact .inl hst
        · cases hst
        · cases hst
    obtain ⟨W, hW, hWs⟩ := hWst
    have hndW : W.keys.Nodup := (List.nodup_flatMap.mp hS.keysNodup).1 W hW
    have hb := hS.treesBelow W hW
    have hκ : κ ∈ W.keys := by rcases hWs with rfl | ⟨rest, rfl⟩ <;> simp [RTree.keys, RForest.keys]
    have hp : p < r.program.length := by
      rcases hWs with rfl | ⟨rest, rfl⟩
      · exact hb.1
      · exact hb.1.1
    have hWk : W.KeyAt κ p := by
      rcases hWs with rfl | ⟨rest, rfl⟩
      · simp only [RTree.keys, List.nodup_cons] at hndW
        exact ⟨fun _ => ⟨rfl, rfl⟩, RTree.keyAt_of_not_mem hndW.1⟩
      · simp only [RTree.keys, RForest.keys, List.nodup_append, List.nodup_cons] at hndW
        refine ⟨⟨fun _ => ⟨rfl, rfl⟩, RTree.keyAt_of_not_mem hndW.1.1⟩, RForest.keyAt_of_not_mem fun h => ?_⟩
        exact hndW.2.2 κ List.mem_cons_self κ h rfl
    have hsome : ∃ t ∈ r.rtrees, t.invOf κ = some true := by
      refine ⟨W, hW, ?_⟩
      rcases hWs with rfl | ⟨rest, rfl⟩ <;> simp [RTree.invOf, RForest.invOf]
    exact flipCrossing_occsKept hF hCat hNew hK hS hp (Record.keyAt_of_unique hS.keysNodup hW hκ hWk) hsome hP

end Flip

end SymPlGH.Paper.Section14Record
