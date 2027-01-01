module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexOldItems
public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexCupGaps

/-!
# The letters of a face after the clearing, back on the old diagram (Theorem 14.10, Lemma 14.23)

Every token of a face after the clearing is a gap or an item spelling letters (`faceTok_ok`). An item outside the
sectors of the vertex is no item of the chains of the clearing (`restItem_not_chain`), so its letters go back to
themselves; an item of the chains has its own atoms (`cvChunk_eq`). Either way, a letter of an item of the face goes
back to the old letter of its atom at that letter, the renaming of the re-rooting undone (`faceTok_cvBack`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

theorem codeSide_of_sideCode (it : RItem) : codeSide it.sideCode = it.side := by
  unfold RItem.sideCode
  rcases it with ⟨k, _ | _ | _, p⟩ <;> rfl

section Face

variable {Pd : PlusData} (Cat : PlusCatalogue Pd) {K : RecordKit} {letters : List ℕ} {r : Record} {x ρ : ℕ}
  {ch : List RTree} {gp : List (Option ℕ)} {ws : WordProgram}
  (hs : ClearSpot r x) (hS : StageInv K letters r) (hd : r.clearData x = some (ρ, ch, gp, ws))
include hs hS hd

omit Cat in
/-- **Every token of a face after the clearing is a gap or an item spelling letters.** -/
theorem faceTok_ok (f : List ℕ × List (List RItem) × ℕ) :
    ∀ tk ∈ r.faceTok x (splitCorners (chainToks ch gp)).length f, FaceTokOK tk := by
  intro tk htk
  unfold Record.faceTok at htk
  obtain ⟨q, -, htq⟩ := List.mem_flatMap.mp htk
  have hold : ∀ L : List RItem,
      tk ∈ L.map (fun it => (CTok.item it, [PAtom.old it (invR r.rtrees it.key)])) → FaceTokOK tk := by
    intro L hm
    obtain ⟨it, -, rfl⟩ := List.mem_map.mp hm
    unfold FaceTokOK
    refine ⟨rfl, fun g h => by simp at h, fun it' _ a ha => ?_⟩
    simp at ha; subst ha; trivial
  unfold Record.slotTok at htq
  split at htq
  · rcases List.mem_append.mp htq with h | h
    · exact hold _ h
    · rename_i j _
      have hfree := splitBy_mem_free _ (r.hubTok x) ((r.hubSecTok x).getD j []) (by
        by_cases hj : j < (r.hubSecTok x).length
        · rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem _
        · rw [List.getD_eq_default _ _ (by omega)] at h; simp at h) tk h
      have hmem := splitBy_sub _ (r.hubTok x) j tk h
      unfold FaceTokOK
      rcases hubTok_shape hs hS hd hmem with ⟨g, rfl⟩ | ⟨c, rfl⟩ | ⟨it, h₁, -, h₃, -⟩
      · exact ⟨rfl, fun g' h => by simp at h; subst h; rfl, fun it h => by simp at h⟩
      · simp [CTok.isCornerB] at hfree
      · refine ⟨hfree, fun g h => by rw [h₁] at h; simp at h, fun it' h => ?_⟩
        rw [h₁] at h; simp only [CTok.item.injEq] at h; subst h; exact h₃
  · exact hold _ htq

omit Cat in
/-- **An item outside the sectors of the vertex is no item of the chains of the clearing.** -/
theorem restItem_not_chain {it : RItem} (hit : it ∈ r.restItems x) :
    it.ks ∉ (ch.flatMap RTree.ritems).map RItem.ks := by
  intro hmem
  obtain ⟨h, hh, he⟩ := List.mem_map.mp hmem
  obtain ⟨c, hc, hhc⟩ := List.mem_flatMap.mp hh
  simp only [RItem.ks, Prod.mk.injEq] at he
  obtain ⟨hk, -⟩ := he
  have hlt := restItem_key_lt hS hit
  -- the key is a key of the tree of the vertex
  have hκ : h.key ∈ ch.flatMap RTree.keys := List.mem_flatMap.mpr ⟨c, hc, RTree.ritems_keys c h hhc⟩
  obtain ⟨-, hcv, -⟩ := chains_keys hs hS hd
  have hcvk := hcv h.key hκ (by omega)
  obtain ⟨-, -, -, -, hbase⟩ := cvTree_facts hs hS
  have hhub : it.key ∈ (r.hubTree x).keys := by
    have := hbase h.key hcvk
    have e : keyBase r.freshKey h.key = h.key := by simp [keyBase]; omega
    rwa [e, hk] at this
  -- and a key of another tree
  have hall := restItems_sub hS.facesNodup.2.2 hit
  obtain ⟨T, hT, hiT⟩ := List.mem_flatMap.mp (hS.itemsOfTrees it hall)
  have hT₀ : T ∈ r.otherTrees x := by
    rcases List.mem_cons.mp ((rtrees_perm_hub hs.hub_lt).subset hT) with rfl | h'
    · obtain ⟨inv, ha⟩ := RTree.cvMem_ritems hiT
      exact absurd rfl (rest_not_hub hs hS hit hiT)
    · exact h'
  have hnd := ((rtrees_perm_hub hs.hub_lt).flatMap_right RTree.keys).nodup_iff.mp hS.keysNodup
  rw [List.flatMap_cons] at hnd
  exact List.disjoint_of_nodup_append hnd hhub
    (List.mem_flatMap.mpr ⟨T, hT₀, RTree.ritems_keys T it hiT⟩)

/-- **A letter of an item of a face after the clearing goes back to the old letter of its atom.** -/
theorem faceTok_cvBack {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) {it : RItem} {C : List PAtom}
    (htk : (CTok.item it, C) ∈ r.faceTok x (splitCorners (chainToks ch gp)).length f) {o : ℕ}
    {a : RItem × Bool × ℕ} (hb : backL Cat ws C o = some a) :
    r.cvBackSide Cat x ws it.key it.sideCode o = oldPos r.freshKey a := by
  unfold Record.cvBackSide
  rw [codeSide_of_sideCode]
  rcases faceTok_mem hs hS hd hf htk with hh | ⟨it', hit', e⟩
  · rw [cvChunk_eq hs hS hd hh]; simp only [hb]
  · simp only [Prod.mk.injEq, CTok.item.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    have hnone : r.cvChunk x it.key it.side = none := by
      unfold Record.cvChunk
      rw [Option.map_eq_none_iff, List.find?_eq_none]
      intro tk htk' hcon
      have hks : it.ks ∈ ((r.hubTok x).filterMap tokKs) :=
        List.mem_filterMap.mpr ⟨tk, htk', by simpa [RItem.ks] using hcon⟩
      rw [hubTok_ks hs hS hd] at hks
      exact restItem_not_chain hs hS hd hit' hks
    rw [hnone]
    have hlt := restItem_key_lt hS hit'
    simp only [backL] at hb
    split at hb
    · rename_i ho
      simp only [PAtom.back, Option.some.injEq] at hb
      subst hb
      simp [oldPos, RItem.unren, Nat.not_le.mpr hlt]
    · simp at hb

end Face

end SymPlGH.Paper.Section14Record
