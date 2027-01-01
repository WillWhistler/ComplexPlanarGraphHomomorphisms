module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivShared
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivKeyed
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivCoverC
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeShared
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeRootItems

/-!
# The moved letters of the white face are whole items, read at the pieces (Lemma 14.8)

In the re-rooted view, a side read at a moved letter of the reading of the white face `fW` is read there at all its
letters (`M2SlotFacts.movedWhole`): the items of a reading have distinct keys and sides, and the moved items are items
of that reading. A side read at moved letters is the side of a moved item, read at its piece in the ports of the
pieces (`M2SlotFacts.movedCup`): a key names one node among the crossings and the readout leaves of the trees.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

theorem mem_slotG {r : Record} {it : RItem} {κ c k : ℕ} :
    (κ, c, k) ∈ slotG Cat r it ↔ it.key = κ ∧ it.sideCode = c ∧ k < Record.itemLen Cat r it.node := by
  unfold slotG
  simp only [List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨k', hk', rfl, rfl, rfl⟩; exact ⟨rfl, rfl, hk'⟩
  · rintro ⟨rfl, rfl, hk⟩; exact ⟨k, hk, rfl, rfl, rfl⟩

theorem vacPair_eq_of_sideCode {a b : RItem} (hk : a.key = b.key) (hc : a.sideCode = b.sideCode) :
    a.vacPair = b.vacPair := by
  unfold RItem.vacPair
  rw [hk]
  congr 1
  unfold RItem.sideCode at hc
  rcases ha : a.side with _ | _ | _ <;> rcases hb : b.side with _ | _ | _ <;> rw [ha, hb] at hc <;>
    simp_all [nearSide, farSide, readSide]

/-- **A slot of a list of items lies in the slots of one of its items**, at its place. -/
theorem flatMap_slotG_decomp (r : Record) : ∀ (l : List RItem) {i : ℕ} {x : ℕ × ℕ × ℕ},
    (l.flatMap (slotG Cat r))[i]? = some x → ∃ j, ∃ hj : j < l.length, ∃ k,
      i = ((l.take j).flatMap (slotG Cat r)).length + k ∧ (slotG Cat r (l[j]))[k]? = some x
  | [], i, x, h => by simp at h
  | it :: l, i, x, h => by
    rw [List.flatMap_cons] at h
    by_cases hi : i < (slotG Cat r it).length
    · rw [List.getElem?_append_left hi] at h
      exact ⟨0, by simp, i, by simp, h⟩
    · rw [List.getElem?_append_right (by omega)] at h
      obtain ⟨j, hj, k, e, hk⟩ := flatMap_slotG_decomp r l h
      refine ⟨j + 1, by simp; omega, k, ?_, by simpa using hk⟩
      simp only [List.take_succ_cons, List.flatMap_cons, List.length_append]
      omega

/-- **A key names one node** among the crossings and the readout leaves of the trees. -/
theorem key_node_unique_trees {r : Record} (hk : (r.trees.flatMap RTree.keys).Nodup) {κ p p' : ℕ}
    (h : (κ, p) ∈ Record.crossingItems r ∨ ∃ e, (κ, p, e) ∈ Record.readoutItems r)
    (h' : (κ, p') ∈ Record.crossingItems r ∨ ∃ e, (κ, p', e) ∈ Record.readoutItems r) : p = p' := by
  set l : List (ℕ × ℕ) := Record.crossingItems r ++ (Record.readoutItems r).map fun x => (x.1, x.2.1) with hl
  have hperm : ∀ ts : List RTree, (ts.flatMap RTree.keys).Perm
      ((ts.flatMap RTree.crossingsKN).map Prod.fst ++ (ts.flatMap RTree.readoutsKND).map Prod.fst) := by
    intro ts
    induction ts with
    | nil => simp
    | cons t ts ih =>
      have ht := RTree.keys_perm_split t
      rw [← RTree.crossingKeys_map, ← RTree.readoutKeys_map] at ht
      rw [List.perm_iff_count] at ht ih ⊢
      intro a
      have h1 := ht a
      have h2 := ih a
      simp only [List.flatMap_cons, List.map_append, List.count_append] at h1 h2 ⊢
      omega
  have hnd : (l.map Prod.fst).Nodup := by
    rw [hl, List.map_append, List.map_map]
    have := (hperm r.trees).nodup_iff.mp hk
    unfold Record.crossingItems Record.readoutItems
    exact this
  have hm : ∀ q, ((κ, q) ∈ Record.crossingItems r ∨ ∃ e, (κ, q, e) ∈ Record.readoutItems r) → (κ, q) ∈ l := by
    rintro q (h | ⟨e, h⟩)
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨(κ, q, e), h, rfl⟩)
  exact congrArg Prod.snd (eq_of_mem_of_fst_nodup hnd (hm p h) (hm p' h') rfl)

/-- **A key names one node after the re-rooting.** -/
theorem Record.RerootItems.key_node_unique {B : ℕ} {N : List ℕ} {r r' : Record} (h : Record.RerootItems B N r r')
    (hk : (r.trees.flatMap RTree.keys).Nodup) {κ p p' : ℕ}
    (h₁ : (κ, p) ∈ Record.crossingItems r' ∨ ∃ e, (κ, p, e) ∈ Record.readoutItems r')
    (h₂ : (κ, p') ∈ Record.crossingItems r' ∨ ∃ e, (κ, p', e) ∈ Record.readoutItems r') : p = p' := by
  have back : ∀ q, ((κ, q) ∈ Record.crossingItems r' ∨ ∃ e, (κ, q, e) ∈ Record.readoutItems r') →
      ∃ κ₀ < B, κ = rerootKey B N κ₀ ∧
        ((κ₀, q) ∈ Record.crossingItems r ∨ ∃ e, (κ₀, q, e) ∈ Record.readoutItems r) := by
    rintro q (hc | ⟨e, hc⟩)
    · obtain ⟨y, hy, hyB, ey⟩ := h.cross_of' hc
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj ey
      exact ⟨y.1, hyB, rfl, .inl hy⟩
    · obtain ⟨⟨y₁, y₂, y₃⟩, hy, hyB, ey⟩ := h.read_of' hc
      simp only [Prod.mk.injEq] at ey
      obtain ⟨rfl, rfl, rfl⟩ := ey
      exact ⟨y₁, hyB, rfl, .inr ⟨_, hy⟩⟩
  obtain ⟨κ₀, hκ₀, e₀, hp⟩ := back p h₁
  obtain ⟨κ₁, hκ₁, e₁, hp'⟩ := back p' h₂
  have : κ₀ = κ₁ := rerootKey_inj hκ₀ hκ₁ (e₀.symm.trans e₁)
  subst this
  exact key_node_unique_trees hk hp hp'

section Slots

variable {v : Record} {d fa fW : ℕ} {A B : List ℕ} (F : M2SlotFacts v d fa fW A B)
include F

omit F in
/-- The items of the reading of a face after the re-rooting have distinct keys and sides. -/
theorem relab_reading_nodup (hk : v.ItemsKeyed) {g : ℕ} (hg : g < v.faces.length) :
    ((Record.faceReading ((v.m2Relab d).faces.getD g ([], [], 0))).map RItem.vacPair).Nodup := by
  rw [m2Relab_faceReading_map hg]
  have hnd := vac_pairs_face hk (List.getElem_mem hg)
  rw [List.map_map]
  have hlt : ∀ it ∈ Record.faceReading (v.faces[g]), it.key < v.keyBound := fun it hit => by
    obtain ⟨its, h1, h2⟩ := mem_faceReading hit
    exact itemKey_lt_keyBound (List.getElem_mem hg) h1 h2
  refine (hnd.of_map _).map_on fun a ha b hb e => ?_
  exact List.inj_on_of_nodup_map hnd ha hb (relabel_vacPair_inj (hlt a ha) (hlt b hb) e)

/-- The moved items are items of the reading of the white face after the re-rooting. -/
theorem M2SlotFacts.moved_reading {it : RItem} (hit : it ∈ intervalItems (v.m2Fz d)) :
    it ∈ Record.faceReading ((v.m2Relab d).faces.getD fW ([], [], 0)) := by
  rw [m2Relab_faceReading_map F.hfW, F.readW]
  have e := map_eq_self_mem F.relabId it hit
  rw [← e]
  refine List.mem_map_of_mem (List.mem_flatMap.mpr ?_)
  rw [← F.movedW] at hit
  rcases List.mem_append.mp hit with h | h
  · exact ⟨v.m2z d, by simp, h⟩
  · exact ⟨v.graph.R (v.graph.L (v.m2z d)), by simp, List.mem_of_mem_take h⟩

/-- **The moved letters of the white face are whole items**: a side read at a moved letter is read there at all its
letters. -/
theorem M2SlotFacts.movedWhole (hk : v.ItemsKeyed) {u L : ℕ}
    (hmov : ((Record.readingSlots Cat (v.m2Relab d) fW).drop u).take L =
      (intervalItems (v.m2Fz d)).flatMap (slotG Cat v)) :
    ∀ j j' κ c k k', (Record.readingSlots Cat (v.m2Relab d) fW)[j]? = some (κ, c, k) →
      (Record.readingSlots Cat (v.m2Relab d) fW)[j']? = some (κ, c, k') → u ≤ j → j < u + L →
        u ≤ j' ∧ j' < u + L := by
  intro j j' κ c k k' h h' hu hL
  set S := Record.readingSlots Cat (v.m2Relab d) fW with hS
  set moved := intervalItems (v.m2Fz d) with hmoved
  have hRS : S = (Record.faceReading ((v.m2Relab d).faces.getD fW ([], [], 0))).flatMap (slotG Cat v) := rfl
  -- the moved item at `j`
  have hj : (moved.flatMap (slotG Cat v))[j - u]? = some (κ, c, k) := by
    rw [← hmov, List.getElem?_take, if_pos (by omega), List.getElem?_drop, show u + (j - u) = j by omega]
    exact h
  obtain ⟨it, hit, hs⟩ := List.mem_flatMap.mp (List.mem_of_getElem? hj)
  obtain ⟨hk₁, hc₁, -⟩ := mem_slotG.mp hs
  -- the item at `j'`
  rw [hRS] at h'
  obtain ⟨it', hit', hs'⟩ := List.mem_flatMap.mp (List.mem_of_getElem? h')
  obtain ⟨hk₂, hc₂, hlt⟩ := mem_slotG.mp hs'
  have hnd := relab_reading_nodup (d := d) hk F.hfW
  have e : it' = it := List.inj_on_of_nodup_map hnd hit' (F.moved_reading hit)
    (vacPair_eq_of_sideCode (hk₂.trans hk₁.symm) (hc₂.trans hc₁.symm))
  subst e
  -- the slot `k'` of the moved item, among the moved letters
  have hm : (κ, c, k') ∈ moved.flatMap (slotG Cat v) := List.mem_flatMap.mpr ⟨it', hit, hs'⟩
  obtain ⟨i, hi, hie⟩ := List.getElem_of_mem hm
  have hLm : (moved.flatMap (slotG Cat v)).length ≤ L := by rw [← hmov]; simp
  have hSi : S[u + i]? = some (κ, c, k') := by
    have : (moved.flatMap (slotG Cat v))[i]? = some (κ, c, k') := by rw [List.getElem?_eq_getElem hi, hie]
    rw [← hmov, List.getElem?_take, if_pos (by omega), List.getElem?_drop] at this
    exact this
  have hkey := m2Relab_keyed (Cat := Cat) (d := d) hk fW (by rw [m2Relab_faces_length]; exact F.hfW) κ c
  obtain ⟨b, hb⟩ := hkey
  have e1 := hb _ _ hSi
  have e2 := hb _ _ h'
  omega

end Slots


section Cup

variable {v rs : Record} {d fa fW : ℕ} {A B : List ℕ} (Fs : M2SlotFacts v d fa fW A B)
  (hs : m2Subdiv v d = some rs) (hF : Cat.FlatCat) (hCat : Cat.FlatRename) (hI : RunInvCore K v)
  (hB' : Backward rs.program) (hps : intervalPieces (v.m2Fz d) ≠ []) (Fv : M2RelabFacts v d)
include Fs hs hF hCat hI hB' hps Fv

/-- **A side read at moved letters is read at the port of the piece of its item**, at the same places. -/
theorem M2SlotFacts.movedCup {u : ℕ}
    (hmov : ((Record.readingSlots Cat (v.m2Relab d) fW).drop u).take
        ((intervalItems (v.m2Fz d)).flatMap (slotG Cat v)).length =
      (intervalItems (v.m2Fz d)).flatMap (slotG Cat v))
    {q : ℕ} (hq : q < v.program.length) (hpos : 0 < Record.itemLen Cat (v.m2Relab d) q) {κ c : ℕ}
    {sd : ℕ × Bool} (m : ℕ → ℕ) (hso : Record.SideOcc Cat (v.m2Relab d) q κ c sd)
    (hm : ∀ p < Record.itemLen Cat (v.m2Relab d) q, (Record.movedS Cat (v.m2Relab d) fW u
        ((intervalItems (v.m2Fz d)).flatMap (slotG Cat v)).length)[m p]? =
      some (κ, c, occPos (Record.itemLen Cat (v.m2Relab d) q) sd p)) :
    ∃ L₀ w R₀ kd', Cat.ports rs.program (fwdItems (v.m2Pn d)) = L₀ ++ w :: R₀ ∧
      kd' ∈ portOccs (Cat.plusProgram rs.program) (Cat.flatAddr rs.program q) w ∧
      ∀ p < Record.itemLen Cat (v.m2Relab d) q,
        Cat.pLen rs.program L₀ + Cat.occPos rs.program (Cat.flatAddr rs.program q) kd' p = m p := by
  set moved := intervalItems (v.m2Fz d) with hmoved
  set M := moved.flatMap (slotG Cat v) with hM
  set n := Record.itemLen Cat (v.m2Relab d) q with hn
  set S := Record.readingSlots Cat (v.m2Relab d) fW with hS
  have hmS : Record.movedS Cat (v.m2Relab d) fW u M.length = M := hmov
  -- the places in the reading of `fW`
  have hSm : ∀ p < n, S[u + m p]? = some (κ, c, occPos n sd p) := by
    intro p hp
    have h := hm p hp
    rw [hmS] at h
    obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp h
    have h' := h
    rw [← hmov, List.getElem?_take, if_pos hlt, List.getElem?_drop] at h'
    exact h'
  obtain ⟨b, hb⟩ := m2Relab_keyed (Cat := Cat) (d := d) hI.keyed fW
    (by rw [m2Relab_faces_length]; exact Fs.hfW) κ c
  have hbm : ∀ p < n, u + m p = b + occPos n sd p := fun p hp => hb _ _ (hSm p hp)
  -- the item of the first place
  have h0 := hm 0 hpos
  rw [hmS] at h0
  obtain ⟨j, hj, k, hk, hsk⟩ := flatMap_slotG_decomp (Cat := Cat) v moved h0
  have hsk' := hsk
  unfold slotG at hsk'
  rw [List.getElem?_map] at hsk'
  obtain ⟨k', hk', ek⟩ := Option.map_eq_some_iff.mp hsk'
  have hkk : k' = k := by
    have hklt : k < Record.itemLen Cat v (moved[j]).node := by
      have := (List.getElem?_eq_some_iff.mp hk').1; simpa using this
    rw [List.getElem?_range hklt] at hk'
    exact (Option.some.inj hk').symm
  subst hkk
  simp only [Prod.mk.injEq] at ek
  obtain ⟨hkey, hcode, hk0⟩ := ek
  have hoff : ∀ p < n, m p = ((moved.take j).flatMap (slotG Cat v)).length + occPos n sd p := by
    intro p hp
    have e1 := hbm p hp
    have e0 := hbm 0 hpos
    omega
  -- the piece of the item
  have hlen := m2Subdiv_pn_items hs hF hCat hI hB' hps Fv Fs.relabId
  have hjp : j < (v.m2Pn d).length := by rw [hlen]; exact hj
  have hport := m2Subdiv_piecePorts hs hF hCat hI hB' hps Fv Fs.relabId hq
  have hit : moved[j] ∈ moved := List.getElem_mem hj
  have hCR : (κ, (moved[j]).node) ∈ Record.crossingItems (v.m2Relab d) ∨
      ∃ e, (κ, (moved[j]).node, e) ∈ Record.readoutItems (v.m2Relab d) := by
    rw [← hkey]
    cases hside : (moved[j]).side with
    | some bb => exact .inl (Fv.moved_cross Fs.relabId hit hside).1
    | none => exact .inr (Fv.moved_read Fs.relabId hit hside).1
  obtain ⟨-, p', hp', hsd⟩ := hso
  have hp'e : p' = (moved[j]).node :=
    (m2Relab_rerootItems Fv).key_node_unique Fv.keys (by
      rcases hp' with h | ⟨e, h⟩
      · exact .inl h
      · exact .inr ⟨e, h⟩) hCR
  subst hp'e
  have hW : Cat.ports rs.program (fwdItems (v.m2Pn d)) =
      piecePorts Cat rs.program ((v.m2Pn d).take j) ++ (Cat.flatAddr rs.program ((v.m2Pn d)[j]), false) ::
        piecePorts Cat rs.program ((v.m2Pn d).drop (j + 1)) := by
    rw [ports_fwdItems_piecePorts]
    unfold piecePorts
    conv_lhs => rw [← List.take_append_drop j (v.m2Pn d), List.drop_eq_getElem_cons hjp]
    rw [List.map_append, List.map_cons]
  refine ⟨_, _, _, sd, hW, ?_, fun p hp => ?_⟩
  · rw [(hport j hj).1]
    have h' := hsd
    rw [← hkey, ← hcode] at h'
    exact h'
  · rw [pLen_piecePorts_take hlen hport j (by omega), hoff p hp]
    congr 1
    have hql : q < rs.program.length := by
      obtain ⟨more, hm'⟩ := m2Subdiv_program_ext hs; rw [hm']; simp; omega
    have hqlen : Cat.qLen rs.program (Cat.flatAddr rs.program q) = n :=
      (itemLen_eq_qLen (Cat := Cat) hql).symm.trans (m2Subdiv_itemLen Cat hs hq)
    unfold PlusCatalogue.occPos occPos
    rw [hqlen]

end Cup

end SymPlGH.Paper.Section14Record
