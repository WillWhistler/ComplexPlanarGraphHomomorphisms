module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexReadouts
public import SymPlGH.Paper.Section14RecordPlusRunsMoveRenameWords

/-!
# The bends of the readout leaves of the chains lie on old runs (Theorem 14.10, Lemma 14.23)

The bends of a readout leaf lie inside its string (`readoutPairs_lt`). Two letters of a readout leaf of the chains of
the clearing that are bent to each other go back (`Record.cvBackSide`) to letters on one run of the diagram before
the clearing (`cvBack_readout_linked`): at an old readout leaf they are its own bend; at a readout leaf that absorbed
the stack, a letter of the near sides is bent to the letter of the far sides that pairs with it, and the bends of the
old readout leaf are moved past the near sides.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

variable {Pd : PlusData} (Cat : PlusCatalogue Pd)

theorem word_cat_of {ws : WordProgram} {P a b : ℕ} (h : nodeAt ws P = .cat a b) (ha : a < P) (hb : b < P) :
    ws.word P = ws.word a ++ ws.word b := by
  rw [word_eq_readBefore ws P]
  unfold nodeAt at h
  rw [h]; simp [WordNode.read, ha, hb]

theorem backward_cat {ws : WordProgram} (hB : Backward ws) {P a b : ℕ} (h : nodeAt ws P = .cat a b) :
    P < ws.length ∧ a < P ∧ b < P := by
  by_cases hP : P < ws.length
  · have := hB P hP
    unfold nodeAt at h
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hP] at h
    simp only [Option.getD_some] at h
    rw [h] at this
    exact ⟨hP, this⟩
  · unfold nodeAt at h
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_gt hP)] at h
    cases h

theorem backward_dual {ws : WordProgram} (hB : Backward ws) {P a : ℕ} (h : nodeAt ws P = .dual a) :
    P < ws.length ∧ a < P := by
  by_cases hP : P < ws.length
  · have := hB P hP
    unfold nodeAt at h
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hP] at h
    simp only [Option.getD_some] at h
    rw [h] at this
    exact ⟨hP, this⟩
  · unfold nodeAt at h
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_gt hP)] at h
    cases h

theorem word_dual_of {ws : WordProgram} {P a : ℕ} (h : nodeAt ws P = .dual a) (ha : a < P) :
    ws.word P = WordNode.dualWord (ws.word a) := by
  rw [word_eq_readBefore ws P]
  unfold nodeAt at h
  rw [h]; simp [WordNode.read, ha]

/-- **The bends of a readout leaf lie inside its string**, in a backward program. -/
theorem readoutPairs_lt (r : Record) (hB : Backward r.program) : ∀ (d p off : ℕ),
    ∀ ij ∈ Record.readoutPairs Cat r p d off, off ≤ ij.1 ∧ ij.1 < off + Record.itemLen Cat r p ∧
      off ≤ ij.2 ∧ ij.2 < off + Record.itemLen Cat r p
  | 0, _, _, _, h => by simp [Record.readoutPairs] at h
  | d + 1, p, off, ij, h => by
    simp only [Record.readoutPairs] at h
    split at h
    · rename_i l x hpx
      split at h
      · rename_i dx z hl
        obtain ⟨-, hlp, hxp⟩ := backward_cat hB hpx
        obtain ⟨-, hdl, hzl⟩ := backward_cat hB hl
        have hw : Record.itemLen Cat r p = Record.itemLen Cat r dx + Record.itemLen Cat r z + Record.itemLen Cat r x := by
          simp only [Record.itemLen]
          rw [word_cat_of hpx hlp hxp, word_cat_of hl hdl hzl]
          simp [Cat.flatW_append]
          omega
        rw [List.mem_append] at h
        rcases h with h | h
        · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
          simp only [List.mem_range] at hi
          simp only
          omega
        · have := readoutPairs_lt r hB d z (off + Record.itemLen Cat r dx) ij h
          omega
      · simp at h
    · simp at h

section Hub

variable {K : RecordKit} {letters : List ℕ} {r : Record} {x ρ : ℕ}
  {ch : List RTree} {gp : List (Option ℕ)} {ws : WordProgram}
  (hs : ClearSpot r x) (hS : StageInv K letters r) (hd : r.clearData x = some (ρ, ch, gp, ws))
include hs hS hd

/-- The readout leaves of the chains have their tokens. -/
theorem hubTok_readouts : ∀ e ∈ ch.flatMap RTree.readoutsKND,
    ReadoutTok Cat ws (fun b => b ∈ (r.cvTree x).oatoms ∧ b.IsNear) (r.hubTok x) (r.cvTree x).readoutsKND e := by
  obtain ⟨-, rfl, -, rfl⟩ := Record.clearData_parts hs.hub_lt hd
  obtain ⟨-, hn, -, -, -⟩ := cvTree_facts hs hS
  exact RTree.ptoks_readouts Cat (r.cvTree x) none r.cvState _ [] [] [] hS.backward hn (fun _ h => by cases h)
    ⟨[], by simp⟩ (fun _ => ⟨rfl, rfl⟩) (by simp [atomsWord, accWord, WordNode.dualWord]) (StackCtx.nil Cat _) _
    (by simp) (fun b hb hn => ⟨hb, hn⟩)

/-- A readout leaf of the re-rooted tree is a readout leaf of the tree of the vertex. -/
theorem cvTree_readout_hub {e : ℕ × ℕ × ℕ} (he : e ∈ (r.cvTree x).readoutsKND) : e ∈ (r.hubTree x).readoutsKND := by
  unfold Record.cvTree rerootAt at he
  split_ifs at he with hc
  · have hp := RTree.readoutsKND_rerootIn_perm r.freshKey (r.graph.cname x) (r.hubTree x)
      (.corner (r.graph.cname (r.hubRoot x))) hc.2
    simpa [RTree.readoutsKND] using hp.subset he
  · exact he

/-- A readout leaf of the tree of the vertex is a readout leaf of the record before the clearing, with a key below
the fresh key. -/
theorem hub_readout_grown {e : ℕ × ℕ × ℕ} (he : e ∈ (r.hubTree x).readoutsKND) :
    e ∈ Record.readoutItems (r.clearGrown x) ∧ e.1 < r.freshKey := by
  obtain ⟨hk, -, -, -⟩ := hub_keys_facts hs hS
  refine ⟨?_, hk _ ?_⟩
  · unfold Record.readoutItems
    change _ ∈ List.flatMap _ (r.clearGrown x).rtrees
    rw [Record.clearGrown_rtrees]
    exact List.mem_flatMap.mpr ⟨_, hubTree_mem hs, he⟩
  · have := (RTree.readout_mem_ritems _ e.1 e.2.1).mpr ⟨e.2.2, he⟩
    exact RTree.ritems_keys _ _ this

/-- **Two bent letters of a readout leaf of the chains go back to letters on one old run.** -/
theorem cvBack_readout_linked {κ z d i j : ℕ} (he : (κ, z, d) ∈ ch.flatMap RTree.readoutsKND)
    (hij : (i, j) ∈ Record.readoutPairs Cat (r.clearVertex x) z d 0) :
    Record.WLinked Cat K (r.clearGrown x) (r.cvBackSide Cat x ws κ 2 i) (r.cvBackSide Cat x ws κ 2 j) := by
  have hprog : (r.clearVertex x).program = (r.clearGrown x).program := by
    rw [Record.clearVertex_program hd, Record.clearGrown_program_eq hd]
  rw [readoutPairs_congr Cat hprog] at hij
  obtain ⟨Ch, htok, hold | ⟨S', Lc, Rc, key, z₀, P, hCh, hctx, hG, wS', h2, hn₁, hn₂, hn₃, hd1, hold⟩⟩ :=
    hubTok_readouts Cat hs hS hd _ he
  · -- an old readout leaf
    simp only at htok hold
    obtain ⟨rfl, hold⟩ := hold
    have hc := cvChunk_eq hs hS hd htok
    simp only at hc
    obtain ⟨hmem, hlt⟩ := hub_readout_grown hs hS hd (cvTree_readout_hub hs hS hd hold)
    have hback : ∀ k, r.cvBackSide Cat x ws κ 2 k = .side κ 2 k := by
      intro k
      unfold Record.cvBackSide
      simp only [codeSide, hc]
      unfold backL
      split_ifs
      · simp only [PAtom.back, oldPos, RItem.unren, if_neg (Nat.not_le.mpr hlt)]; rfl
      · simp [backL]
    rw [hback, hback]
    exact Relation.EqvGen.rel _ _ ⟨rfl, .inr ⟨z, d, hmem, rfl, rfl, hij⟩⟩
  · -- a readout leaf that absorbed the stack
    simp only at htok hCh hd1 hold h2 hn₁ hn₂ hn₃
    have hc := cvChunk_eq hs hS hd htok
    simp only at hc
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hold
    have hws := Record.clearGrown_program_eq hd
    have hB : Backward (r.clearGrown x).program := by
      rw [hws]
      exact (clearData_program hd hS.backward hS.treesBelow hS.fit).1
    rw [← hws] at hn₁ hn₂ hn₃
    rw [readoutPairs_absorb Cat _ hn₁ hn₂] at hij
    have hPz : P < z - 2 := (backward_dual hB hn₃).2
    set n := Record.itemLen Cat (r.clearGrown x) P with hnP
    set m := Record.itemLen Cat (r.clearGrown x) z₀ with hm
    have hdual : Record.itemLen Cat (r.clearGrown x) (z - 2) = n := by
      simp only [Record.itemLen, word_dual_of hn₃ hPz, flatW_dualWord_length, hnP]
    rw [hdual] at hij
    obtain ⟨hL, -, hLb, hRb⟩ := hctx
    have hSn : atomsFlen Cat ws S' = n := by
      rw [atomsFlen, wS', flatW_dualWord_length, hnP, Record.itemLen, hws]
    rw [hSn] at hL hLb hRb
    have hro : (PAtom.old ⟨key, none, z₀⟩ false).flen Cat ws = m := by
      simp [PAtom.flen, PAtom.erase, CAtom.flen, CAtom.word, itemWordS, hm, Record.itemLen, hws]
    have hbk : ∀ k, backL Cat ws Ch k =
        if k < n then backL Cat ws Lc k
        else if k - n < m then some (⟨key, none, z₀⟩, false, k - n)
        else backL Cat ws Rc (k - n - m) := by
      intro k
      rw [hCh, backL_append, patomsFlen_append, backL_append, hL, patomsFlen_cons, patomsFlen_nil, hro]
      by_cases hk : k < n
      · rw [if_pos (by omega), if_pos hk, if_pos hk]
      · by_cases hk' : k - n < m
        · rw [if_pos (by omega), if_neg hk, if_neg hk, if_pos hk', backL_single Cat ws _ (by rw [hro]; exact hk')]
          rfl
        · rw [if_neg (by omega), if_neg hk, if_neg hk']
          congr 1
          omega
    have hback : ∀ k, r.cvBackSide Cat x ws κ 2 k =
        match backL Cat ws Ch k with
        | some a => oldPos r.freshKey a
        | none => .side κ 2 k := by
      intro k
      unfold Record.cvBackSide
      simp only [codeSide, hc]
      rfl
    rcases List.mem_append.mp hij with h | h
    · obtain ⟨i₀, hi₀, he⟩ := List.mem_map.mp h
      simp only [List.mem_range] at hi₀
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨a, b, ha, hb, hab⟩ := hRb i₀ hi₀
      rw [hback, hback, hbk, hbk]
      simp only [hi₀, ↓reduceIte, hLb i₀ hi₀, ha, show ¬ n + m + n - 1 - i₀ < n by omega,
        show ¬ n + m + n - 1 - i₀ - n < m by omega, show n + m + n - 1 - i₀ - n - m = n - 1 - i₀ by omega, hb]
      obtain ⟨⟨it, inv, o⟩⟩ := a
      exact oldRel_linked Cat hs hS hd hab (hG _ (locateA_mem Cat ws S' ha).1).1
    · obtain ⟨ij, hij', he⟩ := List.mem_map.mp h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨-, h₁, -, h₂⟩ := readoutPairs_lt Cat _ hB d' z₀ 0 ij hij'
      simp only [Nat.zero_add] at h₁ h₂
      obtain ⟨hmem, hlt⟩ := hub_readout_grown hs hS hd (cvTree_readout_hub hs hS hd hold)
      rw [hback, hback, hbk, hbk]
      simp only [show ¬ n + ij.1 < n by omega, show ¬ n + ij.2 < n by omega, ↓reduceIte,
        Nat.add_sub_cancel_left]
      rw [if_pos (show ij.1 < m from h₁), if_pos (show ij.2 < m from h₂)]
      simp only [oldPos, RItem.unren, if_neg (Nat.not_le.mpr hlt)]
      exact Relation.EqvGen.rel _ _ ⟨rfl, .inr ⟨z₀, d', hmem, rfl, rfl, by simpa using hij'⟩⟩

end Hub

end SymPlGH.Paper.Section14Record
