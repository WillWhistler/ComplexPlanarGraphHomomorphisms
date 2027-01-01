module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexLetter
public import SymPlGH.Paper.Section14RecordPlusRunsFormCompRuns
public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexCovered
public import SymPlGH.Paper.Section14RecordPlusRunsMoveSub

/-!
# The ends of the cleared diagram (Theorem 14.10, Lemma 14.23)

The ends of the cleared diagram and of the diagram with the program of the clearing written first correspond: a marker
of a content stays a marker, as the placed cups add none and the markers lie on the leaves of the old content
(`cvEnd_content`, `cvEnd_content_fwd`); an unbent letter of a readout leaf goes back to an unbent letter of the old
readout leaf of its token, and forward to the letter of its atom (`cvEnd_side`, `cvEnd_side_fwd`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open Classical

variable {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit)

mutual
theorem RTree.readoutsKND_keys_sub : ∀ t : RTree, (t.readoutsKND.map Prod.fst).Sublist t.keys
  | .equality cs => RForest.readoutsKND_keys_sub cs
  | .crossing κ _ _ c => by
    simp only [RTree.readoutsKND, RTree.keys]; exact (RTree.readoutsKND_keys_sub c).cons κ
  | .readout _ _ _ _ => by simp [RTree.readoutsKND, RTree.keys]
  | .corner _ => by simp [RTree.readoutsKND, RTree.keys]

theorem RForest.readoutsKND_keys_sub : ∀ cs : RForest, (cs.readoutsKND.map Prod.fst).Sublist cs.keys
  | .nil => by simp [RForest.readoutsKND, RForest.keys]
  | .cons t rest => by
    simp only [RForest.readoutsKND, RForest.keys, List.map_append]
    exact (RTree.readoutsKND_keys_sub t).append (RForest.readoutsKND_keys_sub rest)
end

/-- **A key names at most one readout leaf.** -/
theorem readoutItems_unique {r : Record} (hnd : (r.rtrees.flatMap RTree.keys).Nodup) {κ p d p' d' : ℕ}
    (h₁ : (κ, p, d) ∈ Record.readoutItems r) (h₂ : (κ, p', d') ∈ Record.readoutItems r) : p = p' ∧ d = d' := by
  have hsub : ∀ ts : List RTree, ((ts.flatMap RTree.readoutsKND).map Prod.fst).Sublist (ts.flatMap RTree.keys) := by
    intro ts
    induction ts with
    | nil => simp
    | cons t ts ih =>
      simp only [List.flatMap_cons, List.map_append]
      exact (RTree.readoutsKND_keys_sub t).append ih
  unfold Record.readoutItems at h₁ h₂
  have e := List.inj_on_of_nodup_map (hnd.sublist (hsub r.rtrees)) h₁ h₂ rfl
  simp only [Prod.mk.injEq, true_and] at e
  exact e

/-- **An auxiliary end at a readout leaf, at an end**: the letter of the string of its leaf is no colour. -/
theorem wSideAux_iff_of_end {r : Record} (hnd : (r.rtrees.flatMap RTree.keys).Nodup) {κ k p d : ℕ}
    (hE : Record.WEnd Cat K r (.side κ 2 k)) (hp : (κ, p, d) ∈ Record.readoutItems r) :
    (Record.WSideAux Cat r κ k ↔ ∃ a, (Cat.flatW (r.program.word p))[k]? = some a ∧ Cat.isColour a = false) ∧
    (Record.WSideStart Cat r κ k ↔
      ∃ a, (Cat.flatW (r.program.word p))[k]? = some a ∧ Cat.isColour a = false ∧ a.2 = true) := by
  obtain ⟨p₃, d₃, hp₃, -, hk₃, hun₃⟩ := hE
  obtain ⟨rfl, rfl⟩ := readoutItems_unique hnd hp₃ hp
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨p₂, d₂, hp₂, -, -, a, ha, hc⟩
    obtain ⟨rfl, rfl⟩ := readoutItems_unique hnd hp₂ hp₃
    exact ⟨a, ha, hc⟩
  · rintro ⟨a, ha, hc⟩
    exact ⟨p₃, d₃, hp₃, hk₃, hun₃, a, ha, hc⟩
  · rintro ⟨p₂, d₂, hp₂, -, -, a, ha, hc, h2⟩
    obtain ⟨rfl, rfl⟩ := readoutItems_unique hnd hp₂ hp₃
    exact ⟨a, ha, hc, h2⟩
  · rintro ⟨a, ha, hc, h2⟩
    exact ⟨p₃, d₃, hp₃, hk₃, hun₃, a, ha, hc, h2⟩

section Hub

variable {letters : List ℕ} {r : Record} {x ρ : ℕ} {ch : List RTree} {gp : List (Option ℕ)} {ws : WordProgram}
  (hs : ClearSpot r x) (hS : StageInv K letters r) (hd : r.clearData x = some (ρ, ch, gp, ws))
include hd

/-- **A marker of a content of the cleared diagram goes back to itself, a marker before the clearing.** -/
theorem cvEnd_content (hAlign : ∀ f < r.faces.length, ClearFaceAlign Cat K r x ws f) {f : ℕ} {y : ℕ × ℕ}
    (h : Record.WEnd Cat K (r.clearVertex x) (.content f y)) :
    r.cvBack Cat K x ws (.content f y) = .content f y ∧ Record.WEnd Cat K (r.clearGrown x) (.content f y) := by
  have hreg : Record.WRegular Cat K (r.clearVertex x) (.content f y) := .inr (.inl h)
  obtain ⟨hf', e, he, rfl⟩ := h
  have hf : f < r.faces.length := by rwa [clearVertex_faces_length] at hf'
  obtain ⟨θ, hE, -⟩ := cvAlign Cat K hd hAlign hf
  rw [hE, PlusCatalogue.markers_chainE] at he
  have hl := markers_lt he
  refine ⟨?_, by rw [clearGrown_faces]; exact hf, e, he, rfl⟩
  rw [cvBack_content Cat K hd hreg]
  simp only [Record.cvBackContent, PlusCatalogue.traceR_old _ _ _ (e.1, 0) hl]

/-- **A marker of a content before the clearing goes forward to itself, a marker of the cleared diagram.** -/
theorem cvEnd_content_fwd (hAlign : ∀ f < r.faces.length, ClearFaceAlign Cat K r x ws f) {f : ℕ} {y : ℕ × ℕ}
    (h : Record.WEnd Cat K (r.clearGrown x) (.content f y)) :
    r.cvFwd Cat x ws (.content f y) = .content f y ∧ Record.WEnd Cat K (r.clearVertex x) (.content f y) := by
  obtain ⟨hf₀, e, he, rfl⟩ := h
  have hf : f < r.faces.length := by rwa [clearGrown_faces] at hf₀
  obtain ⟨θ, hE, -⟩ := cvAlign Cat K hd hAlign hf
  refine ⟨by simp [Record.cvFwd, Nat.not_le.mpr hf], by rw [clearVertex_faces_length]; exact hf, e, ?_, rfl⟩
  rw [hE, PlusCatalogue.markers_chainE]
  exact he

end Hub

section Side

variable {letters : List ℕ} {r : Record} {x ρ : ℕ} {ch : List RTree} {gp : List (Option ℕ)} {ws : WordProgram}
  (hs : ClearSpot r x) (hS : StageInv K letters r) (hd : r.clearData x = some (ρ, ch, gp, ws))
include hs hS hd

/-- **A letter of an item of the chains is a letter of the cleared diagram.** -/
theorem hub_item_letter {itN : RItem} {Ch : List PAtom} (h : (CTok.item itN, Ch) ∈ r.hubTok x) {p : ℕ}
    (hp : p < patomsFlen Cat ws Ch) : Record.WLetter Cat K (r.clearVertex x) (.side itN.key itN.sideCode p) := by
  have hit := (hubTok_item_iff K hs hS hd).mpr ⟨Ch, h⟩
  have hlen := hubTok_flen Cat K hs hS hd h
  rw [hlen] at hp
  obtain ⟨T, hT, hiT⟩ := List.mem_flatMap.mp hit
  obtain ⟨κ, s, P⟩ := itN
  rcases s with _ | _ | _
  · obtain ⟨d', hd'⟩ := (RTree.readout_mem_ritems T κ P).mp hiT
    exact .inr ⟨P, d', clearVertex_readout_mem hd hs.hub_lt (List.mem_flatMap.mpr ⟨T, hT, hd'⟩), rfl, hp⟩
  · exact .inl ⟨P, (clearVertex_crossing_iff hd hs.hub_lt κ P).mpr (.inr hit),
      by simp [RItem.sideCode, nearSide], hp⟩
  · have hc := (RTree.far_mem_ritems_iff T κ P).mp hiT
    exact .inl ⟨P, (clearVertex_crossing_iff hd hs.hub_lt κ P).mpr
      (.inr (List.mem_flatMap.mpr ⟨T, hT, (RTree.near_mem_ritems_iff T κ P).mpr hc⟩)),
      by simp [RItem.sideCode, farSide], hp⟩

omit hs hS hd in
theorem flen_old_any (W : WordProgram) (it : RItem) (inv : Bool) :
    (PAtom.old it inv).flen Cat W = (Cat.flatW (W.word it.node)).length := by
  obtain ⟨κ, s, p⟩ := it
  rcases s with _ | _ | _
  · simp [PAtom.flen, PAtom.erase, CAtom.flen, CAtom.word, itemWordS]
  · exact flen_old_side Cat W κ p false inv
  · exact flen_old_side Cat W κ p true inv

/-- **An old letter of the re-rooted tree goes forward and back to itself.** -/
theorem cv_fb_hub (hS' : StageInv K letters (r.clearVertex x)) {it : RItem} (hit : it ∈ (r.cvTree x).ritems) {k : ℕ}
    (hk : k < (Cat.flatW (ws.word it.node)).length) :
    r.cvBack Cat K x ws (r.cvFwd Cat x ws (.side (it.unren r.freshKey).key (it.unren r.freshKey).sideCode k)) =
      .side (it.unren r.freshKey).key (it.unren r.freshKey).sideCode k := by
  obtain ⟨itN, A₁, inv, A₂, htok⟩ := hubTok_atom_exists hs hS hd hit
  have hfl := flen_old_any Cat ws it inv
  have hc3 := oldPos_code r.freshKey (it, inv, k)
  simp only at hc3
  simp only [Record.cvFwd, if_neg hc3]
  rw [cvFwdSide_eq Cat hs hS hd htok k]
  have hreg : Record.WRegular Cat K (r.clearVertex x) (.side itN.key itN.sideCode (patomsFlen Cat ws A₁ + k)) :=
    .inl (hub_item_letter Cat K hs hS hd htok (by rw [patomsFlen_append, patomsFlen_cons]; omega))
  rw [cvBack_side Cat K hs hS hd hS' hreg]
  exact cvBack_cvFwd Cat hs hS hd htok (by rw [hfl]; exact hk)

omit hd in
theorem hub_readout_cv {κ p d : ℕ} (he : (κ, p, d) ∈ (r.hubTree x).readoutsKND) :
    (κ, p, d) ∈ (r.cvTree x).readoutsKND := by
  unfold Record.cvTree rerootAt
  split_ifs with hc
  · have hp := RTree.readoutsKND_rerootIn_perm r.freshKey (r.graph.cname x) (r.hubTree x)
      (.corner (r.graph.cname (r.hubRoot x))) hc.2
    exact hp.symm.subset (by simpa [RTree.readoutsKND] using he)
  · exact he

/-- **An end of the diagram before the clearing goes forward to an end, and back to itself.** -/
theorem cvEnd_side_fwd (hCR : ClearCupRead Cat K r x ws) (hS' : StageInv K letters (r.clearVertex x)) {κ c k : ℕ}
    (h : Record.WEnd Cat K (r.clearGrown x) (.side κ c k)) :
    Record.WEnd Cat K (r.clearVertex x) (r.cvFwd Cat x ws (.side κ c k)) ∧
      r.cvBack Cat K x ws (r.cvFwd Cat x ws (.side κ c k)) = .side κ c k := by
  obtain ⟨p, d, hp, rfl, hk, hun⟩ := h
  have hprog : (r.clearVertex x).program = (r.clearGrown x).program := by
    rw [Record.clearVertex_program hd, Record.clearGrown_program_eq hd]
  have hl : Record.itemLen Cat (r.clearVertex x) p = Record.itemLen Cat (r.clearGrown x) p := by
    simp [Record.itemLen, hprog]
  have hl₀ : Record.itemLen Cat (r.clearGrown x) p = (Cat.flatW (ws.word p)).length := by
    simp [Record.itemLen, Record.clearGrown_program_eq hd]
  rw [← readoutPairs_congr Cat hprog] at hun
  unfold Record.readoutItems at hp
  obtain ⟨T, hT, hTc⟩ := List.mem_flatMap.mp hp
  rcases grown_tree_cases hs hT with rfl | hT
  · obtain ⟨hkf, -, -, -⟩ := hub_keys_facts hs hS
    have hκ : κ < r.freshKey := hkf _ (RTree.ritems_keys _ _ ((RTree.readout_mem_ritems _ κ p).mpr ⟨d, hTc⟩))
    have hfw : r.cvFwd Cat x ws (.side κ 2 k) = r.cvFwdSide Cat x ws κ 2 k := by simp [Record.cvFwd]
    refine ⟨by rw [hfw]; exact hub_read_end Cat K hs hS hd hCR hTc (by rwa [hl₀] at hk) hun, ?_⟩
    have hit : (⟨κ, none, p⟩ : RItem) ∈ (r.cvTree x).ritems :=
      (RTree.readout_mem_ritems _ κ p).mpr ⟨d, hub_readout_cv K hs hS hTc⟩
    have hu : (⟨κ, none, p⟩ : RItem).unren r.freshKey = ⟨κ, none, p⟩ := by
      simp [RItem.unren, Nat.not_le.mpr hκ]
    have := cv_fb_hub Cat K hs hS hd hS' hit (k := k) (by rwa [hl₀] at hk)
    rw [hu] at this
    exact this
  · have hκ : κ ∈ (r.otherTrees x).flatMap RTree.keys := List.mem_flatMap.mpr ⟨T, hT, readoutsKND_key hTc⟩
    have hfw : r.cvFwd Cat x ws (.side κ 2 k) = .side κ 2 k := by
      simp only [Record.cvFwd, show ¬ 3 ≤ 2 by omega, ↓reduceIte]
      exact cvFwdSide_other Cat K hs hS hd hκ
    rw [hfw]
    have hE : Record.WEnd Cat K (r.clearVertex x) (.side κ 2 k) :=
      ⟨p, d, other_readout_cv hs hd hT hTc, rfl, by rw [hl]; exact hk, hun⟩
    refine ⟨hE, ?_⟩
    rw [cvBack_side Cat K hs hS hd hS' (.inr (.inl hE)), cvBackSide_other Cat K hs hS hd hκ]

/-- **An end of the cleared diagram goes back to an end, and forward to itself.** -/
theorem cvEnd_side (hS' : StageInv K letters (r.clearVertex x)) {κ c k : ℕ}
    (h : Record.WEnd Cat K (r.clearVertex x) (.side κ c k)) :
    ∃ κ' k' p' d', r.cvBack Cat K x ws (.side κ c k) = .side κ' 2 k' ∧
      Record.WEnd Cat K (r.clearGrown x) (.side κ' 2 k') ∧ (κ', p', d') ∈ Record.readoutItems (r.clearGrown x) ∧
      r.cvFwd Cat x ws (.side κ' 2 k') = .side κ c k ∧
      ∃ p d, (κ, p, d) ∈ Record.readoutItems (r.clearVertex x) ∧ c = 2 ∧
        (Cat.flatW (ws.word p))[k]? = (Cat.flatW (ws.word p'))[k']? := by
  have hreg : Record.WRegular Cat K (r.clearVertex x) (.side κ c k) := .inr (.inl h)
  obtain ⟨p, d, hp, rfl, hk, hun⟩ := h
  have hprog : (r.clearVertex x).program = (r.clearGrown x).program := by
    rw [Record.clearVertex_program hd, Record.clearGrown_program_eq hd]
  have hl : ∀ q, Record.itemLen Cat (r.clearVertex x) q = Record.itemLen Cat (r.clearGrown x) q := by
    intro q; simp [Record.itemLen, hprog]
  rw [cvBack_side Cat K hs hS hd hS' hreg]
  rcases clearVertex_readout_cases hd hs.hub_lt hp with hT | hch
  · obtain ⟨T, hT, hTc⟩ := List.mem_flatMap.mp hT
    have hκ : κ ∈ (r.otherTrees x).flatMap RTree.keys := List.mem_flatMap.mpr ⟨T, hT, readoutsKND_key hTc⟩
    rw [cvBackSide_other Cat K hs hS hd hκ]
    have hm₀ : (κ, p, d) ∈ Record.readoutItems (r.clearGrown x) :=
      List.mem_flatMap.mpr ⟨T, otherTrees_sub K hs hS hd hT, hTc⟩
    refine ⟨κ, k, p, d, rfl, ⟨p, d, hm₀, rfl, by rw [← hl]; exact hk,
      by rw [← readoutPairs_congr Cat hprog]; exact hun⟩, hm₀, ?_, p, d, hp, rfl, rfl⟩
    simp only [Record.cvFwd, show ¬ 3 ≤ 2 by omega, ↓reduceIte]
    exact cvFwdSide_other Cat K hs hS hd hκ
  obtain ⟨Ch, htok, hold | ⟨S', Lc, Rc, key, z₀, P, hCh, hctx, hG, wS', h2, hn₁, hn₂, hn₃, hd1, hold⟩⟩ :=
    hubTok_readouts Cat hs hS hd _ hch
  · -- an old readout leaf
    simp only at htok hold
    obtain ⟨rfl, hold⟩ := hold
    have hc := cvChunk_eq hs hS hd htok
    simp only at hc
    obtain ⟨hmem, hlt⟩ := hub_readout_grown hs hS hd (cvTree_readout_hub hs hS hd hold)
    have hback : r.cvBackSide Cat x ws κ 2 k = .side κ 2 k := by
      unfold Record.cvBackSide
      simp only [codeSide, hc]
      unfold backL
      split_ifs
      · simp only [PAtom.back, oldPos, RItem.unren, if_neg (Nat.not_le.mpr hlt)]; rfl
      · simp [backL]
    rw [hback]
    refine ⟨κ, k, p, d, rfl, ⟨p, d, hmem, rfl, by rw [← hl]; exact hk, by rw [← readoutPairs_congr Cat hprog]; exact hun⟩,
      hmem, ?_, p, d, hp, rfl, rfl⟩
    have htok' : (CTok.item ⟨κ, none, p⟩, [] ++ PAtom.old ⟨κ, none, p⟩ false :: []) ∈ r.hubTok x := htok
    have := cvFwdSide_eq Cat hs hS hd htok' k
    simp only [RItem.unren, if_neg (Nat.not_le.mpr hlt), patomsFlen_nil, Nat.zero_add] at this
    simp only [Record.cvFwd, show ¬ 3 ≤ 2 by omega, ↓reduceIte]
    exact this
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
    have hn₁' := hn₁
    have hn₂' := hn₂
    rw [← hws] at hn₁ hn₂ hn₃
    have hpairs := readoutPairs_absorb Cat (r.clearVertex x) (d := d')
      (by rw [hprog]; exact hn₁) (by rw [hprog]; exact hn₂)
    have hPz : P < p - 2 := (backward_dual hB hn₃).2
    set n := Record.itemLen Cat (r.clearGrown x) P with hnP
    set m := Record.itemLen Cat (r.clearGrown x) z₀ with hm
    have hdual : Record.itemLen Cat (r.clearGrown x) (p - 2) = n := by
      simp only [Record.itemLen, word_dual_of hn₃ hPz, flatW_dualWord_length, hnP]
    rw [hl, hl, hl, hdual, ← hnP, ← hm] at hpairs
    obtain ⟨hL, hR, hLb, hRb⟩ := hctx
    have hSn : atomsFlen Cat ws S' = n := by
      rw [atomsFlen, wS', flatW_dualWord_length, hnP, Record.itemLen, hws]
    rw [hSn] at hL hR hLb hRb
    have hro : (PAtom.old ⟨key, none, z₀⟩ false).flen Cat ws = m := by
      simp [PAtom.flen, PAtom.erase, CAtom.flen, CAtom.word, itemWordS, hm, Record.itemLen, hws]
    have hfl := hubTok_flen Cat K hs hS hd htok
    rw [hCh, patomsFlen_append, patomsFlen_append, patomsFlen_cons, patomsFlen_nil, hL, hR, hro, hl] at hfl
    simp only at hfl
    rw [hl] at hk
    have hkb : k < n + m + n := by omega
    -- the unbent letter lies in the old readout
    have hk₁ : n ≤ k := by
      by_contra hc'
      have := (hun (k, n + m + n - 1 - k) (by
        rw [hpairs]; exact List.mem_append_left _ (List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), rfl⟩))).1
      exact this rfl
    have hk₂ : k - n < m := by
      by_contra hc'
      have := (hun (n + m + n - 1 - k, k) (by
        rw [hpairs]
        exact List.mem_append_left _ (List.mem_map.mpr ⟨n + m + n - 1 - k, List.mem_range.mpr (by omega),
          Prod.ext rfl (show n + m + n - 1 - (n + m + n - 1 - k) = k by omega)⟩))).2
      exact this rfl
    have hbk : backL Cat ws Ch k = some (⟨key, none, z₀⟩, false, k - n) := by
      rw [hCh, backL_append, patomsFlen_append, backL_append, hL, patomsFlen_cons, patomsFlen_nil, hro,
        if_pos (by omega), if_neg (by omega), backL_single Cat ws _ (by rw [hro]; exact hk₂)]
      rfl
    obtain ⟨hmem, hlt⟩ := hub_readout_grown hs hS hd (cvTree_readout_hub hs hS hd hold)
    have hback : r.cvBackSide Cat x ws κ 2 k = .side key 2 (k - n) := by
      unfold Record.cvBackSide
      simp only [codeSide, hc, hbk, oldPos, RItem.unren, if_neg (Nat.not_le.mpr hlt)]
      rfl
    rw [hback]
    refine ⟨key, k - n, z₀, d', rfl, ⟨z₀, d', hmem, rfl, by omega, ?_⟩, hmem, ?_, p, d' + 1, hp, rfl, ?_⟩
    · intro ij hij
      have := hun (n + ij.1, n + ij.2) (by
        rw [hpairs, readoutPairs_congr Cat hprog]
        exact List.mem_append_right _ (List.mem_map.mpr ⟨ij, hij, rfl⟩))
      simp only at this
      omega
    · have htok' : (CTok.item ⟨κ, none, p⟩, Lc ++ PAtom.old ⟨key, none, z₀⟩ false :: Rc) ∈ r.hubTok x := by
        rw [hCh] at htok; simpa using htok
      have := cvFwdSide_eq Cat hs hS hd htok' (k - n)
      have e2 : patomsFlen Cat ws Lc + (k - n) = k := by omega
      rw [e2] at this
      simp only [RItem.unren, if_neg (Nat.not_le.mpr hlt)] at this
      simp only [Record.cvFwd, show ¬ 3 ≤ 2 by omega, ↓reduceIte]
      exact this
    · rw [← hws]
      obtain ⟨-, h1a, h1b⟩ := backward_cat hB hn₁
      obtain ⟨-, h2a, h2b⟩ := backward_cat hB hn₂
      have l0 : (Cat.flatW ((r.clearGrown x).program.word (p - 2))).length = n := hdual
      have l1 : (Cat.flatW ((r.clearGrown x).program.word z₀)).length = m := rfl
      rw [word_cat_of hn₁ h1a h1b, word_cat_of hn₂ h2a h2b, Cat.flatW_append, Cat.flatW_append,
        List.getElem?_append_left (by rw [List.length_append, l0, l1]; omega),
        List.getElem?_append_right (by rw [l0]; omega), l0]

/-- **An end of the cleared diagram goes back to an end, and forward to itself.** -/
theorem cvEnd_side' (hS' : StageInv K letters (r.clearVertex x)) {κ c k : ℕ}
    (h : Record.WEnd Cat K (r.clearVertex x) (.side κ c k)) :
    Record.WEnd Cat K (r.clearGrown x) (r.cvBack Cat K x ws (.side κ c k)) ∧
      r.cvFwd Cat x ws (r.cvBack Cat K x ws (.side κ c k)) = .side κ c k := by
  obtain ⟨κ', k', -, -, e, h1, -, h2, -⟩ := cvEnd_side Cat K hs hS hd hS' h
  rw [e]
  exact ⟨h1, h2⟩

/-- **The words of the legs stay through the clearing**: the clearing adds only placed cups. -/
theorem clearVertex_legWords : Record.legWords Cat K (r.clearVertex x) = Record.legWords Cat K (r.clearGrown x) := by
  obtain ⟨more, hm, hmd⟩ := clearFaces_new_cups r ws x (splitCorners (chainToks ch gp)) r.faces (r.exprs, r.forms)
  have hex : (r.clearVertex x).exprs = r.exprs ++ more := by unfold Record.clearVertex; rw [hd]; exact hm
  have hex₀ : (r.clearGrown x).exprs = r.exprs := by unfold Record.clearGrown; rw [hd]
  have hprog : (r.clearVertex x).program = (r.clearGrown x).program := by
    rw [Record.clearVertex_program hd, Record.clearGrown_program_eq hd]
  funext i j
  unfold Record.legWords
  rw [hex, hex₀, hprog]
  by_cases hi : i < r.exprs.length
  · rw [List.getD_append _ _ _ _ hi]
  · have e1 : r.exprs.getD i (ENode.cup 0) = .cup 0 := List.getD_eq_default _ _ (by omega)
    rw [List.getD_append_right _ _ _ _ (by omega), e1]
    by_cases hi' : i - r.exprs.length < more.length
    · rw [List.getD_eq_getElem _ _ hi']
      obtain ⟨p, a, i', -, he⟩ := hmd _ (List.getElem_mem hi')
      rw [he]
    · have e2 : more.getD (i - r.exprs.length) (ENode.cup 0) = .cup 0 := List.getD_eq_default _ _ (by omega)
      rw [e2]

theorem clearVertex_legLeaf : Record.legLeaf Cat (r.clearVertex x) = Record.legLeaf Cat (r.clearGrown x) := by
  obtain ⟨more, hm, hmd⟩ := clearFaces_new_cups r ws x (splitCorners (chainToks ch gp)) r.faces (r.exprs, r.forms)
  have hex : (r.clearVertex x).exprs = r.exprs ++ more := by unfold Record.clearVertex; rw [hd]; exact hm
  have hex₀ : (r.clearGrown x).exprs = r.exprs := by unfold Record.clearGrown; rw [hd]
  have hprog : (r.clearVertex x).program = (r.clearGrown x).program := by
    rw [Record.clearVertex_program hd, Record.clearGrown_program_eq hd]
  funext i j o
  unfold Record.legLeaf
  rw [hex, hex₀, hprog]
  by_cases hi : i < r.exprs.length
  · rw [List.getD_append _ _ _ _ hi]
  · have e1 : r.exprs.getD i (ENode.cup 0) = .cup 0 := List.getD_eq_default _ _ (by omega)
    rw [List.getD_append_right _ _ _ _ (by omega), e1]
    by_cases hi' : i - r.exprs.length < more.length
    · rw [List.getD_eq_getElem _ _ hi']
      obtain ⟨p, a, i', -, he⟩ := hmd _ (List.getElem_mem hi')
      rw [he]
    · have e2 : more.getD (i - r.exprs.length) (ENode.cup 0) = .cup 0 := List.getD_eq_default _ _ (by omega)
      rw [e2]

theorem clearVertex_markerAux : Record.markerAux Cat K (r.clearVertex x) = Record.markerAux Cat K (r.clearGrown x) := by
  funext e
  unfold Record.markerAux Record.legAux Record.legLetter
  rw [clearVertex_legWords Cat K hs hS hd]

theorem clearVertex_runStarts : Record.runStarts Cat K (r.clearVertex x) = Record.runStarts Cat K (r.clearGrown x) := by
  funext i j o
  unfold Record.runStarts Record.legLeaving Record.legAux Record.legLetter
  rw [clearVertex_legWords Cat K hs hS hd]

theorem clearVertex_markerLeaf : Record.markerLeaf Cat (r.clearVertex x) = Record.markerLeaf Cat (r.clearGrown x) := by
  funext e
  unfold Record.markerLeaf
  rw [clearVertex_legLeaf Cat K hs hS hd]

/-- **An end of the cleared diagram is auxiliary, or a start, as its image back.** -/
theorem cvEnd_aux_start (hS' : StageInv K letters (r.clearVertex x))
    (hAlign : ∀ f < r.faces.length, ClearFaceAlign Cat K r x ws f) (a : WPos)
    (ha : Record.WEnd Cat K (r.clearVertex x) a) :
    (Record.AuxAt Cat K (r.clearVertex x) a ↔ Record.AuxAt Cat K (r.clearGrown x) (r.cvBack Cat K x ws a)) ∧
    (Record.StartAt Cat K (r.clearVertex x) a ↔ Record.StartAt Cat K (r.clearGrown x) (r.cvBack Cat K x ws a)) := by
  cases a with
  | content f y =>
    obtain ⟨hb, -⟩ := cvEnd_content Cat K hd hAlign ha
    rw [hb]
    have hf : f < r.faces.length := by have := ha.1; rwa [clearVertex_faces_length] at this
    obtain ⟨θ, hE, -⟩ := cvAlign Cat K hd hAlign hf
    have hm : markers (Record.nodeTagged Cat K (r.clearVertex x) (Record.faceContent (r.clearVertex x) f)) =
        markers (Record.nodeTagged Cat K (r.clearGrown x) (Record.faceContent (r.clearGrown x) f)) := by
      rw [hE, PlusCatalogue.markers_chainE]
    have hlen : (r.clearVertex x).faces.length = (r.clearGrown x).faces.length := by
      rw [clearVertex_faces_length, clearGrown_faces]
    have hmA := clearVertex_markerAux Cat K hs hS hd
    have hrS := clearVertex_runStarts Cat K hs hS hd
    unfold Record.AuxAt Record.StartAt Record.WAuxEnd Record.WStart
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rintro (⟨f₁, y₁, e, hf₁, e', he', rfl, hx⟩ | ⟨_, _, e, -⟩)
      · cases e
        exact .inl ⟨f, _, rfl, by rw [← hlen]; exact hf₁, e', by rw [← hm]; exact he', rfl, by rw [← hmA]; exact hx⟩
      · cases e
    · rintro (⟨f₁, y₁, e, hf₁, e', he', rfl, hx⟩ | ⟨_, _, e, -⟩)
      · cases e
        exact .inl ⟨f, _, rfl, by rw [hlen]; exact hf₁, e', by rw [hm]; exact he', rfl, by rw [hmA]; exact hx⟩
      · cases e
    · rintro (⟨f₁, y₁, e, hf₁, e', he', rfl, hx⟩ | ⟨_, _, e, -⟩)
      · cases e
        exact .inl ⟨f, _, rfl, by rw [← hlen]; exact hf₁, e', by rw [← hm]; exact he', rfl, by rw [← hrS]; exact hx⟩
      · cases e
    · rintro (⟨f₁, y₁, e, hf₁, e', he', rfl, hx⟩ | ⟨_, _, e, -⟩)
      · cases e
        exact .inl ⟨f, _, rfl, by rw [hlen]; exact hf₁, e', by rw [hm]; exact he', rfl, by rw [hrS]; exact hx⟩
      · cases e
  | side κ c k =>
    obtain ⟨κ', k', p', d', hb, hE₀, hp₀, -, p, d, hp, rfl, hlet⟩ := cvEnd_side Cat K hs hS hd hS' ha
    rw [hb]
    have hnd' := hS'.keysNodup
    have hnd₀ : ((r.clearGrown x).rtrees.flatMap RTree.keys).Nodup := by
      rw [Record.clearGrown_rtrees]; exact hS.keysNodup
    obtain ⟨a₁, s₁⟩ := wSideAux_iff_of_end Cat K hnd' ha hp
    obtain ⟨a₀, s₀⟩ := wSideAux_iff_of_end Cat K hnd₀ hE₀ hp₀
    rw [Record.clearVertex_program hd] at a₁ s₁
    rw [Record.clearGrown_program_eq hd] at a₀ s₀
    have hA : ∀ (r₁ : Record) (κ₁ k₁ : ℕ), Record.AuxAt Cat K r₁ (.side κ₁ 2 k₁) ↔ Record.WSideAux Cat r₁ κ₁ k₁ := by
      intro r₁ κ₁ k₁
      unfold Record.AuxAt
      constructor
      · rintro (⟨_, _, h, -⟩ | ⟨_, _, h, h'⟩)
        · cases h
        · cases h; exact h'
      · intro h; exact .inr ⟨_, _, rfl, h⟩
    have hS₁ : ∀ (r₁ : Record) (κ₁ k₁ : ℕ), Record.StartAt Cat K r₁ (.side κ₁ 2 k₁) ↔
        Record.WSideStart Cat r₁ κ₁ k₁ := by
      intro r₁ κ₁ k₁
      unfold Record.StartAt
      constructor
      · rintro (⟨_, _, h, -⟩ | ⟨_, _, h, h'⟩)
        · cases h
        · cases h; exact h'
      · intro h; exact .inr ⟨_, _, rfl, h⟩
    rw [hA, hA, a₁, a₀, hS₁, hS₁, s₁, s₀, hlet]
    exact ⟨Iff.rfl, Iff.rfl⟩

/-- The markers of a face stay through the clearing. -/
theorem cvMarkers (hAlign : ∀ f < r.faces.length, ClearFaceAlign Cat K r x ws f) {f : ℕ}
    (hf : f < (r.clearVertex x).faces.length) :
    markers (Record.nodeTagged Cat K (r.clearVertex x) (Record.faceContent (r.clearVertex x) f)) =
      markers (Record.nodeTagged Cat K (r.clearGrown x) (Record.faceContent (r.clearGrown x) f)) := by
  rw [clearVertex_faces_length] at hf
  obtain ⟨θ, hE, -⟩ := cvAlign Cat K hd hAlign hf
  rw [hE, PlusCatalogue.markers_chainE]

/-- **The codes of the markers name them** on the cleared diagram, as before. -/
theorem cvCodes (hAlign : ∀ f < r.faces.length, ClearFaceAlign Cat K r x ws f)
    (hc : ∀ f f' e e', e ∈ markers (Record.nodeTagged Cat K (r.clearGrown x) (Record.faceContent (r.clearGrown x) f)) →
      e' ∈ markers (Record.nodeTagged Cat K (r.clearGrown x) (Record.faceContent (r.clearGrown x) f')) →
      f < (r.clearGrown x).faces.length → f' < (r.clearGrown x).faces.length → e.2.1 = e'.2.1 → f = f' ∧ e = e') :
    ∀ f f' e e', e ∈ markers (Record.nodeTagged Cat K (r.clearVertex x) (Record.faceContent (r.clearVertex x) f)) →
      e' ∈ markers (Record.nodeTagged Cat K (r.clearVertex x) (Record.faceContent (r.clearVertex x) f')) →
      f < (r.clearVertex x).faces.length → f' < (r.clearVertex x).faces.length → e.2.1 = e'.2.1 → f = f' ∧ e = e' := by
  intro f f' e e' he he' hf hf' h
  rw [cvMarkers Cat K hs hS hd hAlign hf] at he
  rw [cvMarkers Cat K hs hS hd hAlign hf'] at he'
  have hl : (r.clearVertex x).faces.length = (r.clearGrown x).faces.length := by
    rw [clearVertex_faces_length, clearGrown_faces]
  exact hc f f' e e' he he' (by rw [← hl]; exact hf) (by rw [← hl]; exact hf') h

/-- **Every marker of the cleared diagram is a marker before.** -/
theorem cvMarker (hAlign : ∀ f < r.faces.length, ClearFaceAlign Cat K r x ws f) (f : ℕ) (e : ℕ × ℕ × (ℕ × Bool))
    (hf : f < (r.clearVertex x).faces.length)
    (he : e ∈ markers (Record.nodeTagged Cat K (r.clearVertex x) (Record.faceContent (r.clearVertex x) f))) :
    f < (r.clearGrown x).faces.length ∧ ∃ e₀ ∈ markers (Record.nodeTagged Cat K (r.clearGrown x)
      (Record.faceContent (r.clearGrown x) f)), e₀.1 = e.1 ∧ e₀.2.1 = e.2.1 := by
  have hl : (r.clearVertex x).faces.length = (r.clearGrown x).faces.length := by
    rw [clearVertex_faces_length, clearGrown_faces]
  rw [cvMarkers Cat K hs hS hd hAlign hf] at he
  exact ⟨by rw [← hl]; exact hf, e, he, rfl, rfl⟩

end Side

end SymPlGH.Paper.Section14Record
