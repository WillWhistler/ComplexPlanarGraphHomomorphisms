module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStagePassOld
public import SymPlGH.Paper.Section14RecordPlusRunsMoveNormMergeOcc
public import SymPlGH.Paper.Section14RecordPlusRunsMoveNormBridge

/-!
# The pass of a deleted corner below a crossing keeps the invariant of the expansion (Theorem 14.10, `Clearing`;
Lemma 14.23)

Let a crossing `κ` (by the node `p`) lie directly above the corner leaf of `k`, and let a record `B` with the
program, the expressions and the forms of the pass at `k` read the pass by a new crossing with the key `K' =
r.keyBound` on a node `P₂`, carry the crossings of `r` and the crossing `K'`, and the readout leaves of `r`. When
the node of the pass is the concatenation of `p` and `P₂` (in the order of the passage) and occurs nowhere in `B`,
merging the crossings `κ` and `K'` into the key `K' + 1` is a merging of `Record.MergeItems` (`passOld_mergeItems`),
and renaming the key `K' + 1` to `κ` gives the record after the pass (`passOld_keySwap`). So the pass keeps the
invariant of the expansion and the cover of the faces when `B` does (`plusInvCover_passRec_of_fresh`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-! ## Trees -/

/-- A crossing with the node of the key `κ` replaced. -/
def setNodeC (κ n : ℕ) (c : ℕ × ℕ × Bool) : ℕ × ℕ × Bool := if c.1 = κ then (c.1, n, c.2.2) else c

mutual
theorem RTree.setNode_crossT (κ n : ℕ) : ∀ t : RTree, (t.setNode κ n).crossT = t.crossT.map (setNodeC κ n)
  | .equality cs => by simp only [RTree.setNode, RTree.crossT]; exact RForest.setNode_crossT κ n cs
  | .crossing key p inv c => by
    simp only [RTree.setNode, RTree.crossT, List.map_cons, RTree.setNode_crossT κ n c, setNodeC]
    by_cases h : key = κ <;> simp [h]
  | .readout _ _ _ _ => rfl
  | .corner _ => rfl
theorem RForest.setNode_crossT (κ n : ℕ) : ∀ cs : RForest, (cs.setNode κ n).crossT = cs.crossT.map (setNodeC κ n)
  | .nil => rfl
  | .cons t rest => by
    simp only [RForest.setNode, RForest.crossT, List.map_append]
    rw [RTree.setNode_crossT κ n t, RForest.setNode_crossT κ n rest]
end

mutual
theorem RTree.setNode_readoutsKND (κ n : ℕ) : ∀ t : RTree, (t.setNode κ n).readoutsKND = t.readoutsKND
  | .equality cs => by simp only [RTree.setNode, RTree.readoutsKND]; exact RForest.setNode_readoutsKND κ n cs
  | .crossing key p inv c => by simp only [RTree.setNode, RTree.readoutsKND]; exact RTree.setNode_readoutsKND κ n c
  | .readout _ _ _ _ => rfl
  | .corner _ => rfl
theorem RForest.setNode_readoutsKND (κ n : ℕ) : ∀ cs : RForest, (cs.setNode κ n).readoutsKND = cs.readoutsKND
  | .nil => rfl
  | .cons t rest => by
    simp only [RForest.setNode, RForest.readoutsKND]
    rw [RTree.setNode_readoutsKND κ n t, RForest.setNode_readoutsKND κ n rest]
end

mutual
theorem RTree.passCrossT_keys : ∀ t : RTree, t.crossT.map Prod.fst = t.crossingKeys
  | .equality cs => RForest.passCrossT_keys cs
  | .crossing key p inv c => by simp [RTree.crossT, RTree.crossingKeys, RTree.passCrossT_keys c]
  | .readout _ _ _ _ => rfl
  | .corner _ => rfl
theorem RForest.passCrossT_keys : ∀ cs : RForest, cs.crossT.map Prod.fst = cs.crossingKeys
  | .nil => rfl
  | .cons t rest => by
    simp [RForest.crossT, RForest.crossingKeys, RTree.passCrossT_keys t, RForest.passCrossT_keys rest]
end

mutual
theorem RTree.cornerCrossing_mem_crossT (cn : ℕ) : ∀ (t : RTree) {c : ℕ × ℕ × Bool},
    t.cornerCrossing cn = some c → c ∈ t.crossT
  | .equality cs, c, h => RForest.cornerCrossing_mem_crossT cn cs h
  | .crossing key q i d, c, h => by
    simp only [RTree.cornerCrossing] at h
    split at h
    · cases h; simp [RTree.crossT]
    · exact List.mem_cons_of_mem _ (RTree.cornerCrossing_mem_crossT cn d h)
  | .readout _ _ _ _, _, h => by simp [RTree.cornerCrossing] at h
  | .corner _, _, h => by simp [RTree.cornerCrossing] at h
theorem RForest.cornerCrossing_mem_crossT (cn : ℕ) : ∀ (cs : RForest) {c : ℕ × ℕ × Bool},
    cs.cornerCrossing cn = some c → c ∈ cs.crossT
  | .nil, _, h => by simp [RForest.cornerCrossing] at h
  | .cons t rest, c, h => by
    simp only [RForest.cornerCrossing] at h
    simp only [RForest.crossT, List.mem_append]
    cases ht : t.cornerCrossing cn with
    | none => rw [ht, Option.none_or] at h; exact .inr (RForest.cornerCrossing_mem_crossT cn rest h)
    | some c' => rw [ht, Option.some_or] at h; cases h; exact .inl (RTree.cornerCrossing_mem_crossT cn t ht)
end

mutual
theorem RTree.substCorner_crossT (cn κ p' : ℕ) : ∀ t : RTree, (RTree.substCorner cn (passX cn κ p') t).crossT.Perm
    (t.crossT ++ List.replicate (t.cornerNames.count cn) (κ, p', true))
  | .equality cs => by
    simp only [RTree.substCorner, RTree.crossT, RTree.cornerNames]; exact RForest.substCorner_crossT cn κ p' cs
  | .crossing key p inv c => by
    simp only [RTree.substCorner, RTree.crossT, RTree.cornerNames, List.cons_append]
    exact (RTree.substCorner_crossT cn κ p' c).cons _
  | .readout _ _ _ _ => by simp [RTree.substCorner, RTree.crossT, RTree.cornerNames]
  | .corner c => by
    simp only [RTree.substCorner]
    split
    · subst c; simp [RTree.crossT, RTree.cornerNames]
    · next h => simp [RTree.crossT, RTree.cornerNames, List.count_singleton, h]
theorem RForest.substCorner_crossT (cn κ p' : ℕ) : ∀ cs : RForest,
    (RForest.substCorner cn (passX cn κ p') cs).crossT.Perm
      (cs.crossT ++ List.replicate (cs.cornerNames.count cn) (κ, p', true))
  | .nil => by simp [RForest.substCorner, RForest.crossT, RForest.cornerNames]
  | .cons t rest => by
    simp only [RForest.substCorner, RForest.crossT, RForest.cornerNames, List.count_append, List.replicate_add]
    refine ((RTree.substCorner_crossT cn κ p' t).append (RForest.substCorner_crossT cn κ p' rest)).trans ?_
    simp only [List.append_assoc]
    refine List.Perm.append_left _ ?_
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.Perm.append_right _ List.perm_append_comm
end

/-! ## Lookups and shared leaves -/

theorem passLookup_none {l : List (ℕ × ℕ × Bool)} {k : ℕ} (h : ∀ c ∈ l, c.1 ≠ k) :
    (l.map fun c => (c.1, c.2.2)).lookup k = none := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    simp only [List.map_cons, List.lookup]
    rw [show (k == c.1) = false by simpa using Ne.symm (h c List.mem_cons_self)]
    exact ih fun c' hc' => h c' (List.mem_cons_of_mem _ hc')

/-- **Two lists of crossings with distinct keys have the same passage at two keys** when the crossings at them have
the same passages. -/
theorem passLookup_eq {l l' : List (ℕ × ℕ × Bool)} (hnd : (l.map Prod.fst).Nodup) (hnd' : (l'.map Prod.fst).Nodup)
    {a b : ℕ} (h : ∀ v, (∃ q, (a, q, v) ∈ l) ↔ (∃ q, (b, q, v) ∈ l')) :
    (l.map fun c => (c.1, c.2.2)).lookup a = (l'.map fun c => (c.1, c.2.2)).lookup b := by
  by_cases ha : ∃ c ∈ l, c.1 = a
  · obtain ⟨⟨a', q, v⟩, hc, rfl⟩ := ha
    obtain ⟨q', hq'⟩ := (h v).mp ⟨q, hc⟩
    rw [lookup_of_mem_cross hnd hc, lookup_of_mem_cross hnd' hq']
  · push_neg at ha
    rw [passLookup_none ha, passLookup_none]
    rintro ⟨b', q, v⟩ hc rfl
    obtain ⟨q', hq'⟩ := (h v).mpr ⟨q, hc⟩
    exact ha _ hq' rfl

variable {K : RecordKit} in
theorem sharedLeaf_of_nodes {r r' : Record} (hp : r'.program = r.program) (he : r'.exprs = r.exprs)
    (hn : ∀ x, x ∈ Record.itemNodes r' ↔ x ∈ Record.itemNodes r) (q : ℕ) :
    Record.SharedLeaf K r' q ↔ Record.SharedLeaf K r q := by
  unfold Record.SharedLeaf Record.PortFree
  rw [hp, he]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun x hx => h2 x ((hn x).mpr hx)⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun x hx => h2 x ((hn x).mp hx)⟩

/-! ## The expressions of the two passes -/

theorem cupChain_congr {ws ws' : WordProgram} : ∀ (ps : List ℕ) (a i n : ℕ), ps.map ws.word = ps.map ws'.word →
    cupChain ws ps a i n = cupChain ws' ps a i n
  | [], _, _, _, _ => rfl
  | q :: ps, a, i, n, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [cupChain, h.1, cupChain_congr ps n _ (n + 1) h.2]

theorem passItemLetters_congr {ws ws' : WordProgram} {l : List RItem} (h : ∀ it ∈ l, ws.word it.node = ws'.word it.node) :
    itemLetters ws l = itemLetters ws' l := by
  unfold itemLetters
  rw [List.map_congr_left fun it hit => by rw [h it hit]]

theorem ne_of_mem_drop_idxOf {l : List ℕ} (hnd : l.Nodup) {i k : ℕ} (hi : i ∈ l.drop (l.idxOf k + 1)) : i ≠ k := by
  rintro rfl
  have hi' : i ∈ l := List.mem_of_mem_drop hi
  have := List.nodup_iff_count_le_one.mp hnd i
  have e := List.take_append_drop (l.idxOf i + 1) l
  rw [← e, List.count_append] at this
  have h1 : 0 < (l.take (l.idxOf i + 1)).count i := by
    apply List.count_pos_iff.mpr
    exact List.mem_take_iff_getElem.mpr ⟨l.idxOf i, by
      simp [List.idxOf_lt_length_iff.mpr hi'], List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hi')⟩
  have h2 : 0 < (l.drop (l.idxOf i + 1)).count i := List.count_pos_iff.mpr hi
  omega

section Exprs

variable {K : RecordKit} {letters : List ℕ} {r : Record} {k : ℕ}

/-- **The pass below a crossing and the pass of the record with the corner leaf set apart have the same
expressions.** -/
theorem passRec_exprs_hidden (hS : StageInv K letters r) (hs : PassSpot r k)
    (hcn : ((r.vertexTrees.map Prod.snd).flatMap RTree.cornerNames).count (r.passCn k) = 1) {κ p : ℕ} {inv : Bool}
    (hfd : r.passFound k = some (κ, p, inv)) (hkW : ∀ f ∈ r.faces, r.passA k ∈ f.1 → k ∉ f.1) :
    (r.passRec k).exprs = ((r.passHidden k).passRec k).exprs := by
  have hS₀ := passHidden_stageInv (k := k) hS
  have hs₀ := passHidden_spot hs hcn
  rw [passRec_exprs hs.fz_ne, passRec_exprs hs₀.fz_ne]
  have hw : (r.passPn k).map (r.passWs k).word = (r.passPn k).map ((r.passHidden k).passWs k).word := by
    rw [passPn_words hS hs]; exact (passPn_words hS₀ hs₀).symm
  obtain ⟨⟨m, hm⟩, -⟩ := passWs_facts hS hs
  obtain ⟨⟨m₀, hm₀⟩, -⟩ := passWs_facts hS₀ hs₀
  have hword : ∀ q < r.program.length, (r.passWs k).word q = ((r.passHidden k).passWs k).word q := by
    intro q hq
    rw [hm, hm₀, WordProgram.word_append _ _ hq]; exact (WordProgram.word_append r.program _ hq).symm
  obtain ⟨hcf, hkc⟩ := passCupFace_mem hs.face_k
  have hpos : r.passPos k = (r.passHidden k).passPos k := by
    unfold Record.passPos
    have hX : ((r.passCupFace k).1.drop ((r.passCupFace k).1.idxOf k + 1)).reverse.flatMap (r.passE k (r.passCupFace k)) =
        ((r.passCupFace k).1.drop ((r.passCupFace k).1.idxOf k + 1)).reverse.flatMap
          ((r.passHidden k).passE k (r.passCupFace k)) := by
      refine List.flatMap_congr fun i hi => ?_
      rw [List.mem_reverse] at hi
      have hi' : i ∈ (r.passCupFace k).1 := List.mem_of_mem_drop hi
      have hik : i ≠ k := ne_of_mem_drop_idxOf (face_nodup hS hcf) hi
      have hia : i ≠ r.passA k := fun e => passA_not_cupFace hS hs hkW (e ▸ hi')
      have hib : i ≠ r.passB k := fun e => passB_not_cupFace hS hs hkW (e ▸ hi')
      have hO := keys_of_ne hS hs hfd hcf hi' hib hik
      rw [passE_other _ hik hia hib, passHidden_passE, passFreshE_other _ _ hik hia hib]
      unfold Record.passO
      obtain ⟨-, -, -, -, -, -, -, -, hkey, -⟩ := passWs_facts hS hs
      rw [hkey κ p inv hfd, map_passRel_of_keys (fun it hit => (hO it hit).1),
        map_passRel_of_keys (fun it hit e => by have := (hO it hit).2; omega)]
    rw [hX]
    congr 1
    · refine passItemLetters_congr fun it hit => hword _ ?_
      obtain ⟨i, hi, hit⟩ := List.mem_flatMap.mp hit
      rw [List.mem_reverse] at hi
      have hi' : i ∈ (r.passCupFace k).1 := List.mem_of_mem_drop hi
      rw [passHidden_passE] at hit
      have hik : i ≠ k := ne_of_mem_drop_idxOf (face_nodup hS hcf) hi
      have hia : i ≠ r.passA k := fun e => passA_not_cupFace hS hs hkW (e ▸ hi')
      have hib : i ≠ r.passB k := fun e => passB_not_cupFace hS hs hkW (e ▸ hi')
      rw [passFreshE_other _ _ hik hia hib] at hit
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hit
      rw [passRel_of_key_ne (by have := key_lt_of_faceItems hS hcf hi' hy; omega)]
      exact node_lt_of_entry hS hcf hi' hy
    · exact passItemLetters_congr fun it hit => hword _ (node_lt_of_entry hS hcf hkc (List.mem_of_mem_take hit))
  rw [hpos, cupChain_congr _ _ _ _ hw, cupChain_congr _ _ _ _ hw]; rfl

end Exprs

end SymPlGH.Paper.Section14Record
