module

public import SymPlGH.Paper.Section14RecordMoveWBClearPassInvItemWords
public import SymPlGH.Paper.Section14RecordMoveWBClearPassInvGFits

/-!
# The letters of the contents after the pass of a deleted corner (proof of Theorem 14.10, `Clearing`)

The letters of the content of every face are those of the strings of the items of its reading
(`StageInv.contentLetters`). Dart by dart and item by item (`GFaceFit` with `LetterRel`), the old legs read the old
strings; the near side of the crossing of the pass reads the old near side and the string `Y` of the pieces, which
are the strings of the moved items (`passRec_itemWord_near`, `passRec_itemWord_moved`); the far side reads `Y^∨` and
the old far side (`passRec_itemWord_far`), as the duals of the cups do. So the letters of the contents after the pass
are those of their readings (`passRec_contentLetters`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

variable {K : RecordKit} {letters : List ℕ} {r : Record} {k : ℕ}

theorem dualWord_twice (W : Word) : WordNode.dualWord (WordNode.dualWord W) = W := by
  simp [WordNode.dualWord, List.map_reverse, List.map_map, Function.comp_def]

/-! ## The trees and passages after the pass -/

section Trees

variable (hS : StageInv K letters r) (hs : PassSpot r k)

include hS hs in
theorem passRec_keysNodup : ((r.passRec k).rtrees.flatMap RTree.keys).Nodup := by
  refine (passRec_keys_perm hS hs).nodup_iff.mpr ?_
  split
  · next hf =>
    obtain ⟨-, -, -, -, -, -, -, hfr, -, -⟩ := passWs_facts hS hs
    rw [hfr] at hf
    have hnone := Option.isNone_iff_eq_none.mp hf
    refine List.nodup_append.mpr ⟨hS.keysNodup, List.nodup_singleton _, fun a ha b hb hab => ?_⟩
    rw [List.mem_singleton] at hb
    subst hb; subst hab
    obtain ⟨t, ht, hκ⟩ := List.mem_flatMap.mp ha
    exact passKey_fresh hS hnone hs t ht hκ
  · simpa using (show (r.trees.flatMap RTree.keys).Nodup from hS.keysNodup)

include hS hs in
/-- The passage of a crossing of a tree after the pass, among the trees. -/
theorem passRec_invAt_of {t : RTree} (ht : t ∈ (r.passRec k).trees) {key : ℕ} {b : Bool}
    (hb : t.invOf key = some b) : (r.passRec k).invAt key = b :=
  headD_invOf ht hb (passRec_keysNodup hS hs)

theorem invAt_of (hS : StageInv K letters r) {t : RTree} (ht : t ∈ r.trees) {key : ℕ} {b : Bool}
    (hb : t.invOf key = some b) : r.invAt key = b :=
  headD_invOf ht hb hS.keysNodup

include hS hs in
theorem passTree_invOf (t : RTree) {key : ℕ} (hk : r.passFresh k = true → key ≠ r.passKey k) :
    (r.passTree k t).invOf key = t.invOf key := by
  cases hf : r.passFresh k
  · rw [passTree_false hf, RTree.setNode_invOf]
  · rw [passTree_true hf, RTree.substCorner_invOf_ne _ _ _ (hk hf)]

include hS hs in
theorem mem_passRec_trees_of_vertex {v : ℕ × RTree} (hv : v ∈ r.vertexTrees) : r.passTree k v.2 ∈ (r.passRec k).trees :=
  (passRec_trees_perm hS hs).symm.subset (List.mem_append_left _ (List.mem_map_of_mem (List.mem_map_of_mem hv)))

include hS hs in
theorem mem_passRec_trees_of_stretch {t : RTree} (ht : t ∈ r.stretchTrees) : t ∈ (r.passRec k).trees :=
  (passRec_trees_perm hS hs).symm.subset (List.mem_append_right _ ht)

include hS hs in
/-- **The old items read their old strings after the pass.** -/
theorem passRec_itemWord_old {it : RItem} (hit : it ∈ r.allItems) :
    (r.passRec k).itemWord it = r.itemWord it := by
  obtain ⟨⟨more, hm⟩, -, -, -, -, -, -, hfr, -, hk'⟩ := passWs_facts hS hs
  have hnode := node_lt_of_allItems hS hit
  rw [itemWord_eq, itemWord_eq, passRec_program hs.fz_ne, hm]
  unfold itemWordWith
  rcases hside : it.side with _ | s
  · simp only; rw [WordProgram.word_append _ _ hnode]
  · have hkey : it.key ∈ r.crossingKeys := (hS.keyed.2 it hit).1 (by simp [hside])
    obtain ⟨t, ht, hκ⟩ := List.mem_flatMap.mp hkey
    obtain ⟨b, hb⟩ := RTree.invOf_of_mem it.key t hκ
    have hold := invAt_of hS ht hb
    have hnew : (r.passRec k).invAt it.key = b := by
      have hne : r.passFresh k = true → it.key ≠ r.passKey k := by
        intro hf e
        rw [hfr] at hf
        have := lt_keyBound_of_tree r ht (RTree.crossingKeys_sub_keys t _ hκ)
        rw [e, hk' (Option.isNone_iff_eq_none.mp hf)] at this
        omega
      rw [Record.trees_split] at ht
      rcases List.mem_append.mp ht with ht | ht
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ht
        exact passRec_invAt_of hS hs (mem_passRec_trees_of_vertex hS hs hv)
          (by rw [passTree_invOf hS hs _ hne]; exact hb)
      · exact passRec_invAt_of hS hs (mem_passRec_trees_of_stretch hS hs ht) hb
    rw [hold, hnew]
    simp only [crossWord, WordProgram.word_append _ _ hnode]

/-- The passage of the crossing of the pass: that of the old crossing, the inverse one for a new crossing. -/
def passInv : Option (ℕ × ℕ × Bool) → Bool
  | none => true
  | some (_, _, inv) => inv

include hS hs in
/-- **The passage of the crossing of the pass after the pass.** -/
theorem passRec_invAt_key : (r.passRec k).invAt (r.passKey k) = passInv (r.passFound k) := by
  obtain ⟨-, -, -, -, -, -, -, hfr, hk, hk'⟩ := passWs_facts hS hs
  cases hf : r.passFound k with
  | none =>
    have hfr' : r.passFresh k = true := by rw [hfr, hf]; rfl
    have hc := passCount_fresh hS hs hfr'
    unfold cornerCount at hc
    obtain ⟨t, ht, hcn⟩ := List.mem_flatMap.mp (List.count_pos_iff.mp
      (show 0 < ((r.vertexTrees.map Prod.snd).flatMap RTree.cornerNames).count (r.passCn k) by omega))
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ht
    refine passRec_invAt_of hS hs (mem_passRec_trees_of_vertex hS hs hv) ?_
    rw [passTree_true hfr']
    exact RTree.substCorner_invOf_self _ _ _ v.2 (passKey_fresh hS hf hs v.2 (by
      rw [Record.trees_split]; exact List.mem_append_left _ (List.mem_map_of_mem hv))) hcn
  | some x =>
    obtain ⟨κ, p, inv⟩ := x
    have hfr' : r.passFresh k = false := by rw [hfr, hf]; rfl
    obtain ⟨v, hv, hcc, -, -⟩ := passFound_spec hS hf
    have hvk : v.2.keys.Nodup := by
      have := hS.keysNodup
      rw [show r.rtrees = r.trees from rfl, Record.trees_split, List.flatMap_append] at this
      exact ((List.nodup_flatMap.mp (List.nodup_append.mp this).1).1 v.2 (List.mem_map_of_mem hv))
    have hinv := RTree.cornerCrossing_invOf _ v.2 hvk hcc
    rw [hk κ p inv hf]
    refine passRec_invAt_of hS hs (mem_passRec_trees_of_vertex hS hs hv) ?_
    rw [passTree_false hfr', RTree.setNode_invOf, hinv]
    rfl

include hS hs in
/-- **The moved items read the strings of the pieces.** -/
theorem passRec_itemWord_moved :
    (r.passMoved k).map (r.passRec k).itemWord = (intervalPieces (r.passFz k)).map (pieceWord (r.passWs k)) := by
  unfold Record.passMoved intervalItems intervalPieces
  rw [List.map_flatMap, List.map_flatMap]
  refine List.flatMap_congr fun t ht => ?_
  have htr : t.2 ∈ r.stretchTrees := by
    cases hl : r.stretches.lookup (r.graph.L k) with
    | none => simp [Record.passFz, Record.stretchOf, hl] at ht
    | some l =>
      simp only [Record.passFz, Record.stretchOf, hl, Option.getD_some] at ht
      obtain ⟨l₁, l₂, e, -⟩ := List.lookup_eq_some_iff.mp hl
      simp only [Record.stretchTrees, List.mem_flatMap, List.mem_map]
      exact ⟨(r.graph.L k, l), by rw [e]; simp, t, ht, rfl⟩
  have ht' := mem_passRec_trees_of_stretch hS hs htr
  have hnd : t.2.keys.Nodup := (List.nodup_flatMap.mp (passRec_keysNodup hS hs)).1 _ ht'
  have := RTree.ritems_words (r.passRec k).program (r.passRec k).invAt t.2 hnd
    fun key b hb => passRec_invAt_of hS hs ht' hb
  rw [passRec_program hs.fz_ne] at this
  rw [← this, ← passRec_program hs.fz_ne]
  exact List.map_congr_left fun it _ => itemWord_eq _ it

/-- The old near side (none for a new crossing). -/
def passNearOld (ws : WordProgram) : Option (ℕ × ℕ × Bool) → Word
  | none => []
  | some (_, p, inv) => WordNode.dualWord (crossWord ws p inv)

/-- The old far side (none for a new crossing). -/
def passFarOld (ws : WordProgram) : Option (ℕ × ℕ × Bool) → Word
  | none => []
  | some (_, p, inv) => crossWord ws p inv

include hS hs in
/-- The node of the crossing of the pass reads the old node and the string of the pieces. -/
theorem passNode_word : (r.passWs k).word (r.passNode k) = match r.passFound k with
    | none => piecesWord r.program (intervalPieces (r.passFz k))
    | some (_, p, true) => r.program.word p ++ piecesWord r.program (intervalPieces (r.passFz k))
    | some (_, p, false) => WordNode.dualWord (piecesWord r.program (intervalPieces (r.passFz k))) ++
        r.program.word p := by
  obtain ⟨⟨m₁, hm₁⟩, -, hY, hYw, -⟩ := passWy_facts hS hs
  show (r.passPc k).1.word (r.passPc k).2.2.1 = _
  unfold Record.passPc
  cases hf : r.passFound k with
  | none => exact hYw
  | some x =>
    obtain ⟨κ, p, inv⟩ := x
    obtain ⟨-, -, -, -, hp⟩ := passFound_spec hS hf
    have hpw : (r.passWy k).1.word p = r.program.word p := by rw [hm₁]; exact WordProgram.word_append _ _ hp
    have hp' : p < (r.passWy k).1.length := by rw [hm₁, List.length_append]; omega
    cases inv
    · simp only [passCrossing]
      rw [word_snoc_two]
      simp [WordNode.read, show p ≠ (r.passWy k).1.length by omega, hYw, hpw]
    · simp only [passCrossing]
      rw [word_snoc_read]
      simp [WordNode.read, hYw, hpw]

include hS hs in
/-- **The near side of the crossing of the pass reads the old near side and the string of the pieces.** -/
theorem passRec_itemWord_near : (r.passRec k).itemWord (r.passNear k) =
    passNearOld (r.passWs k) (r.passFound k) ++ piecesWord r.program (intervalPieces (r.passFz k)) := by
  obtain ⟨⟨more, hm⟩, -⟩ := passWs_facts hS hs
  rw [itemWord_eq, passRec_program hs.fz_ne]
  have hinv := passRec_invAt_key hS hs
  have hnw := passNode_word hS hs
  simp only [itemWordWith, Record.passNear]
  rw [hinv]
  cases hf : r.passFound k with
  | none => simp only [hf] at hnw; simp [passInv, passNearOld, crossWord, hnw, dualWord_twice]
  | some x =>
    obtain ⟨κ, p, inv⟩ := x
    obtain ⟨-, -, -, -, hp⟩ := passFound_spec hS hf
    have hpw : (r.passWs k).word p = r.program.word p := by rw [hm]; exact WordProgram.word_append _ _ hp
    cases inv <;> simp only [hf] at hnw <;> simp [passInv, passNearOld, crossWord, hnw, hpw, dualWord_twice]

include hS hs in
/-- **The far side of the crossing of the pass reads the dual of the string of the pieces and the old far side.** -/
theorem passRec_itemWord_far : (r.passRec k).itemWord (r.passFar k) =
    WordNode.dualWord (piecesWord r.program (intervalPieces (r.passFz k))) ++
      passFarOld (r.passWs k) (r.passFound k) := by
  obtain ⟨⟨more, hm⟩, -⟩ := passWs_facts hS hs
  rw [itemWord_eq, passRec_program hs.fz_ne]
  have hinv := passRec_invAt_key hS hs
  have hnw := passNode_word hS hs
  simp only [itemWordWith, Record.passFar]
  rw [hinv]
  cases hf : r.passFound k with
  | none => simp only [hf] at hnw; simp [passInv, passFarOld, crossWord, hnw]
  | some x =>
    obtain ⟨κ, p, inv⟩ := x
    obtain ⟨-, -, -, -, hp⟩ := passFound_spec hS hf
    have hpw : (r.passWs k).word p = r.program.word p := by rw [hm]; exact WordProgram.word_append _ _ hp
    cases inv <;> simp only [hf] at hnw <;> simp [passInv, passFarOld, crossWord, hnw, hpw, dualWord_twice]

include hS hs in
/-- The old sides read their strings after the pass. -/
theorem passRec_itemWord_oldSides {κ p : ℕ} {inv : Bool} (hfd : r.passFound k = some (κ, p, inv)) :
    (r.passRec k).itemWord (oldNear κ p) = passNearOld (r.passWs k) (r.passFound k) ∧
      (r.passRec k).itemWord (oldFar κ p) = passFarOld (r.passWs k) (r.passFound k) := by
  obtain ⟨-, -, -, -, -, -, -, -, hk, -⟩ := passWs_facts hS hs
  have hinv := passRec_invAt_key hS hs
  rw [hk κ p inv hfd, hfd] at hinv
  rw [itemWord_eq, itemWord_eq, passRec_program hs.fz_ne, hfd]
  simp [itemWordWith, oldNear, oldFar, passNearOld, passFarOld, hinv, passInv]

end Trees

end SymPlGH.Paper.Section14Record
