module

public import SymPlGH.Paper.Section14RecordMoveWBClearPassInvSides

/-!
# The entries after the pass of a deleted corner, in three steps (proof of Theorem 14.10, `Clearing`, on records)

The entries of a face after the pass (`Record.passE`) are the old entries changed in two steps
(`passE_eq_passE₂`):

* `Record.passE₁`: the moved items leave the start of the entry of `a`, and the near side of the crossing of the pass
  ends the entry of `b` (in place of the old near side);
* `Record.passE₂`: the entry of `k` reads, after the items of its stretch, the moved items and the far side of the
  crossing of the pass (in place of the old far side).

The strings of the moved items are those of the pieces of the moved stretch (`passMoved_letters`), one for each node
of the pieces (`passMoved_pn`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

variable {K : RecordKit} {letters : List ℕ} {r : Record} {k : ℕ}

/-! ## The moved items and the pieces -/

mutual
theorem RTree.ritems_nodes : ∀ t : RTree, t.ritems.map RItem.node = t.pieces.map Prod.fst
  | .equality cs => RForest.ritems_nodes cs
  | .crossing key p inv c => by
    simp [RTree.ritems, RTree.pieces, RTree.ritems_nodes c]
  | .readout _ _ _ _ => rfl
  | .corner _ => rfl
theorem RForest.ritems_nodes : ∀ cs : RForest, cs.ritems.map RItem.node = cs.pieces.map Prod.fst
  | .nil => rfl
  | .cons t rest => by
    simp only [RForest.ritems, RForest.pieces, List.map_append]
    rw [RTree.ritems_nodes t, RForest.ritems_nodes rest]
end

mutual
theorem RTree.ritems_node_lt {b : ℕ} : ∀ t : RTree, t.NodesBelow b → ∀ it ∈ t.ritems, it.node < b
  | .equality cs, h => RForest.ritems_node_lt cs h
  | .crossing key p inv c, h => by
    intro it hit
    simp only [RTree.ritems, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | hit | rfl
    · exact h.1
    · exact RTree.ritems_node_lt c h.2 it hit
    · exact h.1
  | .readout _ _ p _, h => by
    intro it hit
    simp only [RTree.ritems, List.mem_singleton] at hit
    subst hit; exact h
  | .corner _, _ => by simp [RTree.ritems]
theorem RForest.ritems_node_lt {b : ℕ} : ∀ cs : RForest, cs.NodesBelow b → ∀ it ∈ cs.ritems, it.node < b
  | .nil, _ => by simp [RForest.ritems]
  | .cons t rest, h => by
    intro it hit
    simp only [RForest.ritems, List.mem_append] at hit
    rcases hit with hit | hit
    · exact RTree.ritems_node_lt t h.1 it hit
    · exact RForest.ritems_node_lt rest h.2 it hit
end

theorem passMoved_nodes : (r.passMoved k).map RItem.node = (intervalPieces (r.passFz k)).map Prod.fst := by
  unfold Record.passMoved intervalItems intervalPieces
  rw [List.map_flatMap, List.map_flatMap]
  exact List.flatMap_congr fun t _ => RTree.ritems_nodes t.2

/-- An item of a reading is on the program. -/
theorem node_lt_of_allItems (hS : StageInv K letters r) {it : RItem} (hit : it ∈ r.allItems) :
    it.node < r.program.length := by
  obtain ⟨t, ht, hit⟩ := List.mem_flatMap.mp (hS.itemsOfTrees it hit)
  exact RTree.ritems_node_lt t (hS.treesBelow t ht) it hit

theorem node_lt_of_entry (hS : StageInv K letters r) {f : List ℕ × List (List RItem) × ℕ} (hff : f ∈ r.faces) {i : ℕ}
    (hi : i ∈ f.1) {it : RItem} (hit : it ∈ faceItems f i) : it.node < r.program.length := by
  refine node_lt_of_allItems hS ?_
  rw [allItems_eq_faceDarts hS]
  exact List.mem_flatMap.mpr ⟨(f, i), mem_faceDarts hff hi, hit⟩

theorem passMoved_node_lt (hS : StageInv K letters r) : ∀ it ∈ r.passMoved k, it.node < r.program.length := by
  intro it hit
  obtain ⟨t, ht, hit⟩ := List.mem_flatMap.mp hit
  exact RTree.ritems_node_lt t.2 (hS.treesBelow _ (stretchOf_trees _ t ht)) it hit

theorem piecesWord_length (ws : WordProgram) (ps : List (ℕ × Bool)) :
    (piecesWord ws ps).length = (ps.map fun x => (ws.word x.1).length).sum := by
  induction ps with
  | nil => rfl
  | cons x ps ih =>
    simp only [piecesWord, List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    simp [pieceWord, crossWord]
    split <;> simp [WordNode.dualWord]

/-- **The moved items read the string of the pieces.** -/
theorem passMoved_letters (hS : StageInv K letters r) {ws : WordProgram} (hws : ∃ more, ws = r.program ++ more) :
    itemLetters ws (r.passMoved k) = (piecesWord r.program (intervalPieces (r.passFz k))).length := by
  obtain ⟨more, rfl⟩ := hws
  rw [piecesWord_length]
  have e : itemLetters (r.program ++ more) (r.passMoved k) =
      (((r.passMoved k).map RItem.node).map fun p => (r.program.word p).length).sum := by
    unfold itemLetters
    rw [List.map_map]
    congr 1
    refine List.map_congr_left fun it hit => ?_
    simp only [Function.comp_apply]
    rw [WordProgram.word_append _ _ (passMoved_node_lt hS it hit)]
  rw [e, passMoved_nodes, List.map_map]
  rfl

/-- **One node of the pieces for each moved item**, of the length of its string. -/
theorem passMoved_pn (hS : StageInv K letters r) (hs : PassSpot r k) :
    List.Forall₂ (fun (it : RItem) (p : ℕ) => ((r.passWs k).word p).length = ((r.passWs k).word it.node).length)
      (r.passMoved k) (r.passPn k) := by
  obtain ⟨hlen, hpn⟩ := passPn_facts hS hs
  obtain ⟨⟨more, hm⟩, -⟩ := passWs_facts hS hs
  have hnodes := passMoved_nodes (r := r) (k := k)
  have hl₁ : (r.passMoved k).length = (intervalPieces (r.passFz k)).length := by
    rw [← List.length_map (f := RItem.node), hnodes, List.length_map]
  rw [List.forall₂_iff_get]
  refine ⟨by rw [hl₁, hlen], fun j h₁ h₂ => ?_⟩
  simp only [List.get_eq_getElem]
  rw [(hpn j h₂).2]
  have hj : j < (intervalPieces (r.passFz k)).length := by rw [← hl₁]; exact h₁
  have e : (r.passMoved k)[j].node = ((intervalPieces (r.passFz k))[j]).1 := by
    have := congrArg (fun l => l[j]?) hnodes
    simp only [List.getElem?_map, List.getElem?_eq_getElem h₁, List.getElem?_eq_getElem hj, Option.map_some,
      Option.some.injEq] at this
    exact this
  rw [hm, WordProgram.word_append _ _ (passMoved_node_lt hS _ (List.getElem_mem h₁)), e]

theorem sum_of_forall₂ (w : WordProgram) {l : List RItem} {ps : List ℕ}
    (h : List.Forall₂ (fun (it : RItem) (p : ℕ) => (w.word p).length = (w.word it.node).length) l ps) :
    (ps.map fun p => (w.word p).length).sum = (l.map fun it => (w.word it.node).length).sum := by
  induction h with
  | nil => rfl
  | cons hx _ ih => simp only [List.map_cons, List.sum_cons, hx, ih]

theorem nodesLetters_passPn (hS : StageInv K letters r) (hs : PassSpot r k) :
    nodesLetters (r.passWs k) (r.passPn k) = (piecesWord r.program (intervalPieces (r.passFz k))).length := by
  rw [← passMoved_letters hS (passWs_facts hS hs).1]
  exact sum_of_forall₂ _ (passMoved_pn hS hs)

theorem dropLast_cons_snoc {α : Type} (x : α) (l : List α) (y : α) : (x :: (l ++ [y])).dropLast = x :: l := by
  rw [← List.cons_append, List.dropLast_concat]

theorem dropLast_mid {α : Type} (T : List α) (x : α) (l : List α) (y : α) :
    (T ++ x :: (l ++ [y])).dropLast = T ++ x :: l := by
  rw [show T ++ x :: (l ++ [y]) = (T ++ x :: l) ++ [y] by simp, List.dropLast_concat]

/-! ## The two steps -/

/-- **The entries after the first step**: the moved items leave the start of the entry of `a`, and the near side of
the crossing of the pass ends the entry of `b`. -/
def Record.passE₁ (r : Record) (k : ℕ) (f : List ℕ × List (List RItem) × ℕ) (i : ℕ) : List RItem :=
  if i = r.passA k then (faceItems f i).drop (r.passMoved k).length
  else if i = r.passB k then (if r.passFresh k then faceItems f i else (faceItems f i).dropLast) ++ [r.passNear k]
  else faceItems f i

/-- **The entries after the second step**: the entry of `k` reads, after the items of its stretch, the moved items
and the far side of the crossing of the pass. -/
def Record.passE₂ (r : Record) (k : ℕ) (f : List ℕ × List (List RItem) × ℕ) (i : ℕ) : List RItem :=
  if i = k then (r.passE₁ k f k).take (r.passNR k) ++ r.passMoved k ++ [r.passFar k] ++
    (if r.passFresh k then (r.passE₁ k f k).drop (r.passNR k) else ((r.passE₁ k f k).drop (r.passNR k)).tail)
  else r.passE₁ k f i

section Steps

variable (hS : StageInv K letters r) (hs : PassSpot r k)

include hS in
theorem passNR_le {f : List ℕ × List (List RItem) × ℕ} (hff : f ∈ r.faces) (hk : k ∈ f.1) :
    r.passNR k ≤ (faceItems f k).length := (stretch_prefix hS hff hk).length_le

include hS hs in
/-- The entry of `b = k` for an old crossing: the stretch items, the far side, the rest, the near side. -/
theorem passO_bk {κ p : ℕ} {inv : Bool} (hfd : r.passFound k = some (κ, p, inv)) (hbk : r.passB k = k)
    {f : List ℕ × List (List RItem) × ℕ} (hff : f ∈ r.faces) (hk : k ∈ f.1) :
    ∃ l, faceItems f k = (faceItems f k).take (r.passNR k) ++ oldFar κ p :: (l ++ [oldNear κ p]) ∧
      KFree κ ((faceItems f k).take (r.passNR k)) ∧ KFree κ l := by
  obtain ⟨l₂, he, hT, -⟩ := passO_k hS hs hfd hff hk
  obtain ⟨l₁, hb, -⟩ := passO_b hS hs hfd hff (by rw [hbk]; exact hk)
  rw [hbk] at hb
  have hne : l₂ ≠ [] := by
    intro h; rw [h] at he
    have := he.symm.trans hb
    have hl := congrArg List.getLast? this
    simp [oldFar, oldNear] at hl
  have hl₂ : l₂ = l₂.dropLast ++ [oldNear κ p] := by
    have := congrArg List.getLast? (he.symm.trans hb)
    rw [List.getLast?_append, List.getLast?_cons, List.getLast?_append] at this
    simp only [List.getLast?_singleton, Option.some_or] at this
    obtain ⟨x, hx⟩ := List.getLast?_isSome.mpr hne |> Option.isSome_iff_exists.mp
    rw [hx] at this
    simp only [Option.getD_some, Option.some_or, Option.some.injEq] at this
    rw [← this]
    exact (List.dropLast_append_getLast? x hx).symm
  refine ⟨l₂.dropLast, by rw [← hl₂]; exact he, hT, fun it hit ⟨hκ, hsome⟩ => ?_⟩
  have hit' : it ∈ faceItems f k := by
    rw [he]
    exact List.mem_append_right _ (List.mem_cons_of_mem _ (by rw [hl₂]; exact List.mem_append_left _ hit))
  have hnd := entry_nodup hS hff hk
  rw [he, hl₂] at hnd
  simp only [List.map_append, List.map_cons, List.map_nil] at hnd
  rcases kside_cases hS hs hfd hff hk hit' hκ hsome with ⟨-, hs'⟩ | ⟨-, hs'⟩
  · rw [List.nodup_append] at hnd
    have h2 := hnd.2.1
    rw [List.nodup_cons, List.nodup_append] at h2
    exact h2.2.2.2 _ (List.mem_map_of_mem hit) _ (List.mem_singleton_self _)
      (by simp [RItem.pair, oldNear, hκ, hs'])
  · rw [List.nodup_append] at hnd
    have h2 := hnd.2.1
    rw [List.nodup_cons] at h2
    exact h2.1 (by
      have : it.pair = (oldFar κ p).pair := by simp [RItem.pair, oldFar, hκ, hs']
      rw [← this]
      simp only [List.mem_append, List.mem_map, List.mem_singleton]
      exact Or.inl ⟨it, hit, rfl⟩)

include hS hs in
/-- **The entries after the pass are the entries after the two steps.** -/
theorem passE_eq_passE₂ {f : List ℕ × List (List RItem) × ℕ} (hff : f ∈ r.faces) {i : ℕ} (hi : i ∈ f.1) :
    r.passE k f i = r.passE₂ k f i := by
  have hab := passA_ne_b hS hs
  have hak := hs.a_ne
  obtain ⟨-, -, -, -, -, -, -, hfr, hkey, -⟩ := passWs_facts hS hs
  unfold Record.passE₂ Record.passE₁
  cases hf : r.passFresh k
  · -- an old crossing
    rw [hfr] at hf
    obtain ⟨κ, p, inv, hfd⟩ : ∃ κ p inv, r.passFound k = some (κ, p, inv) := by
      rcases h : r.passFound k with _ | ⟨κ, p, inv⟩
      · rw [h] at hf; simp at hf
      · exact ⟨κ, p, inv, rfl⟩
    have hκ := hkey κ p inv hfd
    have hrel : ∀ l : List RItem, KFree κ l → l.map (passRel (r.passKey k) (r.passNode k)) = l := fun l hl => by
      rw [hκ]; exact map_passRel_of_kfree hl
    have hfar : passRel (r.passKey k) (r.passNode k) (oldFar κ p) = r.passFar k := by
      simp [passRel, oldFar, Record.passFar, hκ]
    have hnear : passRel (r.passKey k) (r.passNode k) (oldNear κ p) = r.passNear k := by
      simp [passRel, oldNear, Record.passNear, hκ]
    have hfr' : r.passFresh k = false := by rw [hfr]; simp [hfd]
    by_cases hik : i = k
    · subst i
      simp only [ite_true, if_neg (Ne.symm hak)]
      rw [passE_k f (Ne.symm hak)]
      simp only [hfr', Bool.false_eq_true, ite_false, false_and, List.append_nil]
      have hlen : ((faceItems f k).take (r.passNR k)).length = r.passNR k := by
        rw [List.length_take]; exact Nat.min_eq_left (passNR_le hS hff hi)
      by_cases hbk : r.passB k = k
      · obtain ⟨l, he, hT, hl⟩ := passO_bk hS hs hfd hbk hff hi
        simp only [if_pos hbk.symm, Bool.false_eq_true, ite_false]
        generalize (faceItems f k).take (r.passNR k) = T at he hT hlen
        unfold Record.passO
        rw [he]
        simp only [List.map_append, List.map_cons, List.map_nil, hrel _ hT, hrel _ hl, hfar, hnear,
          dropLast_mid, List.take_left' hlen, List.drop_left' hlen, List.tail_cons, List.append_assoc,
          List.cons_append, List.nil_append]
      · obtain ⟨l, he, hT, hl⟩ := passO_k hS hs hfd hff hi
        have hl' := hl hbk
        simp only [if_neg (Ne.symm hbk)]
        generalize (faceItems f k).take (r.passNR k) = T at he hT hlen
        unfold Record.passO
        rw [he]
        simp only [List.map_append, List.map_cons, hrel _ hT, hrel _ hl', hfar, List.take_left' hlen,
          List.drop_left' hlen, List.tail_cons, List.append_assoc, List.cons_append, List.nil_append]
    · simp only [hik, ite_false]
      by_cases hia : i = r.passA k
      · subst i
        simp only [ite_true]
        rw [passE_a f hak hab]
        unfold Record.passO
        rw [hrel _ (passO_eq_of_ne hS hs hfd hff hi hab hak)]
      · simp only [hia, ite_false]
        by_cases hib : i = r.passB k
        · subst i
          simp only [ite_true, hfr', Bool.false_eq_true, ite_false]
          rw [passE_b f hik hia]
          simp only [hfr', Bool.false_eq_true, ite_false, List.append_nil]
          obtain ⟨l, he, hl⟩ := passO_b hS hs hfd hff hi
          unfold Record.passO
          rw [he, List.map_append, hrel _ (hl hik), List.map_singleton, hnear, List.dropLast_concat]
        · simp only [hib, ite_false]
          rw [passE_other f hik hia hib]
          unfold Record.passO
          exact hrel _ (passO_eq_of_ne hS hs hfd hff hi hib hik)
  · -- a new crossing
    have hfree : ∀ j ∈ f.1, (faceItems f j).map (passRel (r.passKey k) (r.passNode k)) = faceItems f j :=
      fun j hj => map_passRel_of_kfree (passO_fresh hS hs hf hff hj)
    by_cases hik : i = k
    · subst i
      simp only [ite_true, if_neg (Ne.symm hak)]
      rw [passE_k f (Ne.symm hak)]
      unfold Record.passO
      rw [hfree k hi]
      simp only [hf, ite_true, true_and]
      by_cases hbk : k = r.passB k
      · simp only [hbk.symm, if_pos hbk, ite_true]
        have hle := passNR_le hS hff hi
        rw [List.take_append_of_le_length hle, List.drop_append_of_le_length hle]
        simp
      · simp only [if_neg hbk, List.append_nil]
    · simp only [hik, ite_false]
      by_cases hia : i = r.passA k
      · subst i
        simp only [ite_true]
        rw [passE_a f hak hab]
        unfold Record.passO
        rw [hfree _ hi]
      · simp only [hia, ite_false]
        by_cases hib : i = r.passB k
        · subst i
          simp only [ite_true, hf]
          rw [passE_b f hik hia]
          unfold Record.passO
          rw [hfree _ hi]
          simp [hf]
        · simp only [hib, ite_false]
          rw [passE_other f hik hia hib]
          unfold Record.passO
          exact hfree _ hi

end Steps

end SymPlGH.Paper.Section14Record
