module

public import SymPlGH.Paper.Section14RecordMoveClearVertexInvBridge
public import SymPlGH.Paper.Section14RecordMoveClearVertexInvClear
public import SymPlGH.Paper.Section14RecordNormSpec
public import SymPlGH.Paper.Section14RecordMoveClearVertexShape

/-!
# The trees after the clearing of a vertex (proof of Lemma 14.23, `Trees`)

The tree of the vertex of `x` is re-rooted at `x` (`Record.cvTree`) and cleared from the state `Record.cvState`
(the program, and the keys from `2b` on, `b` above every key of the record). After the clearing the trees of the
record are the other trees, the equality tensor over the chains with corner leaves, and the leading chains (the
grafts) at the end of the stretch on the edge of `x` (`clearBase_rtrees_perm`). Hence the keys stay distinct
(`clearBase_keysNodup`), the trees refer to the program and fit (`clearBase_treesBelow`, `clearBase_fit`), and a
fresh key is read through the passage (`clearBase_invOf_fresh`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open scoped List

/-- The tree of the vertex of `x` re-rooted at `x`. -/
def Record.cvTree (r : Record) (x : ℕ) : RTree := Section14Record.rerootAt r.graph r.freshKey x (r.hubRoot x) (r.hubTree x)

/-- The state from which the clearing starts: the program, and the keys from `2b` on. -/
def Record.cvState (r : Record) : BState := (r.program, r.freshKey + r.freshKey)

/-- The other trees of a record: those of the other vertices, and the hanging trees. -/
def Record.otherTrees (r : Record) (x : ℕ) : List RTree :=
  (r.vertexTrees.eraseIdx (r.hubIndex x)).map Prod.snd ++ r.stretches.flatMap fun s => s.2.map Prod.snd

/-! ## The data of the clearing -/

theorem Record.hubRec_eq {r : Record} {x : ℕ} (h : r.hubIndex x < r.vertexTrees.length) :
    r.hubRec x = r.vertexTrees[r.hubIndex x] := by
  simp [Record.hubRec, List.getElem?_eq_getElem h]

theorem Record.clearData_eq {r : Record} {x : ℕ} (h : r.hubIndex x < r.vertexTrees.length) :
    r.clearData x = some (r.hubRoot x, ((r.cvTree x).bare none r.cvState).1, (r.cvTree x).bareGaps none r.cvState,
      ((r.cvTree x).bare none r.cvState).2.1) := by
  unfold Record.clearData Record.cvTree Record.cvState Record.hubRoot Record.hubTree
  rw [dif_pos h, Record.hubRec_eq h]

theorem Record.clearData_parts {r : Record} {x ρ : ℕ} {ch : List RTree} {gp : List (Option ℕ)} {ws : WordProgram}
    (h : r.hubIndex x < r.vertexTrees.length) (hd : r.clearData x = some (ρ, ch, gp, ws)) :
    ρ = r.hubRoot x ∧ ch = ((r.cvTree x).bare none r.cvState).1 ∧ gp = (r.cvTree x).bareGaps none r.cvState ∧
      ws = ((r.cvTree x).bare none r.cvState).2.1 := by
  rw [Record.clearData_eq h] at hd
  simp only [Option.some.injEq, Prod.mk.injEq] at hd
  obtain ⟨a, b, c, d⟩ := hd
  exact ⟨a.symm, b.symm, c.symm, d.symm⟩

/-! ## Keys below the fresh key -/

theorem cvLe_foldr_max : ∀ (l : List ℕ), ∀ a ∈ l, a ≤ l.foldr max 0
  | [], _, h => absurd h (by simp)
  | b :: l, a, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact le_trans (cvLe_foldr_max l a h) (le_max_right _ _)

theorem Record.key_lt_freshKey {r : Record} {T : RTree} (hT : T ∈ r.rtrees) {κ : ℕ} (hκ : κ ∈ T.keys) :
    κ < r.freshKey := by
  unfold Record.freshKey
  have : κ ∈ (r.trees.flatMap RTree.keys) ++ r.allItems.map RItem.key :=
    List.mem_append_left _ (List.mem_flatMap.mpr ⟨T, hT, hκ⟩)
  have := cvLe_foldr_max _ κ this
  omega

theorem Record.itemKey_lt_freshKey {r : Record} {it : RItem} (hit : it ∈ r.allItems) : it.key < r.freshKey := by
  unfold Record.freshKey
  have : it.key ∈ (r.trees.flatMap RTree.keys) ++ r.allItems.map RItem.key :=
    List.mem_append_right _ (List.mem_map_of_mem hit)
  have := cvLe_foldr_max _ it.key this
  omega

/-! ## Lists of trees -/

theorem perm_map_snd_eraseIdx {α : Type} (l : List (ℕ × α)) {i : ℕ} (hi : i < l.length) :
    l.map Prod.snd ~ (l[i]).2 :: (l.eraseIdx i).map Prod.snd := by
  have hsplit : l = l.take i ++ l[i] :: l.drop (i + 1) := by
    rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
  rw [List.eraseIdx_eq_take_drop_succ]
  conv_lhs => rw [hsplit]
  simp only [List.map_append, List.map_cons]
  exact List.perm_middle

theorem perm_map_snd_set {α : Type} (l : List (ℕ × α)) {i : ℕ} (hi : i < l.length) (a : ℕ × α) :
    (l.set i a).map Prod.snd ~ a.2 :: (l.eraseIdx i).map Prod.snd := by
  rw [List.set_eq_take_append_cons_drop, if_pos hi, List.eraseIdx_eq_take_drop_succ]
  simp only [List.map_append, List.map_cons]
  exact List.perm_middle

theorem appendStretch_perm (ss : List (ℕ × List (Bool × RTree))) (d : ℕ) (more : List (Bool × RTree)) :
    (appendStretch ss d more).flatMap (fun s => s.2.map Prod.snd) ~
      ss.flatMap (fun s => s.2.map Prod.snd) ++ more.map Prod.snd := by
  unfold appendStretch
  split_ifs with h₁ h₂
  · set k := ss.findIdx fun s => s.1 == d
    rw [List.modify_eq_take_cons_drop h₁]
    have hsplit : ss = ss.take k ++ ss[k] :: ss.drop (k + 1) := by
      rw [← List.drop_eq_getElem_cons h₁, List.take_append_drop]
    conv_rhs => rw [hsplit]
    simp only [List.flatMap_append, List.flatMap_cons, List.map_append, List.append_assoc]
    refine List.Perm.append_left _ ?_
    exact List.Perm.append_left _ List.perm_append_comm
  · subst h₂; simp
  · simp

/-! ## Collapsed chains -/

theorem RTree.keys_collapse : ∀ L : List RTree, (RTree.collapse L).keys = L.flatMap RTree.keys
  | [] => rfl
  | [t] => by simp [RTree.collapse]
  | t :: u :: ts => by simp [RTree.collapse, RTree.keys, RForest.keys_ofTrees]

theorem RForest.cvNodesBelow_ofTrees {b : ℕ} : ∀ L : List RTree, (∀ t ∈ L, t.NodesBelow b) →
    (RForest.ofTrees L).NodesBelow b
  | [], _ => trivial
  | t :: L, h => ⟨h t List.mem_cons_self, RForest.cvNodesBelow_ofTrees L fun u hu => h u (List.mem_cons_of_mem _ hu)⟩

theorem RTree.nodesBelow_collapse {b : ℕ} : ∀ L : List RTree, (∀ t ∈ L, t.NodesBelow b) →
    (RTree.collapse L).NodesBelow b
  | [], _ => trivial
  | [t], h => h t List.mem_cons_self
  | t :: u :: ts, h => RForest.cvNodesBelow_ofTrees _ h

theorem RForest.cvFit_ofTrees {ws : WordProgram} : ∀ L : List RTree, (∀ t ∈ L, t.ReadoutsFit ws) →
    RTree.ReadoutsFit ws (.equality (RForest.ofTrees L))
  | [], _ => trivial
  | t :: L, h => ⟨h t List.mem_cons_self, RForest.cvFit_ofTrees L fun u hu => h u (List.mem_cons_of_mem _ hu)⟩

theorem RTree.fit_collapse {ws : WordProgram} : ∀ L : List RTree, (∀ t ∈ L, t.ReadoutsFit ws) →
    (RTree.collapse L).ReadoutsFit ws
  | [], _ => trivial
  | [t], h => h t List.mem_cons_self
  | t :: u :: ts, h => RForest.cvFit_ofTrees _ h

theorem RForest.invOf_ofTrees {κ : ℕ} : ∀ L : List RTree, (∀ t ∈ L, ∀ v, t.invOf κ = some v → v = false) →
    ∀ v, (RForest.ofTrees L).invOf κ = some v → v = false
  | [], _, v, h => by simp [RForest.ofTrees, RForest.invOf] at h
  | t :: L, hL, v, h => by
    simp only [RForest.ofTrees, RForest.invOf] at h
    cases ht : t.invOf κ with
    | some w =>
      rw [ht] at h
      simp only [Option.orElse_some, Option.some.injEq] at h
      subst h
      exact hL t List.mem_cons_self _ ht
    | none =>
      rw [ht] at h
      exact RForest.invOf_ofTrees L (fun u hu => hL u (List.mem_cons_of_mem _ hu)) v h

theorem RTree.invOf_collapse {κ : ℕ} : ∀ L : List RTree, (∀ t ∈ L, ∀ v, t.invOf κ = some v → v = false) →
    ∀ v, (RTree.collapse L).invOf κ = some v → v = false
  | [], _, v, h => by simp [RTree.collapse, RTree.invOf, RForest.invOf] at h
  | [t], hL, v, h => hL t List.mem_cons_self v h
  | t :: u :: ts, hL, v, h => RForest.invOf_ofTrees _ hL v h

theorem CvChainShape.invOf {lo : ℕ} : ∀ {c : RTree}, CvChainShape lo c → ∀ κ v, c.invOf κ = some v → v = false ∧ lo ≤ κ
  | .equality .nil, _, κ, v, h => by simp [RTree.invOf, RForest.invOf] at h
  | .equality (.cons _ _), hc, _, _, _ => absurd hc (by simp [CvChainShape])
  | .readout _ _ _ _, _, _, _, h => by simp [RTree.invOf] at h
  | .corner _, _, _, _, h => by simp [RTree.invOf] at h
  | .crossing k p inv L, ⟨hinv, hlo, hL⟩, κ, v, h => by
    simp only [RTree.invOf] at h
    split at h
    · next e => cases h; exact ⟨hinv, e ▸ hlo⟩
    · rcases hL with rfl | ⟨c, rfl⟩ <;> simp [RTree.invOf, RForest.invOf] at h

/-! ## The trees after the clearing -/

/-- **The trees after the clearing**: the other trees, the equality tensor over the chains after the grafts, and the
grafts. -/
theorem clearBase_rtrees_perm {r : Record} {x : ℕ} {ch : List RTree} {gp : List (Option ℕ)} {ws : WordProgram}
    (hi : r.hubIndex x < r.vertexTrees.length) :
    (r.clearBase x ch gp ws).rtrees ~
      r.otherTrees x ++ RTree.collapse (ch.dropWhile fun t => t.cornerNames.isEmpty) ::
        ch.takeWhile fun t => t.cornerNames.isEmpty := by
  unfold Record.rtrees Record.otherTrees Record.clearBase
  simp only
  have h₁ := perm_map_snd_set r.vertexTrees hi (x, RTree.collapse (ch.dropWhile fun t => t.cornerNames.isEmpty))
  have h₂ := appendStretch_perm r.stretches (r.graph.R x)
    ((ch.takeWhile fun t => t.cornerNames.isEmpty).map fun g => (r.graph.shore.getD x false, g))
  have e : (((ch.takeWhile fun t => t.cornerNames.isEmpty).map fun g => (r.graph.shore.getD x false, g)).map
      Prod.snd) = ch.takeWhile fun t => t.cornerNames.isEmpty := by simp [Function.comp_def]
  rw [e] at h₂
  refine (h₁.append h₂).trans ?_
  rw [List.cons_append]
  refine List.Perm.trans ?_ List.perm_middle.symm
  simp [List.append_assoc]

theorem rtrees_perm_hub {r : Record} {x : ℕ} (hi : r.hubIndex x < r.vertexTrees.length) :
    r.rtrees ~ r.hubTree x :: r.otherTrees x := by
  unfold Record.rtrees Record.otherTrees
  have := perm_map_snd_eraseIdx r.vertexTrees hi
  rw [show (r.vertexTrees[r.hubIndex x]).2 = r.hubTree x by
    simp [Record.hubTree, Record.hubRec_eq hi]] at this
  exact this.append_right _

/-! ## The keys of a re-rooted tree -/

/-- The key of the original crossing of a key after re-rooting below `b`. -/
def keyBase (b κ : ℕ) : ℕ := if κ < b then κ else κ - b

theorem map_keyBase_of_lt {b : ℕ} {l : List ℕ} (h : ∀ κ ∈ l, κ < b) : l.map (keyBase b) = l := by
  conv_rhs => rw [← List.map_id l]
  exact List.map_congr_left fun κ hκ => by simp [keyBase, h κ hκ]

theorem RForest.cvTrees_keys : ∀ cs : RForest, cs.trees.flatMap RTree.keys = cs.keys
  | .nil => rfl
  | .cons t rest => by simp [RForest.trees, RForest.keys, RForest.cvTrees_keys rest]

theorem cvPerm_of_count {l₁ l₂ : List ℕ} (h : ∀ a, l₁.count a = l₂.count a) : l₁ ~ l₂ := List.perm_iff_count.mpr h

mutual
theorem RTree.rerootIn_keys (b k : ℕ) : ∀ (t H : RTree), (∀ κ ∈ t.keys, κ < b) → k ∈ t.cornerNames →
    (t.rerootIn b k H).keys.map (keyBase b) ~ t.keys ++ H.keys.map (keyBase b)
  | .equality cs, H, hk, hc => by
    have := RForest.rerootIn_keys b k cs H [] hk (by simp) hc
    simpa [RTree.rerootIn, RTree.keys] using this
  | .crossing key p inv c, H, hk, hc => by
    have hkey : key < b := hk key (by simp [RTree.keys])
    have ih := RTree.rerootIn_keys b k c (.crossing (b + key) p (!inv) H)
      (fun κ hκ => hk κ (by simp [RTree.keys, hκ])) hc
    simp only [RTree.rerootIn]
    refine ih.trans ?_
    have e : keyBase b (b + key) = key := by simp [keyBase]
    simp only [RTree.keys, List.map_cons, e]
    exact List.perm_middle
  | .readout _ _ _ _, _, _, hc => by simp [RTree.cornerNames] at hc
  | .corner _, H, _, _ => by simp [RTree.rerootIn, RTree.keys]

theorem RForest.rerootIn_keys (b k : ℕ) : ∀ (cs : RForest) (H : RTree) (pre : List RTree),
    (∀ κ ∈ cs.keys, κ < b) → (∀ T ∈ pre, ∀ κ ∈ T.keys, κ < b) → k ∈ cs.cornerNames →
    (RForest.rerootIn b k cs H pre).keys.map (keyBase b) ~ cs.keys ++ H.keys.map (keyBase b) ++ pre.flatMap RTree.keys
  | .nil, _, _, _, _, hc => by simp [RForest.cornerNames] at hc
  | .cons t rest, H, pre, hk, hpre, hc => by
    have hkt : ∀ κ ∈ t.keys, κ < b := fun κ hκ => hk κ (by simp [RForest.keys, hκ])
    have hkr : ∀ κ ∈ rest.keys, κ < b := fun κ hκ => hk κ (by simp [RForest.keys, hκ])
    have hpk : ∀ κ ∈ pre.flatMap RTree.keys, κ < b := fun κ hκ => by
      obtain ⟨T, hT, h⟩ := List.mem_flatMap.mp hκ; exact hpre T hT κ h
    by_cases ht : k ∈ t.cornerNames
    · simp only [RForest.rerootIn, ht, ite_true]
      refine (RTree.rerootIn_keys b k t _ hkt ht).trans ?_
      have e₁ : (RTree.equality (RForest.ofTrees (rest.trees ++ H :: pre.reverse))).keys.map (keyBase b) =
          rest.keys ++ H.keys.map (keyBase b) ++ (pre.reverse.flatMap RTree.keys) := by
        simp only [RTree.keys, RForest.keys_ofTrees, List.flatMap_append, List.flatMap_cons, List.map_append,
          RForest.cvTrees_keys]
        rw [map_keyBase_of_lt hkr, map_keyBase_of_lt (l := List.flatMap RTree.keys pre.reverse)
          (fun κ hκ => hpk κ (by simpa using hκ))]
        simp [List.append_assoc]
      rw [e₁]
      refine cvPerm_of_count fun a => ?_
      simp only [List.count_append, RForest.keys]
      have := (List.perm_iff_count.mp (List.reverse_perm pre |>.flatMap_right RTree.keys)) a
      omega
    · have hr : k ∈ rest.cornerNames := by
        simp only [RForest.cornerNames, List.mem_append] at hc; tauto
      simp only [RForest.rerootIn, ht, ite_false]
      refine (RForest.rerootIn_keys b k rest H (t :: pre) hkr
        (fun T hT => by rcases List.mem_cons.mp hT with rfl | hT; exacts [hkt, hpre T hT]) hr).trans ?_
      refine cvPerm_of_count fun a => ?_
      simp only [List.count_append, RForest.keys, List.flatMap_cons]
      omega
end

/-! ## The keys of the chains -/

mutual
theorem RTree.bare_keys_old (lo : ℕ) : ∀ (t : RTree) (acc : Option ℕ) (s : BState), lo ≤ s.2 →
    ((t.bare acc s).1.flatMap RTree.keys).filter (fun κ => decide (κ < lo)) <+ t.keys
  | .equality .nil, none, s, _ => by simp [RTree.bare, RTree.keys, RForest.keys]
  | .equality .nil, some P, s, h => by
    simp [RTree.bare, RTree.keys, RForest.keys]; omega
  | .equality (.cons t rest), acc, s, h => by
    rw [RTree.bare_equality_cons]; exact RForest.bare_keys_old lo (.cons t rest) acc s h
  | .crossing key p inv c, acc, s, h => by
    rw [RTree.bare_crossing]
    exact (RTree.bare_keys_old lo c _ ((pushNode s.1 acc p inv).2, s.2) h).trans (List.sublist_cons_self _ _)
  | .readout key _ _ _, none, s, _ => by
    simp only [RTree.bare, List.flatMap_cons, List.flatMap_nil, List.append_nil, RTree.keys]
    exact List.filter_sublist
  | .readout _ _ _ _, some P, s, h => by simp [RTree.bare, RTree.keys]; omega
  | .corner _, none, s, _ => by simp [RTree.bare, RTree.keys]
  | .corner _, some P, s, h => by simp [RTree.bare, RTree.keys]; omega

theorem RForest.bare_keys_old (lo : ℕ) : ∀ (cs : RForest) (acc : Option ℕ) (s : BState), lo ≤ s.2 →
    ((cs.bare acc s).1.flatMap RTree.keys).filter (fun κ => decide (κ < lo)) <+ RTree.keys (.equality cs)
  | .nil, _, _, _ => by simp [RForest.bare]
  | .cons t rest, acc, s, h => by
    rw [RForest.bare_cons]
    simp only [List.flatMap_append, List.filter_append, RTree.keys, RForest.keys]
    exact (RTree.bare_keys_old lo t acc s h).append
      (RForest.bare_keys_old lo rest acc _ (le_trans h (RTree.bare_le t acc s)))
end

theorem nodup_of_filter {l : List ℕ} (p : ℕ → Bool) (h₁ : (l.filter p).Nodup) (h₂ : (l.filter (fun a => !p a)).Nodup) :
    l.Nodup := by
  have hp := List.filter_append_perm p l
  refine hp.nodup_iff.mp (List.nodup_append.mpr ⟨h₁, h₂, fun a ha b hb hab => ?_⟩)
  subst hab
  have := (List.mem_filter.mp ha).2
  have := (List.mem_filter.mp hb).2
  simp_all

/-! ## The facts of the clearing -/

section Facts

variable {K : RecordKit} {letters : List ℕ} {r : Record} {x ρ : ℕ} {ch : List RTree} {gp : List (Option ℕ)}
  {ws : WordProgram} (hs : ClearSpot r x)

include hs in
theorem hubTree_mem : r.hubTree x ∈ r.rtrees := by
  unfold Record.rtrees Record.hubTree
  rw [Record.hubRec_eq hs.hub_lt]
  exact List.mem_append_left _ (List.mem_map_of_mem (List.getElem_mem _))

include hs in
theorem hub_keys_facts (hS : StageInv K letters r) :
    (∀ κ ∈ (r.hubTree x).keys, κ < r.freshKey) ∧ (r.hubTree x).NodesBelow r.program.length ∧
      (r.hubTree x).ReadoutsFit r.program ∧ (r.hubTree x).keys.Nodup := by
  have hm := hubTree_mem hs
  exact ⟨fun κ hκ => Record.key_lt_freshKey hm hκ, hS.treesBelow _ hm, hS.fit _ hm,
    (List.nodup_flatMap.mp hS.keysNodup).1 _ hm⟩

include hs in
/-- **The re-rooted tree of the vertex**: its keys below `2b`, distinct, each from a key of the tree; it refers to
the program and fits. -/
theorem cvTree_facts (hS : StageInv K letters r) :
    (∀ κ ∈ (r.cvTree x).keys, κ < r.freshKey + r.freshKey) ∧ (r.cvTree x).NodesBelow r.program.length ∧
      (r.cvTree x).ReadoutsFit r.program ∧ (r.cvTree x).keys.Nodup ∧
      ∀ κ ∈ (r.cvTree x).keys, keyBase r.freshKey κ ∈ (r.hubTree x).keys := by
  obtain ⟨hk, hn, hf, hnd⟩ := hub_keys_facts hs hS
  unfold Record.cvTree rerootAt
  split_ifs with hc
  · obtain ⟨a, b, c⟩ := RTree.rerootIn_facts r.program r.freshKey (r.graph.cname x) (r.hubTree x)
      (.corner (r.graph.cname (r.hubRoot x))) hk hn hf (by simp [RTree.keys]) trivial trivial
    have hp := RTree.rerootIn_keys r.freshKey (r.graph.cname x) (r.hubTree x)
      (.corner (r.graph.cname (r.hubRoot x))) hk hc.2
    simp only [RTree.keys, List.map_nil, List.append_nil] at hp
    refine ⟨a, b, c, List.Nodup.of_map _ (hp.nodup_iff.mpr hnd), fun κ hκ => hp.subset (List.mem_map_of_mem hκ)⟩
  · exact ⟨fun κ hκ => by have := hk κ hκ; omega, hn, hf, hnd, fun κ hκ => by
      simp [keyBase, hk κ hκ, hκ]⟩

include hs in
theorem chains_ext (hS : StageInv K letters r) (hd : r.clearData x = some (ρ, ch, gp, ws)) :
    Backward ws ∧ (∃ more, ws = r.program ++ more) ∧ ∀ c ∈ ch, c.NodesBelow ws.length ∧ c.ReadoutsFit ws := by
  obtain ⟨-, rfl, -, rfl⟩ := Record.clearData_parts hs.hub_lt hd
  obtain ⟨-, hn, hf, -⟩ := cvTree_facts hs hS
  obtain ⟨h₁, h₂, h₃⟩ := RTree.bare_ext (r.cvTree x) none r.cvState hS.backward hn (fun P h => by cases h)
  exact ⟨h₁, h₂, fun c hc => ⟨(h₃ c hc).1, (h₃ c hc).2 hf⟩⟩

include hs in
theorem chains_keys (hS : StageInv K letters r) (hd : r.clearData x = some (ρ, ch, gp, ws)) :
    (ch.flatMap RTree.keys).Nodup ∧
      (∀ κ ∈ ch.flatMap RTree.keys, κ < r.freshKey + r.freshKey → κ ∈ (r.cvTree x).keys) ∧
      ∀ c ∈ ch, CvChainShape (r.freshKey + r.freshKey) c := by
  obtain ⟨-, rfl, -, rfl⟩ := Record.clearData_parts hs.hub_lt hd
  obtain ⟨hk, -, -, hnd, -⟩ := cvTree_facts hs hS
  have hold := RTree.bare_keys_old (r.freshKey + r.freshKey) (r.cvTree x) none r.cvState le_rfl
  have hfr := (RTree.bare_keys (r.freshKey + r.freshKey) (r.cvTree x) none r.cvState hk le_rfl).2.1
  refine ⟨nodup_of_filter (fun κ => decide (κ < r.freshKey + r.freshKey)) (hold.nodup hnd) ?_, fun κ hκ hlt => ?_,
    fun c hc => RTree.bare_shape _ none r.cvState c hc⟩
  · have e : (((r.cvTree x).bare none r.cvState).1.flatMap RTree.keys).filter
        (fun κ => !decide (κ < r.freshKey + r.freshKey)) = freshKeys (r.freshKey + r.freshKey)
          ((r.cvTree x).bare none r.cvState).1 := by
      unfold freshKeys
      rw [List.filter_flatMap]
      congr 1; funext c; congr 1; funext κ
      by_cases h : κ < r.freshKey + r.freshKey <;> simp [h] <;> omega
    rw [e]; exact hfr
  · exact hold.subset (List.mem_filter.mpr ⟨hκ, by simpa using hlt⟩)

include hs in
/-- **The keys stay distinct after the clearing.** -/
theorem clearBase_keysNodup (hS : StageInv K letters r) (hd : r.clearData x = some (ρ, ch, gp, ws)) :
    ((r.clearBase x ch gp ws).rtrees.flatMap RTree.keys).Nodup := by
  obtain ⟨hcn, hcb, -⟩ := chains_keys hs hS hd
  obtain ⟨-, -, -, -, hbase⟩ := cvTree_facts hs hS
  have hp := ((clearBase_rtrees_perm (ch := ch) (gp := gp) (ws := ws) hs.hub_lt).flatMap_right RTree.keys)
  refine hp.nodup_iff.mpr ?_
  have hr := ((rtrees_perm_hub hs.hub_lt).flatMap_right RTree.keys).nodup_iff.mp hS.keysNodup
  rw [List.flatMap_cons, List.nodup_append] at hr
  obtain ⟨-, hon, hdis⟩ := hr
  have hsplit : (RTree.collapse (ch.dropWhile fun t => t.cornerNames.isEmpty) ::
      ch.takeWhile fun t => t.cornerNames.isEmpty).flatMap RTree.keys ~ ch.flatMap RTree.keys := by
    rw [List.flatMap_cons, RTree.keys_collapse]
    refine List.perm_append_comm.trans ?_
    rw [← List.flatMap_append, List.takeWhile_append_dropWhile]
  rw [List.flatMap_append]
  refine List.nodup_append.mpr ⟨hon, hsplit.nodup_iff.mpr hcn, fun a ha b hb hab => ?_⟩
  subst hab
  have hb' := hsplit.subset hb
  obtain ⟨T, hT, haT⟩ := List.mem_flatMap.mp ha
  have hTr : T ∈ r.rtrees := (rtrees_perm_hub hs.hub_lt).symm.subset (List.mem_cons_of_mem _ hT)
  have hab := Record.key_lt_freshKey hTr haT
  have hc := hcb a hb' (by omega)
  have := hbase a hc
  simp only [keyBase, hab, ite_true] at this
  exact hdis _ this _ ha rfl

end Facts

theorem cv_chains_ok (c : DartCode) (b x ρ : ℕ) {t : RTree} (ht : t.VertexNormal) (s : BState) :
    ∀ u ∈ ((rerootAt c b x ρ t).bare none s).1.dropWhile (fun u => u.cornerNames.isEmpty),
      0 < u.leaves ∧ u.NotEquality := by
  rcases ht with ht | rfl
  · intro u hu
    have he : (rerootAt c b x ρ t).emptyEqs = 0 := by
      rw [(rerootAt_counts c b x ρ t).2.2.2]; exact ht.emptyEqs
    exact RTree.bare_leaves_pos _ none s he u ((List.dropWhile_sublist _).subset hu)
  · have e : rerootAt c b x ρ (.equality .nil) = .equality .nil := by
      unfold rerootAt
      rw [if_neg (by simp [RTree.cornerNames, RForest.cornerNames])]
    rw [e]
    have hc : (RTree.equality .nil).cornerNames = [] := rfl
    intro u hu
    simp [RTree.bare, List.dropWhile, hc] at hu

section Facts2

variable {K : RecordKit} {letters : List ℕ} {r : Record} {x ρ : ℕ} {ch : List RTree} {gp : List (Option ℕ)}
  {ws : WordProgram} (hs : ClearSpot r x) (hS : StageInv K letters r) (hd : r.clearData x = some (ρ, ch, gp, ws))

theorem mem_otherTrees {r : Record} {x : ℕ} (hi : r.hubIndex x < r.vertexTrees.length) {T : RTree}
    (hT : T ∈ r.otherTrees x) : T ∈ r.rtrees :=
  (rtrees_perm_hub hi).symm.subset (List.mem_cons_of_mem _ hT)

theorem mem_clearBase_rtrees {r : Record} {x : ℕ} {ch : List RTree} {gp : List (Option ℕ)} {ws : WordProgram}
    (hi : r.hubIndex x < r.vertexTrees.length) {T : RTree} (hT : T ∈ (r.clearBase x ch gp ws).rtrees) :
    T ∈ r.otherTrees x ∨ T = RTree.collapse (ch.dropWhile fun t => t.cornerNames.isEmpty) ∨ T ∈ ch := by
  have := (clearBase_rtrees_perm (gp := gp) (ws := ws) hi).subset hT
  simp only [List.mem_append, List.mem_cons] at this
  rcases this with h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ((List.takeWhile_sublist _).subset h))

include hs hS hd in
/-- **The trees after the clearing refer to the program and fit.** -/
theorem clearBase_trees_ok : ∀ T ∈ (r.clearBase x ch gp ws).rtrees, T.NodesBelow ws.length ∧ T.ReadoutsFit ws := by
  obtain ⟨hB, ⟨more, hm⟩, hc⟩ := chains_ext hs hS hd
  intro T hT
  rcases mem_clearBase_rtrees hs.hub_lt hT with h | rfl | h
  · have hTr := mem_otherTrees hs.hub_lt h
    have hn := hS.treesBelow T hTr
    refine ⟨RTree.nodesBelow_mono (by rw [hm]; simp) T hn, ?_⟩
    rw [hm]; exact RTree.readoutsFit_append _ more hS.backward T hn (hS.fit T hTr)
  · exact ⟨RTree.nodesBelow_collapse _ fun c hc' => (hc c ((List.dropWhile_sublist _).subset hc')).1,
      RTree.fit_collapse _ fun c hc' => (hc c ((List.dropWhile_sublist _).subset hc')).2⟩
  · exact hc T h

include hs hS hd in
/-- **A fresh key is read through the passage after the clearing.** -/
theorem clearBase_invOf_fresh : ∀ T ∈ (r.clearBase x ch gp ws).rtrees, ∀ κ, r.freshKey + r.freshKey ≤ κ →
    ∀ v, T.invOf κ = some v → v = false := by
  obtain ⟨-, -, hsh⟩ := chains_keys hs hS hd
  intro T hT κ hκ v hv
  rcases mem_clearBase_rtrees hs.hub_lt hT with h | rfl | h
  · have := Record.key_lt_freshKey (mem_otherTrees hs.hub_lt h) (RTree.invOf_mem_keys T hv)
    omega
  · exact RTree.invOf_collapse _ (fun c hc' w hw => ((hsh c ((List.dropWhile_sublist _).subset hc')).invOf κ w hw).1)
      v hv
  · exact ((hsh T h).invOf κ v hv).1

include hs hS hd in
/-- **The tree of the vertex after the clearing has a leaf, or is the empty equality tensor.** -/
theorem clearBase_vertexLeaves : ∀ v ∈ (r.clearBase x ch gp ws).vertexTrees, 0 < v.2.leaves ∨ v.2 = .equality .nil := by
  intro v hv
  simp only [Record.clearBase] at hv
  rcases List.mem_or_eq_of_mem_set hv with hv | rfl
  · exact hS.vertexLeaves v hv
  · obtain ⟨-, rfl, -, -⟩ := Record.clearData_parts hs.hub_lt hd
    have hok := cv_chains_ok r.graph r.freshKey x (r.hubRoot x) hs.hubNormal r.cvState
    simp only
    generalize hL : (((r.cvTree x).bare none r.cvState).1.dropWhile fun t => t.cornerNames.isEmpty) = L at hok ⊢
    unfold Record.cvTree at hL
    rw [hL] at hok
    rcases L with _ | ⟨c, L⟩
    · exact .inr rfl
    · left
      have h₁ := (hok c List.mem_cons_self).1
      rcases L with _ | ⟨u, L⟩
      · simpa [RTree.collapse] using h₁
      · simp only [RTree.collapse, RTree.leaves]
        rw [show (RForest.ofTrees (c :: u :: L)).leaves = c.leaves + (RForest.ofTrees (u :: L)).leaves from rfl]
        omega

include hs hS in
/-- **The stretches after the clearing**: keyed by distinct darts of the code, on edges of shaded faces. -/
theorem clearBase_stretches (more : List (Bool × RTree)) :
    ((appendStretch r.stretches (r.graph.R x) more).map Prod.fst).Nodup ∧
      (∀ s ∈ appendStretch r.stretches (r.graph.R x) more, s.1 < r.graph.count) ∧
      ∀ s ∈ appendStretch r.stretches (r.graph.R x) more, r.graph.shaded.getD s.1 false = true := by
  have hRx := (hs.R_inv x hs.x_lt).1
  unfold appendStretch
  split_ifs with h₁ h₂
  · have hm : (r.stretches.modify (r.stretches.findIdx fun s => s.1 == r.graph.R x) fun s => (s.1, s.2 ++ more)).map
        Prod.fst = r.stretches.map Prod.fst := by
      refine List.ext_getElem (by simp) fun k _ _ => ?_
      simp only [List.getElem_map, List.getElem_modify]
      split <;> rfl
    have hmem : ∀ s ∈ r.stretches.modify (r.stretches.findIdx fun s => s.1 == r.graph.R x)
        (fun s => (s.1, s.2 ++ more)), ∃ s₀ ∈ r.stretches, s₀.1 = s.1 := by
      intro s hs'
      have : s.1 ∈ r.stretches.map Prod.fst := by rw [← hm]; exact List.mem_map_of_mem hs'
      obtain ⟨s₀, h₀, e⟩ := List.mem_map.mp this
      exact ⟨s₀, h₀, e⟩
    refine ⟨by rw [hm]; exact hS.stretchesKeyed.1, fun s hs' => ?_, fun s hs' => ?_⟩
    · obtain ⟨s₀, h₀, e⟩ := hmem s hs'; rw [← e]; exact hS.stretchesKeyed.2 s₀ h₀
    · obtain ⟨s₀, h₀, e⟩ := hmem s hs'; rw [← e]; exact hS.stretchesShaded s₀ h₀
  · exact ⟨hS.stretchesKeyed.1, hS.stretchesKeyed.2, hS.stretchesShaded⟩
  · have hnot : r.graph.R x ∉ r.stretches.map Prod.fst := by
      intro hm
      obtain ⟨s, hs', e⟩ := List.mem_map.mp hm
      apply h₁
      exact List.findIdx_lt_length_of_exists ⟨s, hs', by simp [e]⟩
    refine ⟨?_, fun s hs' => ?_, fun s hs' => ?_⟩
    · rw [List.map_append]
      exact List.nodup_append.mpr ⟨hS.stretchesKeyed.1, by simp, fun a ha b hb hab => by
        simp at hb; subst hb; subst hab; exact hnot ha⟩
    · rcases List.mem_append.mp hs' with h | h
      · exact hS.stretchesKeyed.2 s h
      · simp at h; subst h; exact hRx
    · rcases List.mem_append.mp hs' with h | h
      · exact hS.stretchesShaded s h
      · simp at h; subst h; exact hs.shaded_Rx

end Facts2

end SymPlGH.Paper.Section14Record
