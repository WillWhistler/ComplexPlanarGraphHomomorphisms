module

public import SymPlGH.Paper.Section14RecordProgramOpsTreeLists
public import SymPlGH.Paper.Section14RecordMoveWBReroot

/-!
# Re-rooting a tree as a fold (proof of Lemma 14.23)

Re-rooting a tree at the corner leaf `k` (`RTree.rerootIn b k t H`) writes the tokens of the attached tree `H` once:
`(t.rerootIn b k H).code = P ++ H.code ++ S` for two lists `P`, `S` of `t` alone. They are computed bottom up
with the tokens `a` of the tree and whether its corner leaves include `k` (`rrTree_spec`):

* a leaf: its tokens, `k` among them for a corner leaf `k`, and two empty lists;
* a crossing over a child `(a, h, P, S)`: the crossing put before `a`, and the crossing under the key `b + key`
  with the inverse passage after `P`;
* an equality tensor with `n` further legs, tokens `E = [0, n]`: at the first leg `(a_v, h, P_v, S_v)` with `k`
  among its corner leaves, `P_v ++ E ++` the tokens of the later legs, and the tokens of the earlier legs `++ S_v`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured

/-- A value of the re-rooting fold: the tokens, whether `k` is a corner leaf, the tokens before and after `H`. -/
abbrev RrV := List ℕ × Bool × List ℕ × List ℕ

/-- The rule at an equality tensor: at the first leg with `k` among its corner leaves. -/
def rrEqF (vs : List RrV) (b k : ℕ) : RrV :=
  let j := vs.findIdx fun v => v.2.1
  let E := [0, vs.length]
  let raw := E ++ (vs.map Prod.fst).flatten
  if j < vs.length then
    (raw, true, ((vs.getD j ([], false, [], [])).2.2.1 ++ E ++ ((vs.drop (j + 1)).map Prod.fst).flatten),
      ((vs.take j).map Prod.fst).flatten ++ (vs.getD j ([], false, [], [])).2.2.2)
  else (raw, false, [], [])

/-- The rule at a crossing. -/
def rrCrossF (key p : ℕ) (inv : Bool) (v : RrV) (b : ℕ) : RrV :=
  ([1, key, p, inv.toNat] ++ v.1, v.2.1, v.2.2.1 ++ [1, b + key, p, (!inv).toNat], v.2.2.2)

mutual
/-- **The re-rooting fold of a tree.** -/
def rrTree (b k : ℕ) : RTree → RrV
  | .equality cs => rrEqF (rrForest b k cs) b k
  | .crossing key p inv c => rrCrossF key p inv (rrTree b k c) b
  | .readout key m p d => ([2, key, m, p, d], false, [], [])
  | .corner c => ([3, c], decide (c = k), [], [])

/-- The re-rooting folds of the trees of a forest. -/
def rrForest (b k : ℕ) : RForest → List RrV
  | .nil => []
  | .cons t rest => rrTree b k t :: rrForest b k rest
end

theorem rrForest_eq (b k : ℕ) : ∀ cs : RForest, rrForest b k cs = cs.trees.map (rrTree b k)
  | .nil => rfl
  | .cons t rest => by simp [rrForest, RForest.trees, rrForest_eq b k rest]

/-- Re-rooting at a list of further legs: at the first one with `k` among its corner leaves. -/
theorem forest_rerootIn_ofTrees (b k : ℕ) (H : RTree) : ∀ (ts : List RTree) (pre : List RTree),
    RForest.rerootIn b k (RForest.ofTrees ts) H pre =
      if ts.findIdx (fun t => decide (k ∈ t.cornerNames)) < ts.length then
        (ts.getD (ts.findIdx fun t => decide (k ∈ t.cornerNames)) (.corner 0)).rerootIn b k
          (.equality (RForest.ofTrees (ts.drop (ts.findIdx (fun t => decide (k ∈ t.cornerNames)) + 1) ++
            H :: (pre.reverse ++ ts.take (ts.findIdx fun t => decide (k ∈ t.cornerNames))))))
      else H
  | [], pre => by simp [RForest.ofTrees, RForest.rerootIn]
  | t :: ts, pre => by
      by_cases ht : k ∈ t.cornerNames
      · simp [RForest.ofTrees, RForest.rerootIn, ht, List.findIdx_cons, RForest.trees_ofTrees]
      · rw [RForest.ofTrees, RForest.rerootIn, if_neg ht, forest_rerootIn_ofTrees b k H ts (t :: pre)]
        simp only [List.findIdx_cons, ht, decide_false, cond_false, List.length_cons, List.reverse_cons,
          List.append_assoc, List.singleton_append, Bool.false_eq_true, ite_false, List.getD_cons_succ,
          List.drop_succ_cons, List.take_succ_cons]
        by_cases hlt : ts.findIdx (fun t => decide (k ∈ t.cornerNames)) < ts.length
        · rw [if_pos hlt, if_pos (by omega)]
        · rw [if_neg hlt, if_neg (by omega)]

/-- The tokens of an equality tensor with a list of further legs. -/
theorem code_equality_ofTrees (ts : List RTree) :
    (RTree.equality (RForest.ofTrees ts)).code = 0 :: ts.length :: (ts.map RTree.code).flatten := by
  simp [RTree.code, RForest.code_ofTrees, RForest.length_ofTrees]

/-- What a value of the fold says of a tree. -/
def RrSpec (b k : ℕ) (t : RTree) (v : RrV) : Prop :=
  v.1 = t.code ∧ v.2.1 = decide (k ∈ t.cornerNames) ∧ ∀ H, (t.rerootIn b k H).code = v.2.2.1 ++ H.code ++ v.2.2.2

theorem findIdx_map_congr {α β : Type} (f : α → β) (p : β → Bool) (q : α → Bool) :
    ∀ l : List α, (∀ a ∈ l, p (f a) = q a) → (l.map f).findIdx p = l.findIdx q
  | [], _ => rfl
  | a :: l, h => by
      have ha := h a (List.mem_cons_self ..)
      have := findIdx_map_congr f p q l fun x hx => h x (List.mem_cons_of_mem _ hx)
      simp [List.findIdx_cons, ha, this]

theorem RForest.cornerNames_trees : ∀ cs : RForest, cs.cornerNames = (cs.trees.map RTree.cornerNames).flatten
  | .nil => rfl
  | .cons t rest => by simp [RForest.cornerNames, RForest.trees, RForest.cornerNames_trees rest]

mutual
/-- **The re-rooting fold gives the tokens, the corner leaf test and the two lists around `H`.** -/
theorem rrTree_spec (b k : ℕ) : ∀ t : RTree, RrSpec b k t (rrTree b k t)
  | .equality cs => by
      have hf := rrForest_spec b k cs
      rw [rrTree, rrForest_eq]
      have hcs : cs = RForest.ofTrees cs.trees := (RForest.ofTrees_trees cs).symm
      generalize cs.trees = ts at hf hcs
      subst hcs
      have hraw : ∀ l : List RTree, (∀ t ∈ l, RrSpec b k t (rrTree b k t)) →
          (l.map (rrTree b k)).map Prod.fst = l.map RTree.code := by
        intro l hl; rw [List.map_map]; exact List.map_congr_left fun t ht => (hl t ht).1
      have hj : (ts.map (rrTree b k)).findIdx (fun v => v.2.1) = ts.findIdx fun t => decide (k ∈ t.cornerNames) :=
        findIdx_map_congr _ _ _ ts fun t ht => (hf t ht).2.1
      set j := ts.findIdx fun t => decide (k ∈ t.cornerNames) with hjdef
      have hlen : (ts.map (rrTree b k)).length = ts.length := List.length_map _
      unfold rrEqF
      simp only [hj, hlen]
      refine ⟨?_, ?_, fun H => ?_⟩
      · rw [code_equality_ofTrees, hraw ts hf]; split_ifs <;> rfl
      · have hmem : k ∈ (RTree.equality (RForest.ofTrees ts)).cornerNames ↔ j < ts.length := by
          rw [RTree.cornerNames, RForest.cornerNames_trees, RForest.trees_ofTrees, hjdef, List.findIdx_lt_length]
          simp
        split_ifs with h
        · simp [hmem.2 h]
        · simp [mt hmem.1 h]
      · show (RForest.rerootIn b k (RForest.ofTrees ts) H []).code = _
        rw [forest_rerootIn_ofTrees]
        rw [← hjdef]
        split_ifs with h
        · have hget : (ts.map (rrTree b k)).getD j ([], false, [], []) = rrTree b k (ts.getD j (.corner 0)) := by
            rw [List.getD_eq_getElem _ _ (by simpa using h), List.getD_eq_getElem _ _ h, List.getElem_map]
          have hm : ts.getD j (.corner 0) ∈ ts := by rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h
          rw [hget, (hf _ hm).2.2, code_equality_ofTrees]
          have hd := hraw (ts.drop (j + 1)) fun t ht => hf t (List.mem_of_mem_drop ht)
          have ht := hraw (ts.take j) fun t ht => hf t (List.mem_of_mem_take ht)
          rw [← List.map_drop, ← List.map_take, hd, ht]
          have hl : (ts.drop (j + 1) ++ H :: ([].reverse ++ ts.take j)).length = ts.length := by
            simp [List.length_drop, List.length_take]; omega
          rw [hl]
          simp [List.map_append, List.flatten_append]
        · simp

  | .crossing key p inv c => by
      obtain ⟨h1, h2, h3⟩ := rrTree_spec b k c
      refine ⟨by simp [rrTree, rrCrossF, h1, RTree.code], h2, fun H => ?_⟩
      simp only [rrTree, rrCrossF, RTree.rerootIn, h3, RTree.code]
      simp
  | .readout key m p d => ⟨rfl, by simp [rrTree, RTree.cornerNames], fun H => by simp [rrTree, RTree.rerootIn]⟩
  | .corner c => ⟨rfl, by simp [rrTree, RTree.cornerNames, eq_comm], fun H => by simp [rrTree, RTree.rerootIn]⟩

theorem rrForest_spec (b k : ℕ) : ∀ cs : RForest, ∀ t ∈ cs.trees, RrSpec b k t (rrTree b k t)
  | .nil => by simp [RForest.trees]
  | .cons t rest => by
      intro u hu
      simp only [RForest.trees, List.mem_cons] at hu
      rcases hu with h | hu
      · exact h ▸ rrTree_spec b k t
      · exact rrForest_spec b k rest u hu
end

end SymPlGH.Paper.Section14Record
