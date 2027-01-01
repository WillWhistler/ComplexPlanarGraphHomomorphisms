module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleState
public import SymPlGH.Paper.Section14RecordPlusRunsMoveRenameWords
public import SymPlGH.Paper.Section14RecordNorm
public import SymPlGH.Paper.Section14RecordNormSpec

/-!
# The pairing of a tree map depends only on the lengths of its strings (Lemma 14.40, Lemma 14.22)

The pairing of the places of a crossing (`crossPart`) depends only on the number of letters of its string and of the
inner map. Two crossings that follow each other pair the places as one crossing by the concatenated string
(`crossPart_merge`); so the normal form of a tree, which merges such crossings and absorbs a crossing into the
readout leaf below it, keeps the pairing of the places of its map.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

/-- **Two crossings that follow each other pair the places as one crossing by the concatenated string.** -/
theorem crossPart_merge (L₁ L₂ n : ℕ) (part : ℕ → Option ℕ) (k : ℕ) (hk : k < 2 * (L₁ + L₂) + n) :
    crossPart (L₁ + L₂) n part k = crossPart L₁ (L₂ + n + L₂) (crossPart L₂ n part) k := by
  unfold crossPart
  by_cases h1 : k < L₁
  · rw [if_pos (by omega), if_pos h1]; congr 1; omega
  · by_cases h2 : k < L₁ + L₂
    · rw [if_pos h2, if_neg h1, if_pos (by omega), if_pos (by omega)]
      simp only [Option.map_some]; congr 1; omega
    · by_cases h3 : k < L₁ + L₂ + n
      · rw [if_neg h2, if_pos h3, if_neg h1, if_pos (by omega), if_neg (by omega), if_pos (by omega),
          Option.map_map]
        rw [show k - L₁ - L₂ = k - (L₁ + L₂) by omega]
        congr 1; funext x; simp only [Function.comp_apply]; omega
      · by_cases h4 : k < L₁ + (L₂ + n + L₂)
        · rw [if_neg h2, if_neg h3, if_neg h1, if_pos h4, if_neg (by omega), if_neg (by omega)]
          simp only [Option.map_some]; congr 1; omega
        · rw [if_neg h2, if_neg h3, if_neg h1, if_neg h4]; congr 1; omega

section Lam

variable {P : PlusData} (Cat : PlusCatalogue P)

theorem bLam_eq_flat {ws : WordProgram} {p : ℕ} (hp : p < ws.length) :
    Cat.bLam ws p = ((ws.word p).flatMap Cat.wl).length := by
  simp [PlusCatalogue.bLam, portWordAt, Cat.word_flatAddr ws p hp]

theorem flat_length_dualWord (w : Word) :
    ((WordNode.dualWord w).flatMap Cat.wl).length = (w.flatMap Cat.wl).length := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [WordNode.dualWord, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      List.flatMap_append, List.length_append] at ih ⊢
    rw [ih]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append]
    have := Cat.wl_dual a
    simp only [this, WordNode.dualWord, List.length_map, List.length_reverse]
    omega

theorem bLam_cat {ws : WordProgram} {q a b : ℕ} (hq : q < ws.length) (h : ws.getD q .empty = .cat a b)
    (ha : a < q) (hb : b < q) : Cat.bLam ws q = Cat.bLam ws a + Cat.bLam ws b := by
  rw [bLam_eq_flat Cat hq, bLam_eq_flat Cat (by omega), bLam_eq_flat Cat (by omega), word_eq_readBefore ws q, h]
  simp only [WordNode.read, ha, hb, ↓reduceIte, List.flatMap_append, List.length_append]

theorem bLam_dualNode {ws : WordProgram} {q a : ℕ} (hq : q < ws.length) (h : ws.getD q .empty = .dual a)
    (ha : a < q) : Cat.bLam ws q = Cat.bLam ws a := by
  rw [bLam_eq_flat Cat hq, bLam_eq_flat Cat (by omega), word_eq_readBefore ws q, h]
  simp only [WordNode.read, ha, ↓reduceIte]
  exact flat_length_dualWord Cat _

theorem getD_appended {ws base new more : WordProgram} (h : ws = base ++ new ++ more) {i : ℕ} (hi : i < new.length) :
    ws.getD (base.length + i) .empty = new[i] ∧ base.length + i < ws.length := by
  subst h
  refine ⟨?_, by simp; omega⟩
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by simp; omega),
    List.getElem_append_right (by omega)]
  simp

/-- **A crossing over a tree in normal form, merged, absorbed or kept, pairs the places of its map as the crossing
over that tree.** -/
theorem crossOn_mapPart (ws : WordProgram) (key p : ℕ) (inv : Bool) (t' : RTree) (st : WordProgram × ℕ)
    (hp : p < st.1.length) (hc : ∀ k₂ p₂ inv₂ c₂, t' = .crossing k₂ p₂ inv₂ c₂ → p₂ < st.1.length)
    (hr : ∀ kr k z d, t' = .readout kr k z d → z < st.1.length)
    (hws : ∃ more, ws = (t'.crossOn key p inv st).2.1.1 ++ more) (hne : t' ≠ .equality .nil) :
    mapTreeLen Cat ws (t'.crossOn key p inv st).1 = mapTreeLen Cat ws (.crossing key p inv t') ∧
    ∀ k, k < mapTreeLen Cat ws (.crossing key p inv t') →
      mapTreePart Cat ws (t'.crossOn key p inv st).1 k = mapTreePart Cat ws (.crossing key p inv t') k := by
  obtain ⟨more, hws⟩ := hws
  match t', hc, hr, hws, hne with
  | .equality .nil, _, _, _, hne => exact absurd rfl hne
  | .equality (.cons _ _), _, _, _, _ => exact ⟨rfl, fun _ _ => rfl⟩
  | .corner _, _, _, _, _ => exact ⟨rfl, fun _ _ => rfl⟩
  | .crossing k₂ p₂ inv₂ c₂, hc, _, hws, _ =>
    have hp₂ := hc k₂ p₂ inv₂ c₂ rfl
    -- the merged node has the letters of the two
    have hlam : Cat.bLam ws (mergeNodes st.1 p inv p₂ inv₂).1 = Cat.bLam ws p + Cat.bLam ws p₂ := by
      simp only [RTree.crossOn] at hws
      unfold mergeNodes at hws ⊢
      split
      · next he =>
        rw [if_pos he] at hws
        obtain ⟨hg, hlt⟩ := getD_appended (base := st.1) (new := [mergeNode p p₂ inv]) (more := more)
          (by simpa using hws) (i := 0) (by simp)
        simp only [Nat.add_zero, List.getElem_cons_zero, mergeNode] at hg hlt
        split at hg
        · rw [bLam_cat Cat hlt hg hp hp₂]
        · rw [bLam_cat Cat hlt hg hp₂ hp]; omega
      · next he =>
        rw [if_neg he] at hws
        split
        · next hi =>
          rw [if_pos hi] at hws
          obtain ⟨hg0, hlt0⟩ := getD_appended (base := st.1) (new := [.dual p, .cat p₂ st.1.length]) (more := more)
            (by simpa using hws) (i := 0) (by simp)
          obtain ⟨hg1, hlt1⟩ := getD_appended (base := st.1) (new := [.dual p, .cat p₂ st.1.length]) (more := more)
            (by simpa using hws) (i := 1) (by simp)
          simp only [Nat.add_zero, List.getElem_cons_zero, List.getElem_cons_succ] at hg0 hg1 hlt0
          rw [bLam_cat Cat hlt1 hg1 (by omega) (by omega), bLam_dualNode Cat hlt0 hg0 hp]; omega
        · next hi =>
          rw [if_neg hi] at hws
          obtain ⟨hg0, hlt0⟩ := getD_appended (base := st.1) (new := [.dual p₂, .cat st.1.length p]) (more := more)
            (by simpa using hws) (i := 0) (by simp)
          obtain ⟨hg1, hlt1⟩ := getD_appended (base := st.1) (new := [.dual p₂, .cat st.1.length p]) (more := more)
            (by simpa using hws) (i := 1) (by simp)
          simp only [Nat.add_zero, List.getElem_cons_zero, List.getElem_cons_succ] at hg0 hg1 hlt0
          rw [bLam_cat Cat hlt1 hg1 (by omega) (by omega), bLam_dualNode Cat hlt0 hg0 hp₂]; omega
    simp only [RTree.crossOn, mapTreeLen, mapTreePart]
    rw [hlam]
    refine ⟨by omega, fun k hk => ?_⟩
    rw [crossPart_merge _ _ _ _ k (by omega)]
  | .readout kr k z d, _, hr, hws, _ =>
    have hz := hr kr k z d rfl
    have hsplit : readoutSplit ws (st.1.length + 2) = some (if inv then st.1.length else p, z) := by
      simp only [RTree.crossOn] at hws
      obtain ⟨hg1, -⟩ := getD_appended (base := st.1) (new := absorbNodes st.1 p z inv) (more := more)
        (by simpa using hws) (i := 1) (by cases inv <;> simp [absorbNodes])
      obtain ⟨hg2, -⟩ := getD_appended (base := st.1) (new := absorbNodes st.1 p z inv) (more := more)
        (by simpa using hws) (i := 2) (by cases inv <;> simp [absorbNodes])
      unfold readoutSplit
      cases inv
      · simp only [absorbNodes, Bool.false_eq_true, ↓reduceIte, List.getElem_cons_succ, List.getElem_cons_zero]
          at hg1 hg2
        rw [hg2]; dsimp only
        rw [hg1]; rfl
      · simp only [absorbNodes, ↓reduceIte, List.getElem_cons_succ, List.getElem_cons_zero] at hg1 hg2
        rw [hg2]; dsimp only
        rw [hg1]; rfl
    have hlx : Cat.bLam ws (if inv then st.1.length else p) = Cat.bLam ws p := by
      split
      · simp only [RTree.crossOn] at hws
        obtain ⟨hg0, hlt0⟩ := getD_appended (base := st.1) (new := absorbNodes st.1 p z inv) (more := more)
          (by simpa using hws) (i := 0) (by cases inv <;> simp [absorbNodes])
        simp only [Nat.add_zero] at hg0 hlt0
        have : (absorbNodes st.1 p z inv)[0]'(by cases inv <;> simp [absorbNodes]) = .dual p := by
          cases inv <;> rfl
        rw [this] at hg0
        exact bLam_dualNode Cat hlt0 hg0 hp
      · rfl
    simp only [RTree.crossOn, mapTreeLen, mapTreePart, readoutLen, readoutPart, hsplit, hlx]
    refine ⟨?_, fun _ _ => ?_⟩ <;> first | trivial | rfl

end Lam

section List

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- The places of the maps of a list of trees, as the further legs of an equality tensor. -/
def listLen : List RTree → ℕ
  | [] => 0
  | t :: ts => listLen ts + mapTreeLen Cat ws t

/-- The pairing of the places of the maps of a list of trees, the later trees first. -/
def listPart : List RTree → ℕ → Option ℕ
  | [], _ => none
  | t :: ts, k => if k < listLen Cat ws ts then listPart ts k
      else (mapTreePart Cat ws t (k - listLen Cat ws ts)).map (· + listLen Cat ws ts)

theorem listLen_ofTrees : ∀ ts : List RTree, mapForestLen Cat ws (RForest.ofTrees ts) = listLen Cat ws ts
  | [] => rfl
  | t :: ts => by simp only [RForest.ofTrees, mapForestLen, listLen, listLen_ofTrees ts]

theorem listPart_ofTrees : ∀ ts : List RTree, mapForestPart Cat ws (RForest.ofTrees ts) = listPart Cat ws ts
  | [] => by funext k; rfl
  | t :: ts => by
    funext k
    simp only [RForest.ofTrees, mapForestPart, listPart, listPart_ofTrees ts, listLen_ofTrees]

theorem listLen_append : ∀ A B : List RTree, listLen Cat ws (A ++ B) = listLen Cat ws A + listLen Cat ws B
  | [], B => by simp [listLen]
  | t :: A, B => by simp only [List.cons_append, listLen, listLen_append A B]; omega

theorem listPart_append : ∀ (A B : List RTree) (k : ℕ), k < listLen Cat ws A + listLen Cat ws B →
    listPart Cat ws (A ++ B) k =
    if k < listLen Cat ws B then listPart Cat ws B k
    else (listPart Cat ws A (k - listLen Cat ws B)).map (· + listLen Cat ws B)
  | [], B, k, hk => by
    simp only [listLen, Nat.zero_add] at hk
    simp only [List.nil_append, if_pos hk]
  | t :: A, B, k, hk => by
    simp only [listLen] at hk
    simp only [List.cons_append, listPart, listLen_append]
    by_cases h1 : k < listLen Cat ws B
    · rw [if_pos (by omega), listPart_append A B k (by omega), if_pos h1, if_pos h1]
    · by_cases h2 : k < listLen Cat ws A + listLen Cat ws B
      · rw [if_pos h2, listPart_append A B k h2, if_neg h1, if_neg h1, if_pos (by omega)]
      · rw [if_neg h2, if_neg h1, if_neg (by omega), Option.map_map]
        rw [show k - listLen Cat ws B - listLen Cat ws A = k - (listLen Cat ws A + listLen Cat ws B) by omega]
        congr 1; funext x; simp only [Function.comp_apply]; omega

theorem listLen_spliceOne (u : RTree) : listLen Cat ws u.spliceOne = mapTreeLen Cat ws u := by
  cases u with
  | equality cs =>
    simp only [RTree.spliceOne, mapTreeLen]
    rw [← listLen_ofTrees, RForest.ofTrees_trees]
  | _ => simp [RTree.spliceOne, listLen]

theorem listPart_spliceOne (u : RTree) (k : ℕ) : listPart Cat ws u.spliceOne k = mapTreePart Cat ws u k := by
  cases u with
  | equality cs =>
    simp only [RTree.spliceOne, mapTreePart]
    rw [← listPart_ofTrees, RForest.ofTrees_trees]
  | _ => simp [RTree.spliceOne, listPart, listLen]

theorem mapTreeLen_collapse (L : List RTree) : mapTreeLen Cat ws (RTree.collapse L) = listLen Cat ws L := by
  match L with
  | [] => rfl
  | [t] => simp [RTree.collapse, listLen]
  | t :: u :: ts =>
    simp only [RTree.collapse, mapTreeLen, RForest.ofTrees]
    have := listLen_ofTrees Cat ws (t :: u :: ts)
    simp only [RForest.ofTrees] at this
    exact this

theorem mapTreePart_collapse (L : List RTree) (k : ℕ) :
    mapTreePart Cat ws (RTree.collapse L) k = listPart Cat ws L k := by
  match L with
  | [] => rfl
  | [t] => simp [RTree.collapse, listPart, listLen]
  | t :: u :: ts =>
    simp only [RTree.collapse, mapTreePart]
    have := congrFun (listPart_ofTrees Cat ws (t :: u :: ts)) k
    simp only [RForest.ofTrees] at this
    exact this

theorem crossPart_congr (L n : ℕ) {part part' : ℕ → Option ℕ} (h : ∀ k, k < n → part k = part' k) (k : ℕ) :
    crossPart L n part k = crossPart L n part' k := by
  unfold crossPart
  split
  · rfl
  · split
    · next h1 h2 => rw [h (k - L) (by omega)]
    · rfl

/-- A prefix of the program after the normal form is a prefix of the final program. -/
theorem prefix_of_grow {ws a b more : WordProgram} (hws : ws = b ++ more) (hg : ∃ m, b = a ++ m) :
    ∃ m, ws = a ++ m := by
  obtain ⟨m, rfl⟩ := hg; exact ⟨m ++ more, by rw [hws, List.append_assoc]⟩

mutual
/-- **The normal form of a tree pairs the places of its map as the tree with its crossings on legs that end nowhere
removed.** -/
theorem mapTree_norm (Kt : SymPlGH.Decision.Even.Open.OpenKit) (sd : Bool) : ∀ (t : RTree) (s : WordProgram × ℕ), Backward s.1 →
    t.NodesBelow s.1.length → (∀ κ ∈ t.keys, κ < s.2) → t.ReadoutsFit s.1 → (∃ more, ws = (t.norm s).2.1.1 ++ more) →
    mapTreeLen Cat ws (t.norm s).1 = mapTreeLen Cat ws t.clearStubs ∧
      ∀ k, k < mapTreeLen Cat ws t.clearStubs → mapTreePart Cat ws (t.norm s).1 k = mapTreePart Cat ws t.clearStubs k
  | .equality cs, s, hB, hb, hk, hf, hws => by
    obtain ⟨h1, h2⟩ := mapForest_norm Kt sd cs s hB hb hk hf hws
    simp only [RTree.norm, RTree.clearStubs, mapTreeLen, mapTreePart]
    rw [mapTreeLen_collapse, h1]
    exact ⟨rfl, fun k hk' => by rw [mapTreePart_collapse, h2 k hk']⟩
  | .crossing key p inv c, s, hB, hb, hk, hf, hws => by
    simp only [RTree.NodesBelow, RTree.keys, List.mem_cons, forall_eq_or_imp, RTree.ReadoutsFit] at hb hk hf
    obtain ⟨hok, hb', hk', hf', -⟩ := RTree.norm_spec Kt sd c s hB hb.2 hk.2 hf
    obtain ⟨o₁, -, -, -, -, o₆⟩ := RTree.crossOn_spec Kt sd key p inv (c.norm s).1 (c.norm s).2.1 hok.backward
      (lt_of_lt_of_le hb.1 hok.length_le) (lt_of_lt_of_le hk.1 hok.keys) hb' hk' hf' _ rfl
    simp only [RTree.norm] at hws ⊢
    have hwsc : ∃ more, ws = (c.norm s).2.1.1 ++ more := prefix_of_grow hws.choose_spec o₁.grow
    obtain ⟨ih1, ih2⟩ := mapTree_norm Kt sd c s hB hb.2 hk.2 hf hwsc
    by_cases hl : c.leaves = 0
    · have hn := (RTree.norm_leafless c s hl).1
      simp only [RTree.clearStubs, hl, if_true]
      rw [o₆ hn]
      exact ⟨rfl, fun _ _ => rfl⟩
    · have hn : (c.norm s).1 ≠ .equality .nil := fun h => hl (by rw [← RTree.norm_leaves c s, h]; rfl)
      simp only [RTree.clearStubs, hl, if_false]
      obtain ⟨e1, e2⟩ := crossOn_mapPart Cat ws key p inv (c.norm s).1 (c.norm s).2.1
        (lt_of_lt_of_le hb.1 hok.length_le)
        (fun k₂ p₂ inv₂ c₂ h => by rw [h] at hb'; exact hb'.1)
        (fun kr k z d h => by rw [h] at hb'; exact hb')
        hws hn
      simp only [mapTreeLen, mapTreePart] at e1 e2 ⊢
      refine ⟨by rw [e1, ih1], fun k hk' => ?_⟩
      rw [e2 k (by rw [ih1]; exact hk'), ih1, crossPart_congr _ _ ih2]
  | .readout _ _ _ _, _, _, _, _, _, _ => by
    simp only [RTree.norm, RTree.clearStubs]; refine ⟨?_, fun _ _ => ?_⟩ <;> first | trivial | rfl
  | .corner _, _, _, _, _, _, _ => by
    simp only [RTree.norm, RTree.clearStubs]; refine ⟨?_, fun _ _ => ?_⟩ <;> first | trivial | rfl

/-- **The normal form of the further legs of an equality tensor pairs the places of their maps as the further legs
with their crossings on legs that end nowhere removed.** -/
theorem mapForest_norm (Kt : SymPlGH.Decision.Even.Open.OpenKit) (sd : Bool) : ∀ (cs : RForest) (s : WordProgram × ℕ), Backward s.1 →
    cs.NodesBelow s.1.length → (∀ κ ∈ cs.keys, κ < s.2) → RTree.ReadoutsFit s.1 (.equality cs) →
    (∃ more, ws = (cs.norm s).2.1.1 ++ more) →
    listLen Cat ws (cs.norm s).1 = mapForestLen Cat ws cs.clearStubs ∧
      ∀ k, k < mapForestLen Cat ws cs.clearStubs → listPart Cat ws (cs.norm s).1 k = mapForestPart Cat ws cs.clearStubs k
  | .nil, _, _, _, _, _, _ => ⟨rfl, fun _ _ => rfl⟩
  | .cons t rest, s, hB, hb, hk, hf, hws => by
    simp only [RForest.NodesBelow, RForest.keys, List.mem_append] at hb hk
    have hf₁ : t.ReadoutsFit s.1 := hf.1
    have hf₂ : RTree.ReadoutsFit s.1 (.equality rest) := hf.2
    obtain ⟨hok, -, -, -, -⟩ := RTree.norm_spec Kt sd t s hB hb.1 (fun κ h => hk κ (.inl h)) hf₁
    obtain ⟨hok₂, -, -, -, -⟩ := RForest.norm_spec Kt sd rest (t.norm s).2.1 hok.backward
      (RForest.nodesBelow_le hok.length_le rest hb.2)
      (fun κ h => lt_of_lt_of_le (hk κ (.inr h)) hok.keys) (hok.fitF hB hb.2 hf₂)
    simp only [RForest.norm] at hws ⊢
    obtain ⟨ih1, ih2⟩ := mapTree_norm Kt sd t s hB hb.1 (fun κ h => hk κ (.inl h)) hf₁
      (prefix_of_grow hws.choose_spec hok₂.grow)
    obtain ⟨jh1, jh2⟩ := mapForest_norm Kt sd rest (t.norm s).2.1 hok.backward
      (RForest.nodesBelow_le hok.length_le rest hb.2)
      (fun κ h => lt_of_lt_of_le (hk κ (.inr h)) hok.keys) (hok.fitF hB hb.2 hf₂) hws
    simp only [RForest.clearStubs, mapForestLen, mapForestPart]
    rw [listLen_append, listLen_spliceOne, ih1, jh1]
    refine ⟨by omega, fun k hk' => ?_⟩
    rw [listPart_append _ _ _ _ k (by rw [listLen_spliceOne, ih1, jh1]; omega), jh1]
    split
    · next h => rw [jh2 k h]
    · next h => rw [listPart_spliceOne, ih2 _ (by omega)]
end

end List

end SymPlGH.Paper.Section14Record
