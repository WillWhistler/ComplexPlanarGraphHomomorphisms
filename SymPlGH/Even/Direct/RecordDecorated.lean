module

public import SymPlGH.Even.Direct.RecordHistory

/-!
# Decorated word programs

Lemma 14.34.

A decorated word program is a list of nodes, each node referring to earlier nodes: the empty
word, one labelled letter, a concatenation, the genuine dual (reversed, with dual letters) and a
decoration by the address of a group word. The expansion of a node lists its letters, each with
its entrance label and the decorations on its path from the node, outermost first
(`DecoProgram.word`). Erasing the decorations gives a labelled word in the sense of the
forward replay (`RecordHistory.lean`).

* `DecoProgram.word`: the expansion; `word_append`: appending nodes keeps the earlier ones.
* `DecoProgram.take`, `DecoProgram.drop`: prefixes and suffixes, written by one new node per
  node on one path (a cut walks down one path of the program and writes both pieces at each node on it; a
  decoration is split between the two pieces by one new decoration node in each).
* `DecoProgram.height`: the height of a node; a cut writes at most `height + 1` nodes.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH

/-- A letter of a decorated word: the letter, its entrance label and the addresses of the
decorations on its path, outermost first. -/
abbrev DecoLetter := Letter × (ℕ × ℕ) × List ℕ

/-- A decorated word. -/
abbrev DecoWord := List DecoLetter

namespace DecoLetter

/-- The labelled letter without its decorations. -/
def erase (t : DecoLetter) : Letter × (ℕ × ℕ) := (t.1,t.2.1)

/-- The dual letter, same label and decorations. -/
def dual (t : DecoLetter) : DecoLetter := ((t.1.1,!t.1.2),t.2)

/-- The letter under one more outer decoration. -/
def decorate (h : ℕ) (t : DecoLetter) : DecoLetter := (t.1,t.2.1,h :: t.2.2)

/-- Erasing a dual letter gives the dual labelled letter. -/
@[simp] theorem erase_dual (t : DecoLetter) : (dual t).erase = dualLabelled t.erase := rfl

/-- Erasing a decorated letter forgets the decoration. -/
@[simp] theorem erase_decorate (h : ℕ) (t : DecoLetter) : (decorate h t).erase = t.erase := rfl

end DecoLetter

/-- A node of a decorated word program (for Lemma 33.8). -/
inductive DecoNode where
  | empty
  | letter (p : Letter × (ℕ × ℕ))
  | cat (left right : ℕ)
  | dual (of : ℕ)
  | deco (word of : ℕ)

namespace DecoNode

/-- The expansion of a node from the expansions of the addresses it refers to. -/
def read (w : ℕ → DecoWord) : DecoNode → DecoWord
  | empty => []
  | letter p => [(p.1,p.2,[])]
  | cat l r => w l ++ w r
  | dual i => (w i).reverse.map DecoLetter.dual
  | deco h i => (w i).map (DecoLetter.decorate h)
/-- Two readings agreeing on the addresses a node refers to give the same expansion. -/
theorem read_congr (n : DecoNode) {w w' : ℕ → DecoWord}
    (h : ∀ j, (n = cat j j ∨ (∃ r, n = cat j r) ∨ (∃ l, n = cat l j) ∨ n = dual j ∨
      (∃ g, n = deco g j)) → w j = w' j) : n.read w = n.read w' := by
  cases n with
  | empty => rfl
  | letter p => rfl
  | cat l r =>
      simp only [read]
      rw [h l (Or.inr (Or.inl ⟨r,rfl⟩)),h r (Or.inr (Or.inr (Or.inl ⟨l,rfl⟩)))]
  | dual i => simp only [read]; rw [h i (Or.inr (Or.inr (Or.inr (Or.inl rfl))))]
  | deco g i => simp only [read]; rw [h i (Or.inr (Or.inr (Or.inr (Or.inr ⟨g,rfl⟩))))]


end DecoNode

/-- A decorated word program: node `i` refers to nodes before `i` (a reference to a later
address reads the empty word). -/
abbrev DecoProgram := List DecoNode

namespace DecoProgram

/-- The expansions of all nodes after an expanded prefix. -/
def wordsFrom : List DecoWord → DecoProgram → List DecoWord
  | acc, [] => acc
  | acc, n :: rest => wordsFrom (acc ++ [n.read fun i => acc.getD i []]) rest

/-- **The expansion of a node** (the empty word off the program). -/
def word (ps : DecoProgram) (i : ℕ) : DecoWord := (wordsFrom [] ps).getD i []

/-- Reading from a concatenated program reads the two parts in order. -/
theorem wordsFrom_append (acc : List DecoWord) (ps qs : DecoProgram) :
    wordsFrom acc (ps ++ qs) = wordsFrom (wordsFrom acc ps) qs := by
  induction ps generalizing acc with
  | nil => rfl
  | cons n rest ih => exact ih _

/-- Reading words adds one word per node. -/
theorem wordsFrom_prefix (acc : List DecoWord) (ps : DecoProgram) :
    ∃ t, wordsFrom acc ps = acc ++ t ∧ t.length = ps.length := by
  induction ps generalizing acc with
  | nil => exact ⟨[],by simp [wordsFrom],rfl⟩
  | cons n rest ih =>
      obtain ⟨t,ht,len⟩ := ih (acc ++ [n.read fun i => acc.getD i []])
      refine ⟨n.read (fun i => acc.getD i []) :: t,?_,by simp [len]⟩
      change wordsFrom (acc ++ [n.read fun i => acc.getD i []]) rest = _
      rw [ht,List.append_assoc,List.singleton_append]

/-- Reading words from the empty accumulator gives one word per node. -/
theorem length_wordsFrom (ps : DecoProgram) : (wordsFrom [] ps).length = ps.length := by
  obtain ⟨t,ht,len⟩ := wordsFrom_prefix [] ps
  rw [ht,List.nil_append,len]

/-- **Appending nodes keeps the expansions of the earlier nodes.** -/
theorem word_append (ps qs : DecoProgram) {i : ℕ} (hi : i < ps.length) :
    word (ps ++ qs) i = word ps i := by
  unfold word
  rw [wordsFrom_append]
  obtain ⟨t,ht,_⟩ := wordsFrom_prefix (wordsFrom [] ps) qs
  rw [ht,List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by rw [length_wordsFrom]; exact hi)]

/-- The word at an address outside the program is empty. -/
theorem word_of_length_le (ps : DecoProgram) {i : ℕ} (hi : ps.length ≤ i) : word ps i = [] := by
  unfold word
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by rw [length_wordsFrom]; exact hi)]
  rfl

/-- The expansion of the last node of `ps ++ [n]` reads the expansions of `ps`. -/
theorem word_push (ps : DecoProgram) (n : DecoNode) :
    word (ps ++ [n]) ps.length = n.read (word ps) := by
  unfold word
  rw [wordsFrom_append]
  change ((wordsFrom [] ps ++ [n.read fun i => (wordsFrom [] ps).getD i []]).getD ps.length []) = _
  rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by rw [length_wordsFrom])]
  simp [length_wordsFrom]

/-- The expansion of the node at an address `i` of the program, which reads only the
addresses before `i`. -/
theorem word_eq_read (ps : DecoProgram) {i : ℕ} (hi : i < ps.length) :
    word ps i = (ps[i]'hi).read fun j => if j < i then word ps j else [] := by
  have split : ps = ps.take i ++ [ps[i]'hi] ++ ps.drop (i + 1) := by
    rw [List.append_assoc,List.singleton_append,← List.drop_eq_getElem_cons hi,List.take_append_drop]
  have len : (ps.take i).length = i := by simp [Nat.le_of_lt hi]
  have prefixLen : i < (ps.take i ++ [ps[i]'hi]).length := by
    rw [List.length_append,len]; simp
  calc word ps i = word (ps.take i ++ [ps[i]'hi] ++ ps.drop (i + 1)) i := by rw [← split]
    _ = word (ps.take i ++ [ps[i]'hi]) i := word_append _ _ prefixLen
    _ = (ps[i]'hi).read (word (ps.take i)) := by
        have := word_push (ps.take i) (ps[i]'hi)
        rwa [len] at this
    _ = _ := by
        congr 1
        funext j
        split_ifs with hj
        · have hj' : j < (ps.take i).length := by rw [len]; exact hj
          calc word (ps.take i) j = word (ps.take i ++ ([ps[i]'hi] ++ ps.drop (i + 1))) j :=
                (word_append _ _ hj').symm
            _ = word ps j := by rw [← List.append_assoc,← split]
        · exact word_of_length_le _ (by rw [len]; exact Nat.le_of_not_lt hj)

/-- The node at an address, the empty node off the program. -/
def node (ps : DecoProgram) (i : ℕ) : DecoNode := ps.getD i .empty

/-- The expansion of a node through `node`. -/
theorem word_eq_node (ps : DecoProgram) (i : ℕ) :
    word ps i = (node ps i).read fun j => if j < i then word ps j else [] := by
  by_cases hi : i < ps.length
  · rw [word_eq_read ps hi]
    unfold node
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
    rfl
  · rw [word_of_length_le ps (Nat.le_of_not_lt hi)]
    unfold node
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (Nat.le_of_not_lt hi)]
    rfl

/-- Append a node; returns the program and the address of the new node. -/
def push (ps : DecoProgram) (n : DecoNode) : DecoProgram × ℕ := (ps ++ [n],ps.length)

/-- The length of the expansion of a node. -/
def len (ps : DecoProgram) (i : ℕ) : ℕ := (word ps i).length

/-- **Prefixes and suffixes** of the expansion of a node, written along one path: with
`front`, the first `k` letters; otherwise all but the first `k` letters. A reference to an address
not before the node reads the empty word, as in `word`. -/
def piece (ps : DecoProgram) (i k : ℕ) (front : Bool) : DecoProgram × ℕ :=
  if front && len ps i ≤ k then (ps,i) else
  if !front && k = 0 then (ps,i) else
  if !front && len ps i ≤ k then push ps .empty else
  match node ps i with
  | .empty => (ps,i)
  | .letter _ => if front then push ps .empty else (ps,i)
  | .cat l r =>
      if _hl : l < i then
        if _hr : r < i then
          if front then
            if k ≤ len ps l then piece ps l k true
            else
              let q := piece ps r (k - len ps l) true
              push q.1 (.cat l q.2)
          else
            if len ps l ≤ k then piece ps r (k - len ps l) false
            else
              let q := piece ps l k false
              push q.1 (.cat q.2 r)
        else piece ps l k front
      else
        if _hr : r < i then piece ps r k front else (ps,i)
  | .dual j =>
      if _hj : j < i then
        let q := piece ps j (len ps j - k) (!front)
        push q.1 (.dual q.2)
      else (ps,i)
  | .deco h j =>
      if _hj : j < i then
        let q := piece ps j k front
        push q.1 (.deco h q.2)
      else (ps,i)
termination_by i
decreasing_by all_goals assumption

/-- The first `k` letters. -/
def take (ps : DecoProgram) (i k : ℕ) : DecoProgram × ℕ := piece ps i k true

/-- All but the first `k` letters. -/
def drop (ps : DecoProgram) (i k : ℕ) : DecoProgram × ℕ := piece ps i k false

/-! ## Correctness of prefixes and suffixes -/

/-- The word of a pushed node is the node read on the earlier words. -/
theorem word_push_last (ps : DecoProgram) (n : DecoNode) : word (push ps n).1 (push ps n).2 = n.read (word ps) :=
  word_push ps n

/-- A nonempty node lies inside the program. -/
theorem lt_length_of_node_ne {ps : DecoProgram} {i : ℕ} (h : node ps i ≠ .empty) : i < ps.length := by
  by_contra hi
  apply h
  unfold node
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (Nat.le_of_not_lt hi)]
  rfl

/-- The expansion of an address reads the expansions before it. -/
theorem word_read (ps : DecoProgram) (i : ℕ) (n : DecoNode) (hn : node ps i = n) :
    word ps i = n.read fun j => if j < i then word ps j else [] := by
  rw [word_eq_node,hn]

/-- **A cut writes only new nodes and computes the prefix or the suffix** (Lemma 14.34). -/
theorem piece_spec (ps : DecoProgram) : ∀ (i k : ℕ) (front : Bool),
    (∃ extra, (piece ps i k front).1 = ps ++ extra) ∧
      word (piece ps i k front).1 (piece ps i k front).2 =
        if front then (word ps i).take k else (word ps i).drop k := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro k front
  have pushSpec : ∀ (n : DecoNode), (∃ extra, (push ps n).1 = ps ++ extra) := fun n => ⟨[n],rfl⟩
  -- a push after a recursive call extends the program
  have pushAfter : ∀ (q : DecoProgram × ℕ) (n : DecoNode), (∃ extra, q.1 = ps ++ extra) →
      ∃ extra, (push q.1 n).1 = ps ++ extra := by
    rintro q n ⟨extra,he⟩
    exact ⟨extra ++ [n],by simp [push,he]⟩
  have keep : ∀ (q : DecoProgram × ℕ), (∃ extra, q.1 = ps ++ extra) → ∀ j, j < ps.length →
      word q.1 j = word ps j := by
    rintro q ⟨extra,he⟩ j hj
    rw [he]
    exact word_append ps extra hj
  rw [piece]
  by_cases h1 : (front && decide (len ps i ≤ k)) = true
  · simp only [h1, ↓reduceIte]
    refine ⟨⟨[],by simp⟩,?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    obtain ⟨rfl,hk⟩ := h1
    simp [List.take_of_length_le (by simpa [len] using hk)]
  simp only [h1, Bool.false_eq_true, ↓reduceIte]
  by_cases h2 : (!front && decide (k = 0)) = true
  · simp only [h2, ↓reduceIte]
    refine ⟨⟨[],by simp⟩,?_⟩
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_true_eq] at h2
    obtain ⟨rfl,rfl⟩ := h2
    simp
  simp only [h2, Bool.false_eq_true, ↓reduceIte]
  by_cases h3 : (!front && decide (len ps i ≤ k)) = true
  · simp only [h3, ↓reduceIte]
    refine ⟨pushSpec _,?_⟩
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_true_eq] at h3
    obtain ⟨rfl,hk⟩ := h3
    rw [word_push_last]
    simp [DecoNode.read, List.drop_of_length_le (by simpa [len] using hk)]
  simp only [h3, Bool.false_eq_true, ↓reduceIte]
  have notFrontLen : front = false → k ≠ 0 ∧ k < len ps i := by
    intro hf
    subst hf
    simp only [Bool.not_false, Bool.true_and, decide_eq_true_eq] at h2 h3
    exact ⟨h2,Nat.lt_of_not_le h3⟩
  have frontLen : front = true → k < len ps i := by
    intro hf
    subst hf
    simp only [Bool.true_and, decide_eq_true_eq] at h1
    exact Nat.lt_of_not_le h1
  generalize hn : node ps i = n
  have W := word_read ps i n hn
  cases n with
  | empty =>
      refine ⟨⟨[],by simp⟩,?_⟩
      simp [W, DecoNode.read]
  | letter p =>
      have hl : len ps i = 1 := by simp [len, W, DecoNode.read]
      cases front with
      | true =>
          simp only [↓reduceIte]
          refine ⟨pushSpec _,?_⟩
          have : k = 0 := by have := frontLen rfl; omega
          subst this
          rw [word_push_last]
          rfl
      | false =>
          have := notFrontLen rfl
          omega
  | cat l r =>
      have hi : i < ps.length := lt_length_of_node_ne (by rw [hn]; exact DecoNode.noConfusion)
      by_cases hl : l < i
      · by_cases hr : r < i
        · simp only [hl, hr, ↓reduceDIte]
          have Wlr : word ps i = word ps l ++ word ps r := by simp [W, DecoNode.read, hl, hr]
          cases front with
          | true =>
              simp only [↓reduceIte]
              by_cases hkl : k ≤ len ps l
              · simp only [hkl, ↓reduceIte]
                obtain ⟨pre,val⟩ := ih l hl k true
                refine ⟨pre,?_⟩
                rw [val,Wlr]
                simp only [↓reduceIte]
                exact (List.take_append_of_le_length (by simpa [len] using hkl)).symm
              · simp only [hkl, ↓reduceIte]
                obtain ⟨pre,val⟩ := ih r hr (k - len ps l) true
                refine ⟨pushAfter _ _ pre,?_⟩
                rw [word_push_last]
                simp only [DecoNode.read]
                rw [val,keep _ pre l (lt_trans hl hi),Wlr]
                simp only [↓reduceIte]
                rw [List.take_append,List.take_of_length_le (l := ps.word l) (by
                  simp only [len] at hkl; omega)]
                rfl
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              by_cases hkl : len ps l ≤ k
              · simp only [hkl, ↓reduceIte]
                obtain ⟨pre,val⟩ := ih r hr (k - len ps l) false
                refine ⟨pre,?_⟩
                rw [val,Wlr]
                simp only [Bool.false_eq_true, ↓reduceIte]
                rw [List.drop_append,List.drop_of_length_le (l := ps.word l) (by simpa [len] using hkl)]
                rfl
              · simp only [hkl, ↓reduceIte]
                obtain ⟨pre,val⟩ := ih l hl k false
                refine ⟨pushAfter _ _ pre,?_⟩
                rw [word_push_last]
                simp only [DecoNode.read]
                rw [val,keep _ pre r (lt_trans hr hi),Wlr]
                simp only [Bool.false_eq_true, ↓reduceIte]
                rw [List.drop_append,Nat.sub_eq_zero_of_le (by simp only [len] at hkl; omega),
                  List.drop_zero]
        · simp only [hl, hr, ↓reduceDIte]
          have Wl : word ps i = word ps l := by simp [W, DecoNode.read, hl, hr]
          obtain ⟨pre,val⟩ := ih l hl k front
          exact ⟨pre,by rw [val,Wl]⟩
      · by_cases hr : r < i
        · simp only [hl, hr, ↓reduceDIte]
          have Wr : word ps i = word ps r := by simp [W, DecoNode.read, hl, hr]
          obtain ⟨pre,val⟩ := ih r hr k front
          exact ⟨pre,by rw [val,Wr]⟩
        · simp only [hl, hr, ↓reduceDIte]
          refine ⟨⟨[],by simp⟩,?_⟩
          simp [W, DecoNode.read, hl, hr]
  | dual j =>
      have hi : i < ps.length := lt_length_of_node_ne (by rw [hn]; exact DecoNode.noConfusion)
      by_cases hj : j < i
      · simp only [hj, ↓reduceDIte]
        obtain ⟨pre,val⟩ := ih j hj (len ps j - k) (!front)
        refine ⟨pushAfter _ _ pre,?_⟩
        rw [word_push_last]
        simp only [DecoNode.read]
        rw [val,W]
        simp only [DecoNode.read, hj, ↓reduceIte]
        cases front with
        | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.map_reverse]
            rw [← List.map_reverse, List.take_reverse, List.map_reverse, List.map_drop]
            simp [len]
        | false =>
            simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true]
            rw [← List.map_drop, List.drop_reverse]
            simp [len]
      · simp only [hj, ↓reduceDIte]
        refine ⟨⟨[],by simp⟩,?_⟩
        simp [W, DecoNode.read, hj]
  | deco h j =>
      have hi : i < ps.length := lt_length_of_node_ne (by rw [hn]; exact DecoNode.noConfusion)
      by_cases hj : j < i
      · simp only [hj, ↓reduceDIte]
        obtain ⟨pre,val⟩ := ih j hj k front
        refine ⟨pushAfter _ _ pre,?_⟩
        rw [word_push_last]
        simp only [DecoNode.read]
        rw [val,W]
        simp only [DecoNode.read, hj, ↓reduceIte]
        cases front <;> simp [List.map_take, List.map_drop]
      · simp only [hj, ↓reduceDIte]
        refine ⟨⟨[],by simp⟩,?_⟩
        simp [W, DecoNode.read, hj]

end DecoProgram

end SymPlGH.Record.Direct
