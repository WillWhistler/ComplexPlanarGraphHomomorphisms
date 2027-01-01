module

public import Mathlib.Data.List.Basic
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.Nat.Init
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Linter.Misc
public import Batteries.Tactic.Alias
public import Batteries.Tactic.SeqFocus
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Straight-line word programs and function programs

Section 14 (no list is copied: the words are references to earlier words,
of polynomial size, and a cut descends one path of the current program and writes the two pieces at each node of it).
The words of the reduction of a band system are kept as a straight-line program: the empty word, one value, the
concatenation of two earlier nodes, the reversal of an earlier node, and a function applied to every value of an earlier
node (`WNode`, `WProg.word`). The functions are kept as a straight-line program too: base codes and composites of two
earlier nodes (`FnNode`, `fnEval`).

* `WProg.word_append`, `WProg.word_push`, `WProg.word_eq_node`: appending nodes keeps the earlier words; the word of a
  node reads the words before it.
* `WProg.wlen`: the length of the word of a node, independent of the values (`WProg.length_word`).
* `WProg.piece`: a prefix or a suffix written along one path (`WProg.piece_spec`); `WProg.slice`: a subword
  (`WProg.slice_spec`).
* `WProg.rep`: a word of one value repeated `n` times by doubling (`WProg.rep_spec`).
* `fnEval`, `fnEval_append`, `fnEval_push`: the function of a node of a function program.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Algorithm.Bands

/-- **A node of a straight-line word program**: the empty word, one value, the concatenation of two earlier nodes, the
reversal of an earlier node, and a function applied to every value of an earlier node. -/
inductive WNode where
  | nil
  | unit (c : ℕ)
  | cat (a b : ℕ)
  | rev (a : ℕ)
  | app (f a : ℕ)
  deriving DecidableEq

namespace WNode

variable {V : Type} (val : ℕ → V) (act : ℕ → V → V)

/-- The word of a node from the words of the addresses it refers to. -/
def read (w : ℕ → List V) : WNode → List V
  | nil => []
  | unit c => [val c]
  | cat a b => w a ++ w b
  | rev a => (w a).reverse
  | app f a => (w a).map (act f)

end WNode

/-- **A straight-line word program**: node `i` refers to nodes before `i`; a later reference reads the empty word. -/
abbrev WProg := List WNode

namespace WProg

variable {V : Type} (val : ℕ → V) (act : ℕ → V → V)

/-- The words of all nodes after the words of a prefix. -/
def wordsFrom : List (List V) → WProg → List (List V)
  | acc, [] => acc
  | acc, n :: rest => wordsFrom (acc ++ [n.read val act fun i => acc.getD i []]) rest

/-- **The word of a node** (the empty word off the program). -/
def word (wp : WProg) (i : ℕ) : List V := (wordsFrom val act [] wp).getD i []

/-- The word over identifiers: a value node is its constant, functions act trivially. -/
def ids (wp : WProg) (i : ℕ) : List ℕ := word id (fun _ => id) wp i

/-- Evaluating a concatenation of word programs evaluates the second after the first. -/
theorem wordsFrom_append (acc : List (List V)) (ps qs : WProg) :
    wordsFrom val act acc (ps ++ qs) = wordsFrom val act (wordsFrom val act acc ps) qs := by
  induction ps generalizing acc with
  | nil => rfl
  | cons n rest ih => exact ih _

/-- Evaluating a word program extends the accumulated words. -/
theorem wordsFrom_prefix (acc : List (List V)) (ps : WProg) :
    ∃ t, wordsFrom val act acc ps = acc ++ t ∧ t.length = ps.length := by
  induction ps generalizing acc with
  | nil => exact ⟨[], by simp [wordsFrom], rfl⟩
  | cons n rest ih =>
      obtain ⟨t, ht, len⟩ := ih (acc ++ [n.read val act fun i => acc.getD i []])
      refine ⟨n.read val act (fun i => acc.getD i []) :: t, ?_, by simp [len]⟩
      change wordsFrom val act (acc ++ [n.read val act fun i => acc.getD i []]) rest = _
      rw [ht, List.append_assoc, List.singleton_append]

/-- Evaluating a word program gives one word per node. -/
theorem length_wordsFrom (ps : WProg) : (wordsFrom val act [] ps).length = ps.length := by
  obtain ⟨t, ht, len⟩ := wordsFrom_prefix val act [] ps
  rw [ht, List.nil_append, len]

/-- **Appending nodes keeps the words of the earlier nodes.** -/
theorem word_append (ps qs : WProg) {i : ℕ} (hi : i < ps.length) :
    word val act (ps ++ qs) i = word val act ps i := by
  unfold word
  rw [wordsFrom_append]
  obtain ⟨t, ht, _⟩ := wordsFrom_prefix val act (wordsFrom val act [] ps) qs
  rw [ht, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by rw [length_wordsFrom]; exact hi)]

/-- The word at an address past the end of the program is empty. -/
theorem word_of_length_le (ps : WProg) {i : ℕ} (hi : ps.length ≤ i) : word val act ps i = [] := by
  unfold word
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [length_wordsFrom]; exact hi)]
  rfl

/-- The word of the last node of `ps ++ [n]` reads the words of `ps`. -/
theorem word_push (ps : WProg) (n : WNode) : word val act (ps ++ [n]) ps.length = n.read val act (word val act ps) := by
  unfold word
  rw [wordsFrom_append]
  change ((wordsFrom val act [] ps ++ [n.read val act fun i => (wordsFrom val act [] ps).getD i []]).getD
    ps.length []) = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [length_wordsFrom])]
  simp [length_wordsFrom]

/-- The node at an address, the empty node off the program. -/
def node (ps : WProg) (i : ℕ) : WNode := ps.getD i .nil

/-- **The word of a node reads only the words before it.** -/
theorem word_eq_node (ps : WProg) (i : ℕ) :
    word val act ps i = (node ps i).read val act fun j => if j < i then word val act ps j else [] := by
  by_cases hi : i < ps.length
  · have split : ps = ps.take i ++ [ps[i]'hi] ++ ps.drop (i + 1) := by
      rw [List.append_assoc, List.singleton_append, ← List.drop_eq_getElem_cons hi, List.take_append_drop]
    have len : (ps.take i).length = i := by simp [Nat.le_of_lt hi]
    have prefixLen : i < (ps.take i ++ [ps[i]'hi]).length := by
      rw [List.length_append, len]; simp
    have hn : node ps i = ps[i]'hi := by
      unfold node
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      rfl
    calc word val act ps i = word val act (ps.take i ++ [ps[i]'hi] ++ ps.drop (i + 1)) i := by rw [← split]
      _ = word val act (ps.take i ++ [ps[i]'hi]) i := word_append val act _ _ prefixLen
      _ = (ps[i]'hi).read val act (word val act (ps.take i)) := by
          have := word_push val act (ps.take i) (ps[i]'hi)
          rwa [len] at this
      _ = _ := by
          rw [hn]
          congr 1
          funext j
          split_ifs with hj
          · have hj' : j < (ps.take i).length := by rw [len]; exact hj
            calc word val act (ps.take i) j = word val act (ps.take i ++ ([ps[i]'hi] ++ ps.drop (i + 1))) j :=
                  (word_append val act _ _ hj').symm
              _ = word val act ps j := by rw [← List.append_assoc, ← split]
          · exact word_of_length_le val act _ (by rw [len]; exact Nat.le_of_not_lt hj)
  · rw [word_of_length_le val act ps (Nat.le_of_not_lt hi)]
    unfold node
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi)]
    rfl

/-- The word at address `i` is read from its node, using the words at earlier addresses. -/
theorem word_read (ps : WProg) (i : ℕ) (n : WNode) (hn : node ps i = n) :
    word val act ps i = n.read val act fun j => if j < i then word val act ps j else [] := by
  rw [word_eq_node, hn]

/-- Append a node; returns the program and the address of the new node. -/
def push (ps : WProg) (n : WNode) : WProg × ℕ := (ps ++ [n], ps.length)

/-- The word at a newly pushed node is read from that node over the words of the old program. -/
theorem word_push_last (ps : WProg) (n : WNode) :
    word val act (push ps n).1 (push ps n).2 = n.read val act (word val act ps) := word_push val act ps n

/-- A pushed node keeps the words of the earlier nodes. -/
theorem word_push_old (ps : WProg) (n : WNode) {i : ℕ} (hi : i < ps.length) :
    word val act (push ps n).1 i = word val act ps i :=
  word_append val act ps [n] hi

/-- An extension keeps the words of the earlier nodes. -/
theorem word_ext {ps qs : WProg} (h : ∃ e, qs = ps ++ e) {i : ℕ} (hi : i < ps.length) :
    word val act qs i = word val act ps i := by
  obtain ⟨e, rfl⟩ := h
  exact word_append val act ps e hi

/-- A push extends an extension. -/
theorem ext_push {ps qs : WProg} (h : ∃ e, qs = ps ++ e) (n : WNode) : ∃ e, (push qs n).1 = ps ++ e := by
  obtain ⟨e, rfl⟩ := h
  exact ⟨e ++ [n], by simp [push]⟩

/-- An address of a word program remains an address of every extension. -/
theorem lt_length_of_ext {ps qs : WProg} (h : ∃ e, qs = ps ++ e) {i : ℕ} (hi : i < ps.length) : i < qs.length := by
  obtain ⟨e, rfl⟩ := h
  simp only [List.length_append]
  omega

/-- The address returned by a push lies in the new program. -/
theorem push_lt (ps : WProg) (n : WNode) : (push ps n).2 < (push ps n).1.length := by simp [push]

/-- An address with a non-empty node lies in the program. -/
theorem lt_length_of_node_ne {ps : WProg} {i : ℕ} (h : node ps i ≠ .nil) : i < ps.length := by
  by_contra hi
  apply h
  unfold node
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi)]
  rfl

/-! ## Lengths -/

/-- **The length of the word of a node**, independent of the values and the functions. -/
def wlen (ps : WProg) (i : ℕ) : ℕ := (word (fun _ => ()) (fun _ => id) ps i).length

/-- Reading words of matching lengths gives words of matching lengths. -/
theorem length_read {V' : Type} (val' : ℕ → V') (act' : ℕ → V' → V') (w : ℕ → List V) (w' : ℕ → List V')
    (h : ∀ j, (w j).length = (w' j).length) (n : WNode) : (n.read val act w).length = (n.read val' act' w').length := by
  cases n <;> simp [WNode.read, h]

/-- The words of a node under any two readings have one length. -/
theorem length_word_eq {V' : Type} (val' : ℕ → V') (act' : ℕ → V' → V') (ps : WProg) :
    ∀ i, (word val act ps i).length = (word val' act' ps i).length := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
      rw [word_eq_node, word_eq_node]
      refine length_read val act val' act' _ _ (fun j => ?_) _
      split_ifs with hj
      · exact ih j hj
      · rfl

/-- The word at an address has length `wlen` of that address. -/
theorem length_word (ps : WProg) (i : ℕ) : (word val act ps i).length = wlen ps i :=
  length_word_eq val act _ _ ps i

/-! ## Prefixes and suffixes -/

/-- **A prefix or a suffix of the word of a node**, written along one path: with `front`, the first `k` values;
otherwise all but the first `k` values. -/
def piece (ps : WProg) (i k : ℕ) (front : Bool) : WProg × ℕ :=
  if front && wlen ps i ≤ k then (ps, i) else
  if !front && k = 0 then (ps, i) else
  if !front && wlen ps i ≤ k then push ps .nil else
  match node ps i with
  | .nil => (ps, i)
  | .unit _ => if front then push ps .nil else (ps, i)
  | .cat l r =>
      if _hl : l < i then
        if _hr : r < i then
          if front then
            if k ≤ wlen ps l then piece ps l k true
            else
              let q := piece ps r (k - wlen ps l) true
              push q.1 (.cat l q.2)
          else
            if wlen ps l ≤ k then piece ps r (k - wlen ps l) false
            else
              let q := piece ps l k false
              push q.1 (.cat q.2 r)
        else piece ps l k front
      else
        if _hr : r < i then piece ps r k front else (ps, i)
  | .rev j =>
      if _hj : j < i then
        let q := piece ps j (wlen ps j - k) (!front)
        push q.1 (.rev q.2)
      else (ps, i)
  | .app f j =>
      if _hj : j < i then
        let q := piece ps j k front
        push q.1 (.app f q.2)
      else (ps, i)
termination_by i
decreasing_by all_goals assumption

/-- **A prefix or a suffix writes only new nodes and has the prefix or the suffix of the word.** -/
theorem piece_spec (ps : WProg) : ∀ (i k : ℕ) (front : Bool),
    (∃ extra, (piece ps i k front).1 = ps ++ extra) ∧
      ∀ {V : Type} (val : ℕ → V) (act : ℕ → V → V),
        word val act (piece ps i k front).1 (piece ps i k front).2 =
          if front then (word val act ps i).take k else (word val act ps i).drop k := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro k front
  have pushSpec : ∀ (n : WNode), (∃ extra, (push ps n).1 = ps ++ extra) := fun n => ⟨[n], rfl⟩
  have pushAfter : ∀ (q : WProg × ℕ) (n : WNode), (∃ extra, q.1 = ps ++ extra) →
      ∃ extra, (push q.1 n).1 = ps ++ extra := by
    rintro q n ⟨extra, he⟩
    exact ⟨extra ++ [n], by simp [push, he]⟩
  have keep : ∀ (q : WProg × ℕ), (∃ extra, q.1 = ps ++ extra) → ∀ {V : Type} (val : ℕ → V) (act : ℕ → V → V) j,
      j < ps.length → word val act q.1 j = word val act ps j := by
    rintro q ⟨extra, he⟩ V val act j hj
    rw [he]
    exact word_append val act ps extra hj
  rw [piece]
  by_cases h1 : (front && decide (wlen ps i ≤ k)) = true
  · simp only [h1, ↓reduceIte]
    refine ⟨⟨[], by simp⟩, fun val act => ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    obtain ⟨rfl, hk⟩ := h1
    simp [List.take_of_length_le (by rw [length_word val act]; exact hk)]
  simp only [h1, Bool.false_eq_true, ↓reduceIte]
  by_cases h2 : (!front && decide (k = 0)) = true
  · simp only [h2, ↓reduceIte]
    refine ⟨⟨[], by simp⟩, fun val act => ?_⟩
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_true_eq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    simp
  simp only [h2, Bool.false_eq_true, ↓reduceIte]
  by_cases h3 : (!front && decide (wlen ps i ≤ k)) = true
  · simp only [h3, ↓reduceIte]
    refine ⟨pushSpec _, fun val act => ?_⟩
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_true_eq] at h3
    obtain ⟨rfl, hk⟩ := h3
    rw [word_push_last]
    simp [WNode.read, List.drop_of_length_le (by rw [length_word val act]; exact hk)]
  simp only [h3, Bool.false_eq_true, ↓reduceIte]
  have notFrontLen : front = false → k ≠ 0 ∧ k < wlen ps i := by
    intro hf
    subst hf
    simp only [Bool.not_false, Bool.true_and, decide_eq_true_eq] at h2 h3
    exact ⟨h2, Nat.lt_of_not_le h3⟩
  have frontLen : front = true → k < wlen ps i := by
    intro hf
    subst hf
    simp only [Bool.true_and, decide_eq_true_eq] at h1
    exact Nat.lt_of_not_le h1
  generalize hn : node ps i = n
  have W : ∀ {V : Type} (val : ℕ → V) (act : ℕ → V → V),
      word val act ps i = n.read val act fun j => if j < i then word val act ps j else [] :=
    fun val act => word_read val act ps i n hn
  cases n with
  | nil =>
      refine ⟨⟨[], by simp⟩, fun val act => ?_⟩
      simp [W val act, WNode.read]
  | unit c =>
      have hl : wlen ps i = 1 := by rw [← length_word (fun _ => ()) (fun _ => id), W]; rfl
      cases front with
      | true =>
          simp only [↓reduceIte]
          refine ⟨pushSpec _, fun val act => ?_⟩
          have : k = 0 := by have := frontLen rfl; omega
          subst this
          rw [word_push_last]
          rfl
      | false =>
          have := notFrontLen rfl
          omega
  | cat l r =>
      have hi : i < ps.length := lt_length_of_node_ne (by rw [hn]; exact WNode.noConfusion)
      by_cases hl : l < i
      · by_cases hr : r < i
        · simp only [hl, hr, ↓reduceDIte]
          have Wlr : ∀ {V : Type} (val : ℕ → V) (act : ℕ → V → V),
              word val act ps i = word val act ps l ++ word val act ps r := fun val act => by
            simp [W val act, WNode.read, hl, hr]
          cases front with
          | true =>
              simp only [↓reduceIte]
              by_cases hkl : k ≤ wlen ps l
              · simp only [hkl, ↓reduceIte]
                obtain ⟨pre, val⟩ := ih l hl k true
                refine ⟨pre, fun v a => ?_⟩
                rw [val, Wlr]
                simp only [↓reduceIte]
                exact (List.take_append_of_le_length (by rw [length_word v a]; exact hkl)).symm
              · simp only [hkl, ↓reduceIte]
                obtain ⟨pre, val⟩ := ih r hr (k - wlen ps l) true
                refine ⟨pushAfter _ _ pre, fun v a => ?_⟩
                rw [word_push_last]
                simp only [WNode.read]
                rw [val, keep _ pre v a l (Nat.lt_trans hl hi), Wlr]
                simp only [↓reduceIte]
                rw [List.take_append, List.take_of_length_le (l := word v a ps l) (by
                  rw [length_word v a]; omega), length_word v a]
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              by_cases hkl : wlen ps l ≤ k
              · simp only [hkl, ↓reduceIte]
                obtain ⟨pre, val⟩ := ih r hr (k - wlen ps l) false
                refine ⟨pre, fun v a => ?_⟩
                rw [val, Wlr]
                simp only [Bool.false_eq_true, ↓reduceIte]
                rw [List.drop_append, List.drop_of_length_le (l := word v a ps l) (by rw [length_word v a]; exact hkl),
                  length_word v a]
                rfl
              · simp only [hkl, ↓reduceIte]
                obtain ⟨pre, val⟩ := ih l hl k false
                refine ⟨pushAfter _ _ pre, fun v a => ?_⟩
                rw [word_push_last]
                simp only [WNode.read]
                rw [val, keep _ pre v a r (Nat.lt_trans hr hi), Wlr]
                simp only [Bool.false_eq_true, ↓reduceIte]
                rw [List.drop_append, Nat.sub_eq_zero_of_le (by rw [length_word v a]; omega), List.drop_zero]
        · simp only [hl, hr, ↓reduceDIte]
          obtain ⟨pre, val⟩ := ih l hl k front
          exact ⟨pre, fun v a => by rw [val v a, W v a]; simp [WNode.read, hl, hr]⟩
      · by_cases hr : r < i
        · simp only [hl, hr, ↓reduceDIte]
          obtain ⟨pre, val⟩ := ih r hr k front
          exact ⟨pre, fun v a => by rw [val v a, W v a]; simp [WNode.read, hl, hr]⟩
        · simp only [hl, hr, ↓reduceDIte]
          refine ⟨⟨[], by simp⟩, fun v a => ?_⟩
          simp [W v a, WNode.read, hl, hr]
  | rev j =>
      by_cases hj : j < i
      · simp only [hj, ↓reduceDIte]
        obtain ⟨pre, val⟩ := ih j hj (wlen ps j - k) (!front)
        refine ⟨pushAfter _ _ pre, fun v a => ?_⟩
        rw [word_push_last]
        simp only [WNode.read]
        rw [val, W v a]
        simp only [WNode.read, hj, ↓reduceIte]
        cases front with
        | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            rw [List.take_reverse, length_word v a]
        | false =>
            simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true]
            rw [List.drop_reverse, length_word v a]
      · simp only [hj, ↓reduceDIte]
        refine ⟨⟨[], by simp⟩, fun v a => ?_⟩
        simp [W v a, WNode.read, hj]
  | app f j =>
      by_cases hj : j < i
      · simp only [hj, ↓reduceDIte]
        obtain ⟨pre, val⟩ := ih j hj k front
        refine ⟨pushAfter _ _ pre, fun v a => ?_⟩
        rw [word_push_last]
        simp only [WNode.read]
        rw [val, W v a]
        simp only [WNode.read, hj, ↓reduceIte]
        cases front <;> simp [List.map_take, List.map_drop]
      · simp only [hj, ↓reduceDIte]
        refine ⟨⟨[], by simp⟩, fun v a => ?_⟩
        simp [W v a, WNode.read, hj]

/-- **A subword**: `l` values from offset `s`. -/
def slice (ps : WProg) (i s l : ℕ) : WProg × ℕ :=
  let q := piece ps i s false
  piece q.1 q.2 l true

/-- Slicing a word program only appends nodes, and the new address evaluates to the requested slice
    of the word at `i`. -/
theorem slice_spec (ps : WProg) (i s l : ℕ) :
    (∃ extra, (slice ps i s l).1 = ps ++ extra) ∧
      ∀ {V : Type} (val : ℕ → V) (act : ℕ → V → V),
        word val act (slice ps i s l).1 (slice ps i s l).2 = ((word val act ps i).drop s).take l := by
  obtain ⟨⟨e1, h1⟩, w1⟩ := piece_spec ps i s false
  obtain ⟨⟨e2, h2⟩, w2⟩ := piece_spec (piece ps i s false).1 (piece ps i s false).2 l true
  refine ⟨⟨e1 ++ e2, by rw [slice, h2, h1, List.append_assoc]⟩, fun val act => ?_⟩
  rw [slice, w2, w1]
  rfl

/-! ## Repetition by doubling -/

/-- **A word repeated `n` times**, by doubling: the repetition of the word of `a` (at least one node is written). -/
def rep (ps : WProg) (a : ℕ) (n : ℕ) : WProg × ℕ :=
  if h : n = 0 then push ps .nil
  else
    let q := rep ps a (n / 2)
    let d := push q.1 (.cat q.2 q.2)
    if n % 2 = 0 then d else push d.1 (.cat d.2 a)
termination_by n
decreasing_by omega

/-- Repetition only appends nodes, returns an address in the program, and evaluates to the `n`-fold
    repetition of the word at `a`. -/
theorem rep_spec (ps : WProg) {a : ℕ} (ha : a < ps.length) : ∀ n,
    (∃ extra, (rep ps a n).1 = ps ++ extra) ∧ (rep ps a n).2 < (rep ps a n).1.length ∧
      ∀ {V : Type} (val : ℕ → V) (act : ℕ → V → V),
        word val act (rep ps a n).1 (rep ps a n).2 = (List.replicate n (word val act ps a)).flatten := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rw [rep]
  by_cases h : n = 0
  · subst h
    simp only [↓reduceDIte]
    refine ⟨⟨_, rfl⟩, by simp [push], fun val act => ?_⟩
    rw [word_push_last]
    rfl
  · simp only [h, ↓reduceDIte]
    obtain ⟨⟨e, he⟩, hlt, hw⟩ := ih (n / 2) (by omega)
    have hq : ∀ {V : Type} (val : ℕ → V) (act : ℕ → V → V),
        word val act (push (rep ps a (n / 2)).1 (.cat (rep ps a (n / 2)).2 (rep ps a (n / 2)).2)).1
          (push (rep ps a (n / 2)).1 (.cat (rep ps a (n / 2)).2 (rep ps a (n / 2)).2)).2 =
          (List.replicate (n / 2 * 2) (word val act ps a)).flatten := fun val act => by
      rw [word_push_last]
      simp only [WNode.read]
      rw [hw, ← List.flatten_append, ← List.replicate_add]
      congr 2
      omega
    have ha' : a < (rep ps a (n / 2)).1.length := by rw [he]; simp; omega
    have ext1 : ∃ extra,
        (push (rep ps a (n / 2)).1 (.cat (rep ps a (n / 2)).2 (rep ps a (n / 2)).2)).1 = ps ++ extra :=
      ⟨e ++ [.cat (rep ps a (n / 2)).2 (rep ps a (n / 2)).2], by simp [push, he]⟩
    split_ifs with hm
    · refine ⟨ext1, by simp [push], fun val act => ?_⟩
      rw [hq]
      congr 2
      omega
    · obtain ⟨e1, he1⟩ := ext1
      refine ⟨⟨e1 ++ [.cat (push (rep ps a (n / 2)).1 (.cat (rep ps a (n / 2)).2 (rep ps a (n / 2)).2)).2 a],
        by simp only [push] at he1 ⊢; rw [he1, List.append_assoc]⟩, by simp [push], fun val act => ?_⟩
      rw [word_push_last]
      simp only [WNode.read]
      rw [hq, he1, word_append val act ps e1 ha]
      have hn : n = n / 2 * 2 + 1 := by omega
      conv_rhs => rw [hn, List.replicate_succ', List.flatten_append, List.flatten_singleton]

end WProg

/-! ## Function programs -/

/-- **A node of a function program**: a base code, or the composite of two earlier nodes (the second applied first). -/
inductive FnNode (B : Type) where
  | base (b : B)
  | comp (a c : ℕ)

namespace FnNode

variable {B V : Type} (ι : B → V → V)

/-- The function of a node from the functions of the earlier nodes (the identity off the program). -/
def read (earlier : List (V → V)) : FnNode B → V → V
  | base b => ι b
  | comp a c => (earlier.getD a id) ∘ (earlier.getD c id)

end FnNode

section Fn

variable {B V : Type} (ι : B → V → V)

/-- The functions of all nodes after those of a prefix. -/
def fnValuesFrom : List (V → V) → List (FnNode B) → List (V → V)
  | acc, [] => acc
  | acc, n :: rest => fnValuesFrom (acc ++ [n.read ι acc]) rest

/-- **The function of a node of a function program** (the identity off the program). -/
def fnEval (fp : List (FnNode B)) (i : ℕ) : V → V := (fnValuesFrom ι [] fp).getD i id

/-- Evaluating the function program on a concatenation evaluates the two parts in turn. -/
theorem fnValuesFrom_append (acc : List (V → V)) (ps qs : List (FnNode B)) :
    fnValuesFrom ι acc (ps ++ qs) = fnValuesFrom ι (fnValuesFrom ι acc ps) qs := by
  induction ps generalizing acc with
  | nil => rfl
  | cons n rest ih => exact ih _

/-- Evaluating a function program extends the accumulator by one value per node. -/
theorem fnValuesFrom_prefix (acc : List (V → V)) (ps : List (FnNode B)) :
    ∃ t, fnValuesFrom ι acc ps = acc ++ t ∧ t.length = ps.length := by
  induction ps generalizing acc with
  | nil => exact ⟨[], by simp [fnValuesFrom], rfl⟩
  | cons n rest ih =>
      obtain ⟨t, ht, len⟩ := ih (acc ++ [n.read ι acc])
      refine ⟨n.read ι acc :: t, ?_, by simp [len]⟩
      change fnValuesFrom ι (acc ++ [n.read ι acc]) rest = _
      rw [ht, List.append_assoc, List.singleton_append]

/-- The function program has one value per node. -/
theorem length_fnValuesFrom (ps : List (FnNode B)) : (fnValuesFrom ι [] ps).length = ps.length := by
  obtain ⟨t, ht, len⟩ := fnValuesFrom_prefix ι [] ps
  rw [ht, List.nil_append, len]

/-- **Appending nodes keeps the functions of the earlier nodes.** -/
theorem fnEval_append (ps qs : List (FnNode B)) {i : ℕ} (hi : i < ps.length) :
    fnEval ι (ps ++ qs) i = fnEval ι ps i := by
  unfold fnEval
  rw [fnValuesFrom_append]
  obtain ⟨t, ht, _⟩ := fnValuesFrom_prefix ι (fnValuesFrom ι [] ps) qs
  rw [ht, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by rw [length_fnValuesFrom]; exact hi)]

/-- **The function of a pushed node.** -/
theorem fnEval_push (ps : List (FnNode B)) (n : FnNode B) :
    fnEval ι (ps ++ [n]) ps.length = n.read ι (fnValuesFrom ι [] ps) := by
  unfold fnEval
  rw [fnValuesFrom_append]
  change ((fnValuesFrom ι [] ps ++ [n.read ι (fnValuesFrom ι [] ps)]).getD ps.length id) = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [length_fnValuesFrom])]
  simp [length_fnValuesFrom]

/-- A pushed composite node evaluates to the composite of the functions at its two addresses. -/
theorem fnEval_push_comp (ps : List (FnNode B)) (a c : ℕ) :
    fnEval ι (ps ++ [.comp a c]) ps.length = fnEval ι ps a ∘ fnEval ι ps c := by
  rw [fnEval_push]
  rfl

end Fn

end SymPlGH.Algorithm.Bands
