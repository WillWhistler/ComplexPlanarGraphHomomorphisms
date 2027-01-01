module

public import SymPlGH.Even.Direct.Program

/-!
# The program of a closed record with its wire types spelled out

The strings of a record are words of wire types, and each wire type `c` of the kit is a based string `wl c` of
letters (Lemma 14.13). The expansion `D⁺` of the closed diagram (the paragraph 'The expansion of the closed diagram'
of Section 14.10) replaces a passage for a string by the passages of its single wires, so it is read over the program
in which every letter `(c, o)` is the string `wl c`, or its genuine dual for `o = true` (`flatWord`).

`flat wl ws` is that program: a preamble that spells every string `wl c` of a wire type `c` occurring in `ws`, then the
nodes of `ws`, each at its address shifted by the length of the preamble (`flatOff wl ws`): a letter becomes the
string of its wire type (or its dual), a concatenation and a dual are kept. The word at a shifted address is the word
of `ws` with its letters spelled out (`word_flat`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner

variable (wl : ℕ → Word)

/-! ## Spelled words -/

/-- **A word with its wire types spelled out**: each letter `(c, o)` replaced by the string `wl c`, or its genuine
dual for `o = true`. -/
def flatLetter (x : Letter) : Word := if x.2 then WordNode.dualWord (wl x.1) else wl x.1

/-- The word with its wire types spelled out. -/
def flatWord (w : Word) : Word := w.flatMap (flatLetter wl)

@[simp] theorem flatWord_nil : flatWord wl [] = [] := rfl

@[simp] theorem flatWord_cons (x : Letter) (w : Word) : flatWord wl (x :: w) = flatLetter wl x ++ flatWord wl w := by
  simp [flatWord]

@[simp] theorem flatWord_append (u v : Word) : flatWord wl (u ++ v) = flatWord wl u ++ flatWord wl v := by
  simp [flatWord]

theorem dualWord_dualWord' (w : Word) : WordNode.dualWord (WordNode.dualWord w) = w := by
  simp [WordNode.dualWord, List.map_reverse, Function.comp_def]

theorem flatLetter_dual (x : Letter) : flatLetter wl (x.1, !x.2) = WordNode.dualWord (flatLetter wl x) := by
  obtain ⟨c, o⟩ := x
  cases o <;> simp [flatLetter, dualWord_dualWord']

/-- **Spelling commutes with the genuine dual.** -/
theorem flatWord_dualWord (w : Word) : flatWord wl (WordNode.dualWord w) = WordNode.dualWord (flatWord wl w) := by
  induction w with
  | nil => rfl
  | cons x w ih =>
      have h : WordNode.dualWord (x :: w) = WordNode.dualWord w ++ [(x.1, !x.2)] := by
        simp [WordNode.dualWord]
      rw [h, flatWord_append, ih, flatWord_cons, flatWord_cons, flatWord_nil, List.append_nil, flatLetter_dual,
        WordNode.dualWord_append]

/-! ## The spelling of one string -/

/-- **The nodes that spell a word**, starting at the address `b`: the empty word, then for every further letter (from
the last one) the letter and its concatenation with the word spelled so far; the last node, at `b + 2 |w|`, reads
`w`. -/
def spell (b : ℕ) : Word → WordProgram
  | [] => [.empty]
  | x :: w => spell b w ++ [.letter x.1 x.2, .cat (b + 2 * w.length + 1) (b + 2 * w.length)]

theorem length_spell (b : ℕ) (w : Word) : (spell b w).length = 2 * w.length + 1 := by
  induction w with
  | nil => rfl
  | cons x w ih => simp [spell, ih]; omega

theorem getD_append_left' (A B : List Word) {i : ℕ} (h : i < A.length) : (A ++ B).getD i [] = A.getD i [] := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_append_right' (A B : List Word) (i : ℕ) : (A ++ B).getD (A.length + i) [] = B.getD i [] := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
  simp

/-- **The spelling of a word reads the word at its last node.** -/
theorem readsFrom_spell (acc : List Word) (w : Word) :
    ∃ M : List Word, WordProgram.readsFrom acc (spell acc.length w) = acc ++ M ∧ M.length = 2 * w.length + 1 ∧
      (acc ++ M).getD (acc.length + 2 * w.length) [] = w := by
  induction w with
  | nil =>
      refine ⟨[[]], rfl, rfl, ?_⟩
      simp
  | cons x w ih =>
      obtain ⟨M, hM, hl, hw⟩ := ih
      refine ⟨M ++ [[(x.1, x.2)], [(x.1, x.2)] ++ w], ?_, ?_, ?_⟩
      · rw [spell, WordProgram.readsFrom_append, hM]
        simp only [WordProgram.readsFrom, WordNode.read, List.append_assoc, List.cons_append, List.nil_append]
        have e1 : (acc ++ (M ++ [[(x.1, x.2)]])).getD (acc.length + 2 * w.length + 1) [] = [(x.1, x.2)] := by
          rw [← List.append_assoc, show acc.length + 2 * w.length + 1 = (acc ++ M).length + 0 by simp [hl]; omega,
            getD_append_right']
          rfl
        have e2 : (acc ++ (M ++ [[(x.1, x.2)]])).getD (acc.length + 2 * w.length) [] = w := by
          rw [← List.append_assoc, getD_append_left' _ _ (by simp [hl])]
          exact hw
        rw [e1, e2]
        simp
      · simp [hl]; omega
      · rw [show acc.length + 2 * (x :: w).length = (acc ++ M).length + 1 by simp [hl]; omega, ← List.append_assoc,
          getD_append_right']
        rfl

/-! ## The preamble -/

/-- **The preamble from the address `b`**: the spellings of the strings of the listed wire types, one after the
other. -/
def preamble (b : ℕ) : List ℕ → WordProgram
  | [] => []
  | c :: cs => spell b (wl c) ++ preamble (b + 2 * (wl c).length + 1) cs

/-- **The address of the spelled string of a wire type** in the preamble from `b`: the last node of its first
spelling, the address `0` (the empty word) for a wire type that is not listed. -/
def blockAddr (b : ℕ) : List ℕ → ℕ → ℕ
  | [], _ => 0
  | c' :: cs, c => if c' = c then b + 2 * (wl c').length else blockAddr (b + 2 * (wl c').length + 1) cs c

theorem readsFrom_preamble (acc : List Word) (cs : List ℕ) :
    ∃ M : List Word, WordProgram.readsFrom acc (preamble wl acc.length cs) = acc ++ M ∧
      ∀ c ∈ cs, acc.length ≤ blockAddr wl acc.length cs c ∧ blockAddr wl acc.length cs c < (acc ++ M).length ∧
        (acc ++ M).getD (blockAddr wl acc.length cs c) [] = wl c := by
  induction cs generalizing acc with
  | nil => exact ⟨[], by simp [preamble, WordProgram.readsFrom], fun _ h => absurd h List.not_mem_nil⟩
  | cons c cs ih =>
      obtain ⟨M, hM, hl, hw⟩ := readsFrom_spell acc (wl c)
      obtain ⟨M', hM', hc⟩ := ih (acc ++ M)
      have hlen : (acc ++ M).length = acc.length + 2 * (wl c).length + 1 := by simp [hl]; omega
      rw [hlen] at hM' hc
      refine ⟨M ++ M', ?_, fun c' hc' => ?_⟩
      · rw [preamble, WordProgram.readsFrom_append, hM, hM', List.append_assoc]
      · unfold blockAddr
        by_cases e : c = c'
        · subst e
          simp only [↓reduceIte]
          refine ⟨by omega, by simp only [List.length_append] at hlen ⊢; omega, ?_⟩
          rw [← List.append_assoc, getD_append_left' _ _ (by simp [hl])]
          exact hw
        · simp only [e, ↓reduceIte]
          have hm : c' ∈ cs := (List.mem_cons.mp hc').resolve_left (Ne.symm e)
          obtain ⟨h1, h2, h3⟩ := hc c' hm
          refine ⟨by omega, by rw [← List.append_assoc]; exact h2, ?_⟩
          rw [← List.append_assoc]
          exact h3

/-! ## The spelled program -/

/-- The wire types of the letters of a program. -/
def letterTypes (ws : WordProgram) : List ℕ :=
  ws.filterMap fun n => match n with
    | .letter c _ => some c
    | _ => none

theorem mem_letterTypes {ws : WordProgram} {c : ℕ} {o : Bool} (h : WordNode.letter c o ∈ ws) : c ∈ letterTypes ws :=
  List.mem_filterMap.mpr ⟨_, h, rfl⟩

/-- **The length of the preamble of a program**: the empty node and the spellings of its wire types. -/
def flatOff (ws : WordProgram) : ℕ := 1 + (preamble wl 1 (letterTypes ws)).length

/-- The node of a program in the spelled program: a letter the spelled string of its wire type (concatenated with the
empty word at address `0`) or its dual, a concatenation and a dual at the shifted addresses. -/
def flatNode (ws : WordProgram) : WordNode ℕ ℕ → WordNode ℕ ℕ
  | .empty => .empty
  | .letter c o => if o then .dual (blockAddr wl 1 (letterTypes ws) c) else .cat (blockAddr wl 1 (letterTypes ws) c) 0
  | .cat i j => .cat (flatOff wl ws + i) (flatOff wl ws + j)
  | .dual i => .dual (flatOff wl ws + i)

/-- **The program with its wire types spelled out**: the empty word, the spellings of the strings of its wire types,
then its nodes at their shifted addresses. -/
def flat (ws : WordProgram) : WordProgram :=
  (WordNode.empty :: preamble wl 1 (letterTypes ws)) ++ ws.map (flatNode wl ws)

theorem length_flat (ws : WordProgram) : (flat wl ws).length = flatOff wl ws + ws.length := by
  simp [flat, flatOff]; omega

theorem readsFrom_flatNodes (ws : WordProgram) (P : List Word) (hP : P.length = flatOff wl ws)
    (h0 : P.getD 0 [] = [])
    (hc : ∀ c ∈ letterTypes ws, blockAddr wl 1 (letterTypes ws) c < P.length ∧
      P.getD (blockAddr wl 1 (letterTypes ws) c) [] = wl c)
    (nodes : WordProgram) (hnodes : ∀ n ∈ nodes, n ∈ ws) (acc : List Word) :
    WordProgram.readsFrom (P ++ acc.map (flatWord wl)) (nodes.map (flatNode wl ws)) =
      P ++ (WordProgram.readsFrom acc nodes).map (flatWord wl) := by
  induction nodes generalizing acc with
  | nil => rfl
  | cons n rest ih =>
      have hget : ∀ i, (P ++ acc.map (flatWord wl)).getD (flatOff wl ws + i) [] = flatWord wl (acc.getD i []) := by
        intro i
        rw [← hP, getD_append_right', List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases acc[i]? <;> rfl
      have hstep : (flatNode wl ws n).read (fun i => (P ++ acc.map (flatWord wl)).getD i []) =
          flatWord wl (n.read fun i => acc.getD i []) := by
        cases n with
        | empty => rfl
        | letter c o =>
            obtain ⟨hlt, hw⟩ := hc c (mem_letterTypes (hnodes _ (List.mem_cons_self ..)))
            cases o
            · simp only [flatNode, Bool.false_eq_true, ↓reduceIte, WordNode.read]
              rw [getD_append_left' _ _ hlt, hw, getD_append_left' _ _ (by rw [hP]; unfold flatOff; omega), h0]
              simp [flatLetter]
            · simp only [flatNode, ↓reduceIte, WordNode.read]
              rw [getD_append_left' _ _ hlt, hw]
              simp [flatLetter]
        | cat i j => simp only [flatNode, WordNode.read, hget, flatWord_append]
        | dual i => simp only [flatNode, WordNode.read, hget, flatWord_dualWord]
      simp only [List.map_cons, WordProgram.readsFrom]
      rw [hstep, show P ++ acc.map (flatWord wl) ++ [flatWord wl (n.read fun i => acc.getD i [])] =
        P ++ (acc ++ [n.read fun i => acc.getD i []]).map (flatWord wl) by simp]
      exact ih (fun m hm => hnodes m (List.mem_cons_of_mem _ hm)) _

/-- **The address of a node of a program in the spelled program.** -/
def flatAddr (ws : WordProgram) (i : ℕ) : ℕ := flatOff wl ws + i

/-- **The words of the spelled program**: at the address shifted by the preamble, the word of the program with its
wire types spelled out. -/
theorem word_flat (ws : WordProgram) (i : ℕ) :
    (flat wl ws).word (flatOff wl ws + i) = flatWord wl (ws.word i) := by
  obtain ⟨M, hM, hc⟩ := readsFrom_preamble wl [[]] (letterTypes ws)
  have hlenM : ([[]] ++ M).length = flatOff wl ws := by
    have := WordProgram.length_readsFrom [[]] (preamble wl 1 (letterTypes ws))
    rw [show ([[]] : List Word).length = 1 from rfl] at hM
    rw [hM] at this
    rw [this]
    simp [flatOff]
  have hpre : WordProgram.readsFrom [] (WordNode.empty :: preamble wl 1 (letterTypes ws)) = [[]] ++ M := hM
  have key := readsFrom_flatNodes wl ws ([[]] ++ M) hlenM rfl (fun c h => ⟨(hc c h).2.1, (hc c h).2.2⟩)
    ws (fun _ h => h) []
  unfold WordProgram.word WordProgram.reads
  rw [flat, WordProgram.readsFrom_append, hpre, show ([[]] ++ M) = ([[]] ++ M) ++ ([] : List Word).map (flatWord wl)
    by simp, key, ← hlenM, getD_append_right', List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_map]
  cases (WordProgram.readsFrom [] ws)[i]? <;> rfl

/-- **The words of the spelled program at the addresses of the program**: each letter `(c, o)` the string `wl c`, or
its genuine dual for `o = true`. -/
theorem word_flatAddrAt (ws : WordProgram) (i : ℕ) :
    (flat wl ws).word (flatAddr wl ws i) = (ws.word i).flatMap (flatLetter wl) :=
  word_flat wl ws i

/-- The spelled program begins with the program's nodes shifted: its length. -/
theorem flatAddr_lt (ws : WordProgram) {i : ℕ} (h : i < ws.length) : flatAddr wl ws i < (flat wl ws).length := by
  rw [length_flat]; unfold flatAddr; omega

end SymPlGH.Paper.Section14Record
