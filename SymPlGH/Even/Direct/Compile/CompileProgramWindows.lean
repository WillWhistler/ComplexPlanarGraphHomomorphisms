module

public import SymPlGH.Even.Direct.Compile.CompileProgramElim

/-!
# Windows of the words of a word program

Lemma 14.34 (the occurrences of kind `F` lie on boundedly many letters) and Lemmas 14.23 and 14.37.
The expansions of a word program are exponential, but the
compilation reads only bounded information on them: the first `b` letters, the last `b` letters
(reversed) and whether the word has at most `b` letters (`winfo`). This window of a node is computed
from the windows of the nodes it refers to (`wstep`, `wstep_winfo`), so one pass over the program
gives the windows of all nodes (`windowsOf`, `windowsOf_getD`). A word with at most `b` letters is
its window (`boundedWord`), and the first letter of a word is the head of its window when `b ≥ 1`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.CompileProg

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct

/-- The window of a word: its first `b` letters, its last `b` letters in reverse order, and whether it
has at most `b` letters. -/
abbrev WInfo := Word × Word × Bool

/-- The flip of the orientation of a letter. -/
abbrev flipL := @SymPlGH.Record.Direct.dualLetter

/-- **The window of a word.** -/
def winfo (b : ℕ) (w : Word) : WInfo := (w.take b,w.reverse.take b,decide (w.length ≤ b))

/-- The dual word is the reversed word with flipped letters. -/
theorem dualWord_eq (w : Word) : WordNode.dualWord w = w.reverse.map flipL := rfl

/-- The window information of a dual word is the flipped window information with its two ends
exchanged. -/
theorem winfo_dual (b : ℕ) (w : Word) :
    winfo b (WordNode.dualWord w) = ((winfo b w).2.1.map flipL,(winfo b w).1.map flipL,(winfo b w).2.2) := by
  simp [winfo, dualWord_eq, List.map_take, List.map_reverse]

/-- The window of a node from the windows of the nodes it refers to. -/
def wstep (b : ℕ) (get : ℕ → WInfo) : WordNode ℕ ℕ → WInfo
  | .empty => ([],[],true)
  | .letter a o => ([(a,o)].take b,[(a,o)].take b,decide (1 ≤ b))
  | .cat x y =>
    ((if (get x).2.2 then ((get x).1 ++ (get y).1).take b else (get x).1),
      (if (get y).2.2 then ((get y).2.1 ++ (get x).2.1).take b else (get y).2.1),
      ((get x).2.2 && (get y).2.2 && decide ((get x).1.length + (get y).1.length ≤ b)))
  | .dual x => ((get x).2.1.map flipL,(get x).1.map flipL,(get x).2.2)

/-- Taking `b` letters of `u` followed by `b` letters of `v` is taking `b` letters of `u ++ v` when
`u` is short. -/
theorem take_append_of_short {α : Type} {b : ℕ} {u : List α} (hu : u.length ≤ b) (v : List α) :
    (u ++ v.take b).take b = (u ++ v).take b := by
  rw [List.take_append, List.take_append, List.take_take]
  congr 2
  omega

/-- Taking `b` letters of `u ++ v` is taking `b` letters of `u` when `u` is long. -/
theorem take_append_of_long {α : Type} {b : ℕ} {u : List α} (hu : ¬ u.length ≤ b) (v : List α) :
    (u ++ v).take b = u.take b := by
  rw [List.take_append_of_le_length (by omega)]

/-- **The window of a node is computed from the windows of its references.** -/
theorem wstep_winfo (b : ℕ) (word : ℕ → Word) (n : WordNode ℕ ℕ) :
    wstep b (fun i => winfo b (word i)) n = winfo b (n.read word) := by
  cases n with
  | empty => simp [wstep, winfo, WordNode.read]
  | letter a o => simp [wstep, winfo, WordNode.read]
  | cat x y =>
    simp only [wstep, winfo, WordNode.read, List.reverse_append, List.length_append]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · by_cases hx : (word x).length ≤ b
      · simp only [hx, decide_true, ↓reduceIte, List.take_of_length_le hx]
        exact take_append_of_short hx _
      · simp only [hx, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact (take_append_of_long hx _).symm
    · by_cases hy : (word y).length ≤ b
      · have hy' : (word y).reverse.length ≤ b := by simpa using hy
        simp only [hy, decide_true, ↓reduceIte, List.take_of_length_le hy']
        exact take_append_of_short hy' _
      · have hy' : ¬ (word y).reverse.length ≤ b := by simpa using hy
        simp only [hy, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact (take_append_of_long hy' _).symm
    · by_cases hx : (word x).length ≤ b
      · by_cases hy : (word y).length ≤ b
        · simp [hx, hy, List.take_of_length_le hx, List.take_of_length_le hy]
        · simp only [hx, hy, decide_true, decide_false, Bool.true_and, Bool.false_and]
          symm
          simp only [decide_eq_false_iff_not]
          omega
      · simp only [hx, decide_false, Bool.false_and]
        symm
        simp only [decide_eq_false_iff_not]
        omega
  | dual x =>
    simp only [wstep, WordNode.read]
    rw [winfo_dual]

/-- Reading the window information at an index is the window information of the word there. -/
theorem getD_map_winfo (b : ℕ) (l : List Word) (i : ℕ) :
    (l.map (winfo b)).getD i (winfo b []) = winfo b (l.getD i []) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? <;> rfl

/-- One step of the pass over a word program: append the window of the next node. -/
def windowsStep (b : ℕ) (acc : List WInfo) (n : WordNode ℕ ℕ) : List WInfo :=
  acc ++ [wstep b (fun i => acc.getD i (winfo b [])) n]

/-- **The windows of all nodes of a word program.** -/
def windowsOf (b : ℕ) (ws : WordProgram) : List WInfo := ws.foldl (windowsStep b) []

/-- Folding the window step computes the window information of the words of the program. -/
theorem windows_foldl (b : ℕ) : ∀ (ws : WordProgram) (acc : List Word),
    ws.foldl (windowsStep b) (acc.map (winfo b)) = (WordProgram.readsFrom acc ws).map (winfo b)
  | [], acc => rfl
  | n :: ws, acc => by
    rw [List.foldl_cons, WordProgram.readsFrom, ← windows_foldl b ws]
    congr 1
    simp only [windowsStep, List.map_append, List.map_cons, List.map_nil]
    congr 2
    rw [← wstep_winfo]
    congr 1
    funext i
    exact getD_map_winfo b acc i

/-- **The window of every node of a word program** (the window of the empty word off the program). -/
theorem windowsOf_getD (b : ℕ) (ws : WordProgram) (i : ℕ) :
    (windowsOf b ws).getD i (winfo b []) = winfo b (ws.word i) := by
  have h := windows_foldl b ws []
  simp only [List.map_nil] at h
  unfold windowsOf WordProgram.word WordProgram.reads
  rw [h, getD_map_winfo]

/-- The word of a window, when it has at most `b` letters. -/
def boundedWord (i : WInfo) : Option Word := if i.2.2 then some i.1 else none

/-- The bounded word read from the window information is the word when it fits the bound and nothing
otherwise. -/
theorem boundedWord_winfo (b : ℕ) (w : Word) :
    boundedWord (winfo b w) = if w.length ≤ b then some w else none := by
  unfold boundedWord winfo
  by_cases h : w.length ≤ b
  · simp [h, List.take_of_length_le h]
  · simp [h]

/-- For `b ≥ 1`, the first letter read from the window information is the first letter of the word. -/
theorem headD_winfo {b : ℕ} (hb : 1 ≤ b) (w : Word) (d : Letter) : ((winfo b w).1).headD d = w.headD d := by
  unfold winfo
  cases w with
  | nil => simp
  | cons a w =>
    obtain ⟨b',rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1,by omega⟩
    rfl

end SymPlGH.Record.Direct.CompileProg
