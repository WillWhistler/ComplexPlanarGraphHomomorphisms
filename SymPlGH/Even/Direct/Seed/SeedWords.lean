module

public import SymPlGH.Even.Direct.Program

/-!
# Spelling a word in the word program

Lemma 14.23 (the word program is a list of word
constructors, letter, `Cat`, `Dual`, empty). The seed writes every fixed word it needs once,
letter by letter: `spell p w` appended at the address `p` ends with the address `p + 2|w|` of the
word `w` (`word_spell`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- The nodes spelling `w` from the address `p`: the first letter, the rest, and their
concatenation. -/
def spell : ℕ → Word → WordProgram
  | _, [] => [.empty]
  | p, a :: w => .letter a.1 a.2 :: (spell (p + 1) w ++ [.cat p (p + 1 + 2 * w.length)])

/-- Spelling a word adds two nodes per letter plus one. -/
theorem spell_length : ∀ (p : ℕ) (w : Word), (spell p w).length = 2 * w.length + 1
  | _, [] => rfl
  | p, a :: w => by
      simp only [spell,List.length_cons,List.length_append,spell_length (p + 1) w,List.length_nil]
      ring

/-- Appending one node reads it at the end. -/
theorem word_snoc (ws : WordProgram) (n : WordNode ℕ ℕ) : (ws ++ [n]).word ws.length = n.read ws.word := by
  unfold WordProgram.word WordProgram.reads
  rw [WordProgram.readsFrom_append]
  simp only [WordProgram.readsFrom]
  have len : (WordProgram.readsFrom [] ws).length = ws.length := by
    rw [WordProgram.length_readsFrom]; simp
  rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (le_of_eq len),len,Nat.sub_self]
  simp only [List.getElem?_cons_zero,Option.getD_some]

/-- **The spelled word** (Section 14): after `spell ws.length w` the address `ws.length + 2|w|`
reads `w`. -/
theorem word_spell : ∀ (w : Word) (ws : WordProgram), (ws ++ spell ws.length w).word (ws.length + 2 * w.length) = w
  | [], ws => by
      simp only [spell,List.length_nil,mul_zero,add_zero]
      rw [word_snoc]
      rfl
  | a :: w, ws => by
      have ih := word_spell w (ws ++ [.letter a.1 a.2])
      simp only [List.length_append,List.length_singleton] at ih
      set ws2 := ws ++ [WordNode.letter a.1 a.2] ++ spell (ws.length + 1) w with h2
      have len2 : ws2.length = ws.length + 1 + 2 * w.length + 1 := by
        rw [h2]; simp [spell_length]; omega
      have eq : ws ++ spell ws.length (a :: w) = ws2 ++ [WordNode.cat ws.length (ws.length + 1 + 2 * w.length)] := by
        simp [spell,h2]
      rw [eq,show ws.length + 2 * (a :: w).length = ws2.length by rw [len2]; simp; ring,word_snoc]
      simp only [WordNode.read]
      have first : ws2.word ws.length = [a] := by
        rw [h2,WordProgram.word_append (ws ++ [WordNode.letter a.1 a.2]) _ (by simp),word_snoc]
        rfl
      have second : ws2.word (ws.length + 1 + 2 * w.length) = w := by
        rw [h2]
        exact ih
      rw [first,second]
      rfl

/-- Spell a list of words one after the other from the address `p`. -/
def spellAll : ℕ → List Word → WordProgram
  | _, [] => []
  | p, w :: ws => spell p w ++ spellAll (p + 2 * w.length + 1) ws

/-- The address of the `k`-th word of a list spelled from `p`. -/
def spellAddr : ℕ → List Word → ℕ → ℕ
  | p, [], _ => p
  | p, w :: _, 0 => p + 2 * w.length
  | p, w :: ws, k + 1 => spellAddr (p + 2 * w.length + 1) ws k

/-- Spelling a list of words adds the nodes of each. -/
theorem spellAll_length : ∀ (p : ℕ) (ws : List Word), (spellAll p ws).length = (ws.map fun w => 2 * w.length + 1).sum
  | _, [] => rfl
  | p, w :: ws => by
      simp only [spellAll,List.length_append,spell_length,spellAll_length,List.map_cons,List.sum_cons]

/-- The spelling address of a word lies inside the extended program. -/
theorem spellAddr_lt : ∀ (prog : WordProgram) (ws : List Word) (k : ℕ), k < ws.length →
    spellAddr prog.length ws k < (prog ++ spellAll prog.length ws).length
  | prog, w :: ws, 0, _ => by
      simp only [spellAddr,List.length_append,spellAll,spell_length]
      omega
  | prog, w :: ws, k + 1, hk => by
      have := spellAddr_lt (prog ++ spell prog.length w) ws k (by simpa using hk)
      simp only [List.length_append,spell_length,← Nat.add_assoc] at this
      simp only [spellAddr,spellAll,List.length_append,spell_length,← Nat.add_assoc] at this ⊢
      omega

/-- **The spelled list** (for Lemma 14.13): the `k`-th word of a list spelled after `prog` is read at its
address. -/
theorem word_spellAll : ∀ (prog : WordProgram) (ws : List Word) (k : ℕ) (hk : k < ws.length),
    (prog ++ spellAll prog.length ws).word (spellAddr prog.length ws k) = ws[k]
  | prog, w :: ws, 0, _ => by
      simp only [spellAll,spellAddr,← List.append_assoc]
      rw [WordProgram.word_append _ _ (by simp [spell_length])]
      exact word_spell w prog
  | prog, w :: ws, k + 1, hk => by
      have ih := word_spellAll (prog ++ spell prog.length w) ws k (by simpa using hk)
      simp only [List.length_append,spell_length] at ih
      simp only [spellAll,spellAddr,← List.append_assoc,List.getElem_cons_succ]
      convert ih using 3

end SymPlGH.Record.Direct
