module

public import SymPlGH.Even.Direct.Core.CoreChainOps

/-!
# The lengths of the words of a word program, as a program

Lemma 14.23: the events of a move read the lengths of the words
of the ribbons they touch. The lengths of the words of all nodes of a word program come from one pass over the nodes,
without expanding any word (`wordLens`, `wordLens_eq`): the empty word has length `0`, a letter `1`, a concatenation
the sum of the lengths of its parts and a dual the length of its word. A length is at most `2` to the power of the
number of nodes before it, so the pass is a bounded fold (`wordLensProgram_run`), and the length of the word of a ribbon is
read at its address (`macroWord_length`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct.CoreProg

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold
open SymPlGH.Record SymPlGH.Record.Direct
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run wordNodeCodeProgram wordNodeCodeProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run isNatProgram isNatProgram_run addP addP_run appP appP_run
  singleProgram singleProgram_run boundedFold boundedFold_run)

/-! ## The lengths -/

/-- The length of the word of a node from the lengths of the words of the earlier nodes. -/
def nodeLen (acc : List ℕ) : WordNode ℕ ℕ → ℕ
  | .empty => 0
  | .letter _ _ => 1
  | .cat x y => acc.getD x 0 + acc.getD y 0
  | .dual x => acc.getD x 0

/-- **The lengths of the words of a word program**, by one pass over the nodes. -/
def wordLens (ws : WordProgram) : List ℕ := ws.foldl (fun acc w => acc ++ [nodeLen acc w]) []

/-- The length at an index of the list of word lengths is the length of the word there. -/
theorem getD_map_wordLength (acc : List Word) (x : ℕ) : (acc.map List.length).getD x 0 = (acc.getD x []).length := by
  cases h : acc[x]? <;> simp [List.getD_eq_getElem?_getD, h]

/-- The length of a node read on a list of words is the node length on their lengths. -/
theorem read_length (acc : List Word) (w : WordNode ℕ ℕ) :
    (w.read fun i => acc.getD i []).length = nodeLen (acc.map List.length) w := by
  cases w with
  | empty => rfl
  | letter a o => rfl
  | cat x y => simp only [WordNode.read, nodeLen, List.length_append, getD_map_wordLength]
  | dual x => simp only [WordNode.read, nodeLen, WordNode.dualWord, List.length_map, List.length_reverse,
      getD_map_wordLength]

/-- The lengths of the words read from a program are computed by folding the node length. -/
theorem readsFrom_lengths (ws : WordProgram) : ∀ acc : List Word,
    (WordProgram.readsFrom acc ws).map List.length =
      ws.foldl (fun a w => a ++ [nodeLen a w]) (acc.map List.length) := by
  induction ws with
  | nil => intro acc; rfl
  | cons w ws ih =>
      intro acc
      rw [WordProgram.readsFrom, ih, List.foldl_cons]
      congr 1
      rw [List.map_append, List.map_singleton, read_length]

/-- **The lengths are those of the expanded words.** -/
theorem wordLens_eq (ws : WordProgram) : wordLens ws = ws.reads.map List.length := by
  rw [wordLens, WordProgram.reads, readsFrom_lengths]
  rfl

/-- The length of the word at an address. -/
theorem word_length (ws : WordProgram) (a : ℕ) : (ws.word a).length = (wordLens ws).getD a 0 := by
  rw [wordLens_eq, WordProgram.word, getD_map_wordLength]

/-- **The length of the word of a ribbon**, read at its address. -/
theorem macroWord_length (m : Macro) (e : ℕ) : (macroWord m e).length = (wordLens m.1).getD (m.address e) 0 :=
  word_length m.1 _

/-! ## The bound of the lengths -/

/-- An entry with default zero of a list bounded by `B` is at most `B`. -/
theorem getD_le_of_forall {acc : List ℕ} {B : ℕ} (h : ∀ x ∈ acc, x ≤ B) (j : ℕ) : acc.getD j 0 ≤ B := by
  rw [List.getD_eq_getElem?_getD]
  cases hj : acc[j]? with
  | none => simp
  | some x => exact h x (List.mem_of_getElem? hj)

/-- The node length on lengths bounded by `B` is at most `2 B`. -/
theorem nodeLen_le {acc : List ℕ} {B : ℕ} (h : ∀ x ∈ acc, x ≤ B) (w : WordNode ℕ ℕ) (one : 1 ≤ B) :
    nodeLen acc w ≤ 2 * B := by
  cases w with
  | empty => simp [nodeLen]
  | letter a o => simp only [nodeLen]; omega
  | cat x y =>
      have := getD_le_of_forall h x
      have := getD_le_of_forall h y
      simp only [nodeLen]
      omega
  | dual x =>
      have := getD_le_of_forall h x
      simp only [nodeLen]
      omega

/-- Every length after `k` nodes is at most `2 ^ k`. -/
theorem foldl_lens_le : ∀ (ws : WordProgram) (acc : List ℕ), (∀ x ∈ acc, x ≤ 2 ^ acc.length) →
    (∀ x ∈ ws.foldl (fun a w => a ++ [nodeLen a w]) acc, x ≤ 2 ^ (acc.length + ws.length)) ∧
      (ws.foldl (fun a w => a ++ [nodeLen a w]) acc).length = acc.length + ws.length
  | [], acc, h => by simpa using h
  | w :: ws, acc, h => by
      rw [List.foldl_cons]
      have h' : ∀ x ∈ acc ++ [nodeLen acc w], x ≤ 2 ^ (acc ++ [nodeLen acc w]).length := by
        intro x hx
        rw [List.length_append, List.length_singleton, pow_succ]
        rcases List.mem_append.mp hx with hx | hx
        · have := h x hx
          have : 1 ≤ 2 ^ acc.length := Nat.one_le_two_pow
          nlinarith
        · rw [List.mem_singleton] at hx
          rw [hx, mul_comm]
          exact nodeLen_le h w Nat.one_le_two_pow
      obtain ⟨hle, hlen⟩ := foldl_lens_le ws _ h'
      have e : (acc ++ [nodeLen acc w]).length + ws.length = acc.length + (w :: ws).length := by
        rw [List.length_append, List.length_singleton, List.length_cons]
        omega
      rw [e] at hle hlen
      exact ⟨hle, hlen⟩

/-! ## The program -/

/-- **One step of the pass of the lengths**: the length of the next node appended. -/
def lensStepP : Program (List ℕ × WordNode ℕ ℕ) (List ℕ) (prodBitEncoding nsB wordNodeBits) nsB :=
  let acc : Program (List ℕ × WordNode ℕ ℕ) (List ℕ) (prodBitEncoding nsB wordNodeBits) nsB :=
    projectFirst nsB wordNodeBits
  let code : Program (List ℕ × WordNode ℕ ℕ) (ℕ × ℕ × ℕ) (prodBitEncoding nsB wordNodeBits)
      (prodBitEncoding NB (prodBitEncoding NB NB)) :=
    wordNodeCodeProgram.comp (projectSecond nsB wordNodeBits)
  let tag := (projectFirst NB _).comp code
  let x := (projectFirst NB NB).comp ((projectSecond NB _).comp code)
  let y := (projectSecond NB NB).comp ((projectSecond NB _).comp code)
  appP acc (singleProgram (ifProgram (isNatProgram tag 3) (addP (getDP x acc 0) (getDP y acc 0))
    (ifProgram (isNatProgram tag 4) (getDP x acc 0) (ifProgram (isNatProgram tag 0) (natProgram 0) (natProgram 1)))))

/-- Running the program `lensStepP` on `(acc, w)` returns `acc ++ [nodeLen acc w]`. -/
theorem lensStepP_run (acc : List ℕ) (w : WordNode ℕ ℕ) : lensStepP.run (acc, w) = acc ++ [nodeLen acc w] := by
  rcases w with _ | ⟨a, _ | _⟩ | ⟨x, y⟩ | x <;>
    simp [lensStepP, nodeLen, wordNodeCode, isNatProgram_run, getDP_run]

/-- Folding the length step program is folding the node length. -/
theorem lensStep_foldl : ∀ (ws : WordProgram) (acc : List ℕ),
    ws.foldl (fun s x => lensStepP.run (s, x)) acc = ws.foldl (fun a w => a ++ [nodeLen a w]) acc
  | [], _ => rfl
  | w :: ws, acc => by
      rw [List.foldl_cons, List.foldl_cons, lensStepP_run]
      exact lensStep_foldl ws _

/-- **The pass of the lengths**, a bounded fold. -/
def wordLensProgram : Program WordProgram (List ℕ) WPB nsB :=
  (boundedFold nsB wordNodeBits lensStepP [] 8 2).comp ((constant _ nsB []).fanout (Program.identity _))

/-- **The program computes the lengths of the words** of every word program. -/
theorem wordLensProgram_run (ws : WordProgram) : wordLensProgram.run ws = wordLens ws := by
  simp only [wordLensProgram, Program.comp_run, Program.fanout_run, constant_run, Program.identity_run]
  rw [boundedFold_run, lensStep_foldl]
  · rfl
  intro consumed remaining hsplit
  rw [stateAfter, lensStep_foldl]
  obtain ⟨hle, hlen⟩ := foldl_lens_le consumed [] (by simp)
  simp only [List.length_nil, Nat.zero_add] at hle hlen
  have hn : ws.length ≤ (prodBitEncoding nsB (listBitEncoding wordNodeBits)).size ([], ws) := by
    have e := prodBitEncoding_size nsB (listBitEncoding wordNodeBits) ([], ws)
    have : ws.length ≤ (listBitEncoding wordNodeBits).size ws := length_le_listBitEncodingSize wordNodeBits ws
    dsimp only at e
    omega
  generalize (prodBitEncoding nsB (listBitEncoding wordNodeBits)).size ([], ws) = n at hn ⊢
  generalize hst : consumed.foldl (fun a w => a ++ [nodeLen a w]) [] = st at hle hlen ⊢
  have hc : consumed.length ≤ ws.length := by rw [hsplit]; simp
  have hs : nsB.size st ≤ 2 * (st.length * ((consumed.length + 1) + 1) + 1) :=
    listBitEncoding_size_le NB st (consumed.length + 1) fun x hx => by
      rw [natBitEncoding_size_eq_natSize]
      exact Nat.size_le.mpr (lt_of_le_of_lt (hle x hx) (Nat.pow_lt_pow_right (by norm_num) (by omega)))
  rw [hlen] at hs
  have hcn : consumed.length ≤ n := by omega
  have : 2 * (consumed.length * (consumed.length + 1 + 1) + 1) ≤ 8 * (n + 1) ^ 2 := by nlinarith
  omega

end SymPlGH.Record.Direct.CoreProg
