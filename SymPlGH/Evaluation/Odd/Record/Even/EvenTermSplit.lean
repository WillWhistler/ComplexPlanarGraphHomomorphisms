module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenProgramBasics

/-!
# Splitting the postfix tokens of a binary node

See Section 14. The terms of the evaluator (the compressed expression, the selected
words over the decorated program) are written as postfix tokens: a leaf token (possibly followed by continuation
tokens, the letters of a selection), or the tokens of two terms followed by a binary token. The tokens of the two
children of a binary node are found by one scan of the stack depth: the second child starts at the last token read
with exactly one complete term on the stack (`splitScan_append`). The scan is a fold with three numbers bounded by
the length of the list (`splitProgram`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)

section Scan

variable {α : Type} (kind : α → ℕ)

/-- **Postfix token lists of terms**: a leaf token (kind `0`) followed by continuation tokens (kind `2`), or two
terms followed by a binary token (kind `1`). -/
inductive PostfixTerm : List α → Prop
  | leaf (t : α) (rest : List α) : kind t = 0 → (∀ u ∈ rest, kind u = 2) → PostfixTerm (t :: rest)
  | node (xs ys : List α) (op : α) : PostfixTerm xs → PostfixTerm ys → kind op = 1 → PostfixTerm (xs ++ ys ++ [op])

/-- The stack depth after a token. -/
def depthAfter (t : α) (d : ℕ) : ℕ := if kind t = 0 then d + 1 else if kind t = 1 then d - 1 else d

/-- One step of the scan: the position, the stack depth, and the last position read at depth one. -/
def splitStep (st : ℕ × ℕ × ℕ) (t : α) : ℕ × ℕ × ℕ :=
  (st.1 + 1, depthAfter kind t st.2.1, if st.2.1 = 1 then st.1 else st.2.2)

/-- The scan of a token list. -/
def splitScan (ts : List α) : ℕ × ℕ × ℕ := ts.foldl (splitStep kind) (0, 0, 0)

/-- Once the depth is at least two, steps on concatenation tokens only advance the position. -/
theorem splitStep_cont (rest : List α) (h : ∀ u ∈ rest, kind u = 2) :
    ∀ (p d l : ℕ), 2 ≤ d → rest.foldl (splitStep kind) (p, d, l) = (p + rest.length, d, l) := by
  induction rest with
  | nil => intro p d l _; simp
  | cons u rest ih =>
      intro p d l hd
      rw [List.foldl_cons]
      have hu : kind u = 2 := h u List.mem_cons_self
      have e : splitStep kind (p, d, l) u = (p + 1, d, l) := by
        simp only [splitStep, depthAfter, hu]
        simp
        omega
      rw [e, ih (fun v hv => h v (List.mem_cons_of_mem u hv)) (p + 1) d l hd]
      simp only [List.length_cons]
      congr 1
      omega

/-- **The scan of a term from a positive depth**: one more term on the stack, and the last position at depth one
is the first token of the term when the depth was one. -/
theorem splitScan_term {ts : List α} (h : PostfixTerm kind ts) :
    ∀ (p d l : ℕ), 1 ≤ d →
      ts.foldl (splitStep kind) (p, d, l) = (p + ts.length, d + 1, if d = 1 then p else l) := by
  induction h with
  | leaf t rest ht hrest =>
      intro p d l hd
      rw [List.foldl_cons]
      have e : splitStep kind (p, d, l) t = (p + 1, d + 1, if d = 1 then p else l) := by
        simp [splitStep, depthAfter, ht]
      rw [e, splitStep_cont kind rest hrest (p + 1) (d + 1) _ (by omega)]
      simp only [List.length_cons]
      congr 1
      omega
  | node xs ys op _ _ hop ihx ihy =>
      intro p d l hd
      rw [List.foldl_append, List.foldl_append, ihx p d l hd, ihy _ (d + 1) _ (by omega)]
      simp only [List.foldl_cons, List.foldl_nil, splitStep, depthAfter, hop]
      simp only [List.length_append, List.length_cons, List.length_nil]
      refine Prod.ext (by omega) (Prod.ext ?_ ?_)
      · simp
      · simp only
        split_ifs <;> omega

/-- The scan of a term from the empty stack leaves one term on the stack. -/
theorem splitScan_term_zero {ts : List α} (h : PostfixTerm kind ts) (p l : ℕ) :
    ∃ l', ts.foldl (splitStep kind) (p, 0, l) = (p + ts.length, 1, l') := by
  induction h generalizing p l with
  | leaf t rest ht hrest =>
      rw [List.foldl_cons]
      have e : splitStep kind (p, 0, l) t = (p + 1, 1, l) := by
        simp [splitStep, depthAfter, ht]
      rw [e]
      -- continuation tokens at depth one
      have cont : ∀ (rest : List α), (∀ u ∈ rest, kind u = 2) → ∀ (q l : ℕ),
          ∃ l', rest.foldl (splitStep kind) (q, 1, l) = (q + rest.length, 1, l') := by
        intro rest hrest
        induction rest with
        | nil => intro q l; exact ⟨l, by simp⟩
        | cons u rest ih =>
            intro q l
            have hu : kind u = 2 := hrest u List.mem_cons_self
            rw [List.foldl_cons]
            have e' : splitStep kind (q, 1, l) u = (q + 1, 1, q) := by
              simp [splitStep, depthAfter, hu]
            rw [e']
            obtain ⟨l', hl'⟩ := ih (fun v hv => hrest v (List.mem_cons_of_mem u hv)) (q + 1) q
            exact ⟨l', by rw [hl']; simp only [List.length_cons]; congr 1; omega⟩
      obtain ⟨l', hl'⟩ := cont rest hrest (p + 1) l
      exact ⟨l', by rw [hl']; simp only [List.length_cons]; congr 1; omega⟩
  | node xs ys op _ _ hop ihx ihy =>
      obtain ⟨l1, h1⟩ := ihx p l
      rw [List.foldl_append, List.foldl_append, h1, splitScan_term kind ‹PostfixTerm kind ys› _ 1 _ le_rfl]
      simp only [List.foldl_cons, List.foldl_nil, splitStep, depthAfter, hop]
      exact ⟨p + xs.length, by simp only [List.length_append, List.length_cons, List.length_nil]; simp; omega⟩

/-- **The second of two terms starts at the last position read at depth one.** -/
theorem splitScan_append {xs ys : List α} (hx : PostfixTerm kind xs) (hy : PostfixTerm kind ys) :
    (splitScan kind (xs ++ ys)).2.2 = xs.length := by
  unfold splitScan
  rw [List.foldl_append]
  obtain ⟨l, hl⟩ := splitScan_term_zero kind hx 0 0
  rw [hl, splitScan_term kind hy _ 1 _ le_rfl]
  simp

/-- The scan of a list of tokens ends at its length, with depth and split point at most the length. -/
theorem splitScan_le (ts : List α) : (splitScan kind ts).1 = ts.length ∧ (splitScan kind ts).2.1 ≤ ts.length ∧
    (splitScan kind ts).2.2 ≤ ts.length := by
  have key : ∀ (ts : List α) (p d l : ℕ), d ≤ p → l ≤ p →
      (ts.foldl (splitStep kind) (p, d, l)).1 = p + ts.length ∧
      (ts.foldl (splitStep kind) (p, d, l)).2.1 ≤ p + ts.length ∧
      (ts.foldl (splitStep kind) (p, d, l)).2.2 ≤ p + ts.length := by
    intro ts
    induction ts with
    | nil => intro p d l hd hl; simp; omega
    | cons t ts ih =>
        intro p d l hd hl
        rw [List.foldl_cons]
        have hd' : depthAfter kind t d ≤ p + 1 := by unfold depthAfter; split_ifs <;> omega
        have hl' : (if d = 1 then p else l) ≤ p + 1 := by split_ifs <;> omega
        have := ih (p + 1) (depthAfter kind t d) (if d = 1 then p else l) hd' hl'
        simp only [splitStep, List.length_cons] at this ⊢
        refine ⟨by omega, by omega, by omega⟩
  have := key ts 0 0 0 le_rfl le_rfl
  simpa [splitScan] using this

end Scan

/-! ## The scan as a program -/

section Program

variable {α : Type} {eα : BitEncoding α} (kindP : Program α ℕ eα NB)

/-- The encoding of the state of the scan. -/
abbrev scanBits : BitEncoding (ℕ × ℕ × ℕ) := prodBitEncoding NB (prodBitEncoding NB NB)

/-- One step of the scan as a program. -/
def splitStepProgram : Program ((ℕ × ℕ × ℕ) × α) (ℕ × ℕ × ℕ) (prodBitEncoding scanBits eα) scanBits :=
  let I := prodBitEncoding scanBits eα
  let st : Program _ _ I scanBits := projectFirst _ _
  let p : Program _ ℕ I NB := (projectFirst NB _).comp st
  let d : Program _ ℕ I NB := (projectFirst NB NB).comp ((projectSecond NB _).comp st)
  let l : Program _ ℕ I NB := (projectSecond NB NB).comp ((projectSecond NB _).comp st)
  let k : Program _ ℕ I NB := kindP.comp (projectSecond scanBits eα)
  let one : Program _ ℕ I NB := constant I NB 1
  let d' : Program _ ℕ I NB := ifProgram (isNatProgram k 0) (add.comp (d.fanout one))
    (ifProgram (isNatProgram k 1) (subtract.comp (d.fanout one)) d)
  (add.comp (p.fanout one)).fanout (d'.fanout (ifProgram (isNatProgram d 1) p l))

variable {kindP}

/-- The step program of the split computes the split step. -/
theorem splitStepProgram_run {kind : α → ℕ} (hk : ∀ t, kindP.run t = kind t) (st : ℕ × ℕ × ℕ) (t : α) :
    (splitStepProgram kindP).run (st, t) = splitStep kind st t := by
  obtain ⟨p, d, l⟩ := st
  simp only [splitStepProgram, Program.fanout_run, Program.comp_run, add_run, projectFirst_run, projectSecond_run,
    constant_run, ifProgram_run, isNatProgram_run, subtract_run, hk, splitStep, depthAfter]
  by_cases hd : d = 1
  · by_cases h0 : kind t = 0
    · simp [h0, hd]
    · by_cases h1 : kind t = 1
      · simp [h1, hd]
      · simp [h0, h1, hd]
  · by_cases h0 : kind t = 0
    · simp [h0, hd]
    · by_cases h1 : kind t = 1
      · simp [h1, hd]
      · simp [h0, h1, hd]

variable (kindP)

/-- **The split point of the tokens of the two children of a binary node**, by one scan. -/
def splitProgram : Program (List α) ℕ (listBitEncoding eα) NB :=
  let S : Program (List α) (ℕ × ℕ × ℕ) (listBitEncoding eα) scanBits :=
    (boundedFold scanBits eα (splitStepProgram kindP) (0, 0, 0) 8 2).comp
      ((constant (listBitEncoding eα) scanBits (0, 0, 0)).fanout (Program.identity _))
  (projectSecond NB NB).comp ((projectSecond NB _).comp S)

variable {kindP}

/-- The split program returns the split point of the scan. -/
theorem splitProgram_run {kind : α → ℕ} (hk : ∀ t, kindP.run t = kind t) (ts : List α) :
    (splitProgram kindP).run ts = (splitScan kind ts).2.2 := by
  have e1 : (splitProgram kindP).run ts =
      ((boundedFold scanBits eα (splitStepProgram kindP) (0, 0, 0) 8 2).run ((0, 0, 0), ts)).2.2 := rfl
  have hfold : ∀ (us : List α) (st : ℕ × ℕ × ℕ),
      us.foldl (fun s x => (splitStepProgram kindP).run (s, x)) st = us.foldl (splitStep kind) st := by
    intro us
    induction us with
    | nil => intro st; rfl
    | cons u us ih => intro st; rw [List.foldl_cons, List.foldl_cons, splitStepProgram_run hk, ih]
  rw [e1, boundedFold_run]
  · rw [hfold]; rfl
  · intro consumed remaining hsplit
    have hst : stateAfter (splitStepProgram kindP).run (0, 0, 0) consumed = splitScan kind consumed := by
      change consumed.foldl (fun s x => (splitStepProgram kindP).run (s, x)) (0, 0, 0) = _
      rw [hfold]; rfl
    rw [hst]
    obtain ⟨h1, h2, h3⟩ := splitScan_le kind consumed
    have hc : consumed.length ≤ ts.length := by rw [hsplit]; simp
    have hl : ts.length ≤ (listBitEncoding eα).size ts := length_le_listBitEncodingSize eα ts
    set n := (prodBitEncoding scanBits (listBitEncoding eα)).size ((0, 0, 0), ts)
    have hn : (listBitEncoding eα).size ts ≤ n := by simp only [n, prodBitEncoding_size]; omega
    have hsz : ∀ v ≤ n, NB.size v ≤ n + 1 := by
      intro v hv
      refine (natBitEncoding_size_mono hv).trans ?_
      rw [natBitEncoding_size_eq_natSize]
      exact (Nat.size_le.mpr (Nat.lt_two_pow_self)).trans (by omega)
    generalize splitScan kind consumed = st at h1 h2 h3 ⊢
    obtain ⟨a, b, c⟩ := st
    simp only at h1 h2 h3
    simp only [scanBits, prodBitEncoding_size]
    have ha := hsz a (by omega)
    have hb := hsz b (by omega)
    have hc' := hsz c (by omega)
    nlinarith

end Program

end SymPlGH.Evaluation.Odd.Record.EvenProg
