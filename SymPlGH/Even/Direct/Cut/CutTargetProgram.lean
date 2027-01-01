module

public import SymPlGH.Even.Direct.Core.CoreExpr
public import SymPlGH.Even.Direct.Cut.CutLetterProgram
public import SymPlGH.Even.Direct.TerminalEnds
public import SymPlGH.Even.Direct.RReduceProgram

/-!
# The end of the target of a recipe at a position, as a program

See Lemma 14.23: an owner recipe has empty source, and its target is the concatenation of its ordered
port words; every list exposed by a subrecipe consists of intervals of leaf lists, where a leaf supplies a constant
number, a tensor concatenates and a composite keeps the outer lists.

The target of a recipe is the concatenation of the words of its target leaves, each read forward or, at the second
half of a cup, reversed (`tgtBlocks`, `tgtPos_eq_blocks`). The words are found by one stack fold over the postfix tokens
of the recipe (`blkStep`, `tgtBlocks_eq_fold`, `tgtBlocksProgram`), whose stacks hold numbers of the tokens and grow by
at most two entries per token (`blkFold_prefixBound`). The end of the target at a position is found by one pass over the
words with their lengths (`tgtEndWalk`, `tgtEndWalk_eq`, `tgtEndWalkProgram`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.CutGraph

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct
open SymPlGH.Record.Direct.CompileProg (NB BB PB ifProgram ifProgram_run eqP eqP_run ltP ltP_run optCase optCase_run
  lt_two_pow_of_size size_le_of_lt_two_pow)
open SymPlGH.Record.Direct.CoreProg (TokB exprTokensP exprTokensP_run)

/-! ## The words of the target -/

/-- **The words of the target of a recipe**, in order, each read forward (`false`) or reversed (`true`). -/
def tgtBlocks : SymPlGH.Record.Direct.Expr → List (ℕ × Bool)
  | .coupon _ _ t => [(t, false)]
  | .identity w => [(w, false)]
  | .cup w => [(w, false), (w, true)]
  | .cap _ => []
  | .comp _ g => tgtBlocks g
  | .tensor f g => tgtBlocks f ++ tgtBlocks g

/-- The letters of a word of the target, each with `true` when read dualized. -/
def blockPos (ws : WordProgram) (wb : ℕ × Bool) : List ((ℕ × ℕ) × Bool) :=
  if wb.2 then ((Expr.posWord ws wb.1).map fun x => (x, true)).reverse
  else (Expr.posWord ws wb.1).map fun x => (x, false)

/-- **The letters of the target of a recipe are those of its words.** -/
theorem tgtPos_eq_blocks (ws : WordProgram) :
    ∀ r : SymPlGH.Record.Direct.Expr, r.tgtPos ws = (tgtBlocks r).flatMap (blockPos ws)
  | .coupon _ _ t => by simp [Expr.tgtPos, tgtBlocks, blockPos]
  | .identity w => by simp [Expr.tgtPos, tgtBlocks, blockPos]
  | .cup w => by simp [Expr.tgtPos, tgtBlocks, blockPos]
  | .cap _ => rfl
  | .comp _ g => by simp only [Expr.tgtPos, tgtBlocks, tgtPos_eq_blocks ws g]
  | .tensor f g => by
      simp only [Expr.tgtPos, tgtBlocks, tgtPos_eq_blocks ws f, tgtPos_eq_blocks ws g, List.flatMap_append]

/-! ## The stack fold over the tokens -/

/-- **One token of the stack fold of the target words**: a leaf pushes its words, a composite keeps the words of its
second arm, a tensor concatenates the words of its arms. -/
def blkStep (st : List (List (ℕ × Bool))) (t : Token) : List (List (ℕ × Bool)) :=
  if t.1 = 0 then [(t.2.2.2, false)] :: st
  else if t.1 = 1 then [(t.2.1, false)] :: st
  else if t.1 = 2 then [(t.2.1, false), (t.2.1, true)] :: st
  else if t.1 = 3 then [] :: st
  else if t.1 = 4 then st.getD 0 [] :: st.drop 2
  else if t.1 = 5 then (st.getD 1 [] ++ st.getD 0 []) :: st.drop 2
  else st

/-- Folding the block step over the serialization of a recipe pushes its target blocks. -/
theorem foldl_blkStep_serialize : ∀ (r : SymPlGH.Record.Direct.Expr) (rest : List Token)
    (st : List (List (ℕ × Bool))), (r.serialize ++ rest).foldl blkStep st = rest.foldl blkStep (tgtBlocks r :: st)
  | .coupon _ _ _, _, _ => rfl
  | .identity _, _, _ => rfl
  | .cup _, _, _ => rfl
  | .cap _, _, _ => rfl
  | .comp f g, rest, st => by
      rw [Expr.serialize, List.append_assoc, List.append_assoc, foldl_blkStep_serialize f,
        foldl_blkStep_serialize g]
      rfl
  | .tensor f g, rest, st => by
      rw [Expr.serialize, List.append_assoc, List.append_assoc, foldl_blkStep_serialize f,
        foldl_blkStep_serialize g]
      rfl

/-- **The words of the target are the top of the stack fold over the tokens.** -/
theorem tgtBlocks_eq_fold (r : SymPlGH.Record.Direct.Expr) :
    tgtBlocks r = (r.serialize.foldl blkStep []).getD 0 [] := by
  have h := foldl_blkStep_serialize r [] []
  rw [List.append_nil] at h
  rw [h]
  rfl

/-- The bit encoding of a block. -/
abbrev BlkB : BitEncoding (List (ℕ × Bool)) := listBitEncoding PB
/-- The bit encoding of a stack of blocks. -/
abbrev blkStB : BitEncoding (List (List (ℕ × Bool))) := listBitEncoding BlkB

/-- **One token of the stack fold**, input `(stack, token)`. -/
def blkStepProgram : Program (List (List (ℕ × Bool)) × Token) (List (List (ℕ × Bool)))
    (prodBitEncoding blkStB tokenBits) blkStB :=
  let I := prodBitEncoding blkStB tokenBits
  let st : Program _ (List (List (ℕ × Bool))) I blkStB := projectFirst _ _
  let tag : Program _ ℕ I NB := (projectFirst NB _).comp (projectSecond _ _)
  let a : Program _ ℕ I NB := (projectFirst NB _).comp ((projectSecond NB _).comp (projectSecond _ _))
  let c : Program _ ℕ I NB := (projectSecond NB NB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp
    (projectSecond _ _)))
  let blk (w : Program _ ℕ I NB) (b : Bool) : Program _ (ℕ × Bool) I PB := w.fanout (constant I BB b)
  let push (l : Program _ (List (ℕ × Bool)) I BlkB) : Program _ (List (List (ℕ × Bool))) I blkStB :=
    (consFramedList BlkB).comp (l.fanout st)
  let one (w : Program _ ℕ I NB) (b : Bool) : Program _ (List (ℕ × Bool)) I BlkB :=
    (singletonFramedList PB).comp (blk w b)
  let top (i : ℕ) : Program _ (List (ℕ × Bool)) I BlkB :=
    (selectFramedListGetD BlkB []).comp ((constant I NB i).fanout st)
  let rest : Program _ (List (List (ℕ × Bool))) I blkStB :=
    (dropVariableFramedList BlkB).comp ((constant I NB 2).fanout st)
  let keep (l : Program _ (List (ℕ × Bool)) I BlkB) : Program _ (List (List (ℕ × Bool))) I blkStB :=
    (consFramedList BlkB).comp (l.fanout rest)
  ifProgram (eqP tag (constant I NB 0)) (push (one c false))
    (ifProgram (eqP tag (constant I NB 1)) (push (one a false))
      (ifProgram (eqP tag (constant I NB 2)) (push ((consFramedList PB).comp ((blk a false).fanout (one a true))))
        (ifProgram (eqP tag (constant I NB 3)) (push (constant I BlkB []))
          (ifProgram (eqP tag (constant I NB 4)) (keep (top 0))
            (ifProgram (eqP tag (constant I NB 5)) (keep ((appendFramedList PB).comp ((top 1).fanout (top 0)))) st)))))

/-- Running the program `blkStepProgram` on `(st, t)` returns `blkStep st t`. -/
theorem blkStepProgram_run (st : List (List (ℕ × Bool))) (t : Token) :
    blkStepProgram.run (st, t) = blkStep st t := by
  obtain ⟨tg, a, b, c⟩ := t
  simp only [blkStepProgram, ifProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    eqP_run, constant_run, consFramedList_run, singletonFramedList_run, selectFramedListGetD_run,
    dropVariableFramedList_run, appendFramedList_run]
  unfold blkStep
  by_cases h0 : tg = 0
  · subst h0; simp
  by_cases h1 : tg = 1
  · subst h1; simp
  by_cases h2 : tg = 2
  · subst h2; simp
  by_cases h3 : tg = 3
  · subst h3; simp
  by_cases h4 : tg = 4
  · subst h4; simp [List.getD_eq_getElem?_getD]
  by_cases h5 : tg = 5
  · subst h5; simp [List.getD_eq_getElem?_getD]
  simp [h0, h1, h2, h3, h4, h5]

/-! ## The size of the stack fold -/

/-- The entries of the stacks have at most `m` bits. -/
def BOK (m : ℕ) (st : List (List (ℕ × Bool))) : Prop := ∀ l ∈ st, ∀ x ∈ l, natBitEncoding.size x.1 ≤ m

/-- The number of words on a stack. -/
def stackWords (st : List (List (ℕ × Bool))) : ℕ := (st.map List.length).sum

/-- The number of stacked words of a stack headed by `l` adds the length of `l`. -/
theorem stackWords_cons (l : List (ℕ × Bool)) (st : List (List (ℕ × Bool))) :
    stackWords (l :: st) = l.length + stackWords st := by simp [stackWords]

/-- An entry with default empty is a member or empty. -/
theorem getD_mem_or_nil {l : List (List (ℕ × Bool))} (i : ℕ) : l.getD i [] ∈ l ∨ l.getD i [] = [] := by
  rw [List.getD_eq_getElem?_getD]
  cases h : l[i]? with
  | none => exact Or.inr rfl
  | some v => exact Or.inl (List.mem_of_getElem? h)

/-- The two top blocks and the rest together stack at most the words of the stack. -/
theorem length_getD_add_drop (l : List (List (ℕ × Bool))) :
    (l.getD 1 []).length + (l.getD 0 []).length + stackWords (l.drop 2) ≤ stackWords l := by
  match l with
  | [] => simp [stackWords]
  | [x] => simp [stackWords]
  | x :: y :: l => simp [stackWords]; omega

/-- A block step keeps the stack bounded, adds at most two stack words, and adds at most one stack
    entry. -/
theorem blkStep_props {m : ℕ} {st : List (List (ℕ × Bool))} (h : BOK m st) {t : Token}
    (ht : natBitEncoding.size t.2.1 ≤ m ∧ natBitEncoding.size t.2.2.2 ≤ m) :
    BOK m (blkStep st t) ∧ stackWords (blkStep st t) ≤ stackWords st + 2 ∧
      (blkStep st t).length ≤ st.length + 1 := by
  have hdrop : ∀ l ∈ st.drop 2, ∀ x ∈ l, natBitEncoding.size x.1 ≤ m := fun l hl => h l (List.mem_of_mem_drop hl)
  have hget : ∀ i, ∀ x ∈ st.getD i [], natBitEncoding.size x.1 ≤ m := by
    intro i x hx
    rcases getD_mem_or_nil (l := st) i with hm | hm
    · exact h _ hm x hx
    · rw [hm] at hx; simp at hx
  have hw := length_getD_add_drop st
  have hlen2 : (st.drop 2).length + 1 ≤ st.length + 1 := by simp
  unfold blkStep
  split_ifs
  · refine ⟨fun l hl x hx => ?_, by rw [stackWords_cons]; simp only [List.length_cons, List.length_nil]; omega,
      by simp⟩
    rcases List.mem_cons.mp hl with rfl | hl
    · simp at hx; rw [hx]; exact ht.2
    · exact h l hl x hx
  · refine ⟨fun l hl x hx => ?_, by rw [stackWords_cons]; simp only [List.length_cons, List.length_nil]; omega,
      by simp⟩
    rcases List.mem_cons.mp hl with rfl | hl
    · simp at hx; rw [hx]; exact ht.1
    · exact h l hl x hx
  · refine ⟨fun l hl x hx => ?_, by rw [stackWords_cons]; simp only [List.length_cons, List.length_nil]; omega,
      by simp⟩
    rcases List.mem_cons.mp hl with rfl | hl
    · simp at hx; rcases hx with rfl | rfl <;> exact ht.1
    · exact h l hl x hx
  · refine ⟨fun l hl x hx => ?_, by rw [stackWords_cons]; simp only [List.length_nil]; omega, by simp⟩
    rcases List.mem_cons.mp hl with rfl | hl
    · simp at hx
    · exact h l hl x hx
  · refine ⟨fun l hl x hx => ?_, by rw [stackWords_cons]; omega, by simp⟩
    rcases List.mem_cons.mp hl with rfl | hl
    · exact hget 0 x hx
    · exact hdrop l hl x hx
  · refine ⟨fun l hl x hx => ?_, by rw [stackWords_cons, List.length_append]; omega, by simp⟩
    rcases List.mem_cons.mp hl with rfl | hl
    · rcases List.mem_append.mp hx with hx | hx
      · exact hget 1 x hx
      · exact hget 0 x hx
    · exact hdrop l hl x hx
  · exact ⟨h, by omega, by omega⟩

/-- Folding the block step keeps the stack bounded. -/
theorem foldl_blkStep_props {m : ℕ} : ∀ (ts : List Token) (st : List (List (ℕ × Bool))), BOK m st →
    (∀ t ∈ ts, natBitEncoding.size t.2.1 ≤ m ∧ natBitEncoding.size t.2.2.2 ≤ m) →
    BOK m (ts.foldl blkStep st) ∧ stackWords (ts.foldl blkStep st) ≤ stackWords st + 2 * ts.length ∧
      (ts.foldl blkStep st).length ≤ st.length + ts.length
  | [], st, h, _ => ⟨h, by simp, by simp⟩
  | t :: ts, st, h, ht => by
      obtain ⟨h1, h2, h3⟩ := blkStep_props h (ht t List.mem_cons_self)
      obtain ⟨g1, g2, g3⟩ := foldl_blkStep_props ts _ h1 fun t' ht' => ht t' (List.mem_cons_of_mem _ ht')
      rw [List.foldl_cons]
      exact ⟨g1, by simp only [List.length_cons]; omega, by simp only [List.length_cons]; omega⟩

/-- A bounded stack has size linear in its words and length. -/
theorem blkStack_size_le {m : ℕ} {st : List (List (ℕ × Bool))} (h : BOK m st) :
    blkStB.size st ≤ 4 * stackWords st * (2 * m + 3) + 6 * st.length + 2 := by
  have hl : ∀ l ∈ st, BlkB.size l ≤ 2 * (l.length * (2 * m + 3) + 1) := by
    intro l hl
    have := listBitEncoding_size_le PB l (2 * m + 2) fun x hx => by
      have e : PB.size x = 2 * natBitEncoding.size x.1 + 1 + boolBitEncoding.size x.2 := prodBitEncoding_size _ _ _
      have := h l hl x hx
      simp only [boolBitEncoding_size] at e
      omega
    calc BlkB.size l ≤ 2 * (l.length * (2 * m + 2 + 1) + 1) := this
      _ = 2 * (l.length * (2 * m + 3) + 1) := by ring
  rw [CompileProg.listBitEncoding_size_eq_sum]
  have key : ∀ (ls : List (List (ℕ × Bool))), (∀ l ∈ ls, BlkB.size l ≤ 2 * (l.length * (2 * m + 3) + 1)) →
      (ls.map fun x => BlkB.size x + 1).sum ≤ 2 * stackWords ls * (2 * m + 3) + 3 * ls.length := by
    intro ls hls
    induction ls with
    | nil => simp [stackWords]
    | cons l ls ih =>
        have h1 := hls l List.mem_cons_self
        have h2 := ih fun l' hl' => hls l' (List.mem_cons_of_mem _ hl')
        simp only [List.map_cons, List.sum_cons, stackWords_cons, List.length_cons]
        nlinarith
  have h1 := key st hl
  have h2 : 4 * stackWords st * (2 * m + 3) = 2 * (2 * stackWords st * (2 * m + 3)) := by ring
  omega

/-- The constant of the prefix bound of the stack fold. -/
def blkFoldConstant : ℕ := 200

/-- The intermediate states of the block fold are bounded by a monomial in the input size. -/
theorem blkFold_prefixBound :
    TM2ThreadedListFold.IntermediateStateSizeBound blkStB tokenBits (fun x => blkStep x.1 x.2)
      (monomialMajorant blkFoldConstant 2) := by
  intro st entries consumed remaining hsplit
  have hin : (TM2ThreadedListFold.inputEncoding blkStB tokenBits).size (st, entries) =
      2 * blkStB.size st + 1 + (listBitEncoding tokenBits).size entries := prodBitEncoding_size _ _ _
  generalize (TM2ThreadedListFold.inputEncoding blkStB tokenBits).size (st, entries) = n at hin ⊢
  have run : TM2ThreadedListFold.stateAfter (fun x => blkStep x.1 x.2) st consumed = consumed.foldl blkStep st := rfl
  rw [run]
  -- the initial stack
  have hst : BOK n st := by
    intro l hl x hx
    have h1 : BlkB.size l ≤ blkStB.size st := elementSize_le_listBitEncodingSize BlkB hl
    have h2 : PB.size x ≤ BlkB.size l := elementSize_le_listBitEncodingSize PB hx
    have e : PB.size x = 2 * natBitEncoding.size x.1 + 1 + boolBitEncoding.size x.2 := prodBitEncoding_size _ _ _
    omega
  have hwords : stackWords st ≤ n := by
    have key : ∀ (ls : List (List (ℕ × Bool))), stackWords ls ≤ blkStB.size ls := by
      intro ls
      rw [CompileProg.listBitEncoding_size_eq_sum]
      have : stackWords ls ≤ (ls.map fun x => BlkB.size x + 1).sum := by
        unfold stackWords
        refine List.sum_le_sum fun l _ => ?_
        have : l.length ≤ BlkB.size l := length_le_listBitEncodingSize PB l
        omega
      omega
    have : stackWords st ≤ blkStB.size st := key st
    omega
  have hlen : st.length ≤ n := by
    have : st.length ≤ blkStB.size st := length_le_listBitEncodingSize BlkB st
    omega
  -- the consumed tokens
  have htoks : ∀ t ∈ consumed, natBitEncoding.size t.2.1 ≤ n ∧ natBitEncoding.size t.2.2.2 ≤ n := by
    intro t ht
    have ht' : t ∈ entries := by rw [hsplit]; exact List.mem_append_left _ ht
    have h1 : tokenBits.size t ≤ (listBitEncoding tokenBits).size entries :=
      elementSize_le_listBitEncodingSize tokenBits ht'
    have e : tokenBits.size t = 2 * natBitEncoding.size t.1 + 1 + (2 * natBitEncoding.size t.2.1 + 1 +
        (2 * natBitEncoding.size t.2.2.1 + 1 + natBitEncoding.size t.2.2.2)) := by
      simp only [prodBitEncoding_size]
    omega
  have hcl : consumed.length ≤ n := by
    have h1 : consumed.length ≤ entries.length := by rw [hsplit]; simp
    have := length_le_listBitEncodingSize tokenBits entries
    omega
  obtain ⟨g1, g2, g3⟩ := foldl_blkStep_props consumed st hst htoks
  have hsz := blkStack_size_le g1
  calc blkStB.size (consumed.foldl blkStep st)
      ≤ 4 * stackWords (consumed.foldl blkStep st) * (2 * n + 3) + 6 * (consumed.foldl blkStep st).length + 2 := hsz
    _ ≤ 4 * (3 * n) * (2 * n + 3) + 6 * (2 * n) + 2 := by
        have a1 : stackWords (consumed.foldl blkStep st) ≤ 3 * n := by omega
        have a2 : (consumed.foldl blkStep st).length ≤ 2 * n := by omega
        have a3 : 4 * stackWords (consumed.foldl blkStep st) * (2 * n + 3) ≤ 4 * (3 * n) * (2 * n + 3) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 4 a1) (le_refl _)
        omega
    _ ≤ 200 * (n + 1) ^ 2 := by nlinarith
    _ = (monomialMajorant blkFoldConstant 2).eval n := by rw [monomialMajorant_eval, blkFoldConstant]

/-- The client of the stack fold. -/
def blkStepClient : Program (List (List (ℕ × Bool)) × Token) (List (List (ℕ × Bool)))
    (prodBitEncoding blkStB tokenBits) blkStB :=
  blkStepProgram.transport (fun x => blkStep x.1 x.2) fun x => by
    obtain ⟨st, t⟩ := x
    exact blkStepProgram_run st t

/-- **The stack fold over the tokens.** -/
def blkFoldProgram : Program (List (List (ℕ × Bool)) × List Token) (List (List (ℕ × Bool)))
    (TM2ThreadedListFold.inputEncoding blkStB tokenBits) blkStB :=
  threadedListFold blkStB tokenBits blkStepClient blkFoldConstant 2 blkFold_prefixBound

/-- Running the program `blkFoldProgram` on `(st, ts)` returns `ts.foldl blkStep st`. -/
theorem blkFoldProgram_run (st : List (List (ℕ × Bool))) (ts : List Token) :
    blkFoldProgram.run (st, ts) = ts.foldl blkStep st := by
  show ts.foldl (fun st x => blkStepClient.run (st, x)) st = _
  rfl

/-- **The words of the target of a recipe**, by the stack fold over its tokens. -/
def tgtBlocksProgram : Program SymPlGH.Record.Direct.Expr (List (ℕ × Bool)) exprBits BlkB :=
  let I := exprBits
  (selectFramedListGetD BlkB []).comp ((constant I NB 0).fanout
    (blkFoldProgram.comp ((constant I blkStB []).fanout exprTokensP)))

/-- Running the program `tgtBlocksProgram` on `r` returns `tgtBlocks r`. -/
theorem tgtBlocksProgram_run (r : SymPlGH.Record.Direct.Expr) : tgtBlocksProgram.run r = tgtBlocks r := by
  simp only [tgtBlocksProgram, Program.comp_run, Program.fanout_run, constant_run, exprTokensP_run,
    blkFoldProgram_run, selectFramedListGetD_run]
  rw [tgtBlocks_eq_fold, List.getD_eq_getElem?_getD]

/-! ## The end of the target at a position -/

/-- **The end of the target at a position**, by one pass over the words of the target with their lengths: in a word
read forward the second end of its letter, in a word reversed the first end of the reflected letter. -/
def tgtEndWalk (lenOf : ℕ → ℕ) : List (ℕ × Bool) → ℕ → Option ((ℕ × ℕ) × Bool)
  | [], _ => none
  | wb :: bs, n =>
      if n < lenOf wb.1 then some (if wb.2 then ((wb.1, lenOf wb.1 - 1 - n), false) else ((wb.1, n), true))
      else tgtEndWalk lenOf bs (n - lenOf wb.1)

/-- The target end walk over blocks reads off the positions of the blocks. -/
theorem tgtEndWalk_blocks (ws : WordProgram) : ∀ (bs : List (ℕ × Bool)) (n : ℕ),
    tgtEndWalk (fun w => (ws.word w).length) bs n =
      ((bs.flatMap (blockPos ws)).map fun xb => (xb.1, !xb.2))[n]?
  | [], n => by simp [tgtEndWalk]
  | wb :: bs, n => by
      have hlen : (blockPos ws wb).length = (ws.word wb.1).length := by
        unfold blockPos; split_ifs <;> simp [Expr.length_posWord]
      simp only [tgtEndWalk, List.flatMap_cons, List.map_append]
      by_cases hn : n < (ws.word wb.1).length
      · rw [ite_eq_left hn, List.getElem?_append_left (by simpa [hlen] using hn)]
        obtain ⟨w, b⟩ := wb
        simp only at hn ⊢
        cases b
        · simp [blockPos, Expr.posWord, hn]
        · have hn' : (ws.word w).length - 1 - n < (ws.word w).length := by omega
          have hl : n < ((Expr.posWord ws w).map fun x => (x, true)).length := by
            simp [Expr.length_posWord]; omega
          simp only [blockPos, ↓reduceIte, ↓reduceIte, List.getElem?_map, List.getElem?_reverse hl, List.length_map,
            Expr.length_posWord, Expr.getElem?_posWord ws hn', Option.map_some]
          rfl
      · rw [ite_eq_right hn, tgtEndWalk_blocks ws bs, List.getElem?_append_right (by simp [hlen]; omega)]
        simp [hlen]

/-- **The end of the target at a position is the target end there.** -/
theorem tgtEndWalk_eq (ws : WordProgram) (r : SymPlGH.Record.Direct.Expr) (n : ℕ) :
    tgtEndWalk (fun w => (ws.word w).length) (tgtBlocks r) n = (Expr.tgtEnds ws r)[n]? := by
  rw [tgtEndWalk_blocks, Expr.tgtEnds, tgtPos_eq_blocks]

/-- The state of the pass: the remaining position and the end found. -/
abbrev WalkSt := ℕ × Option ((ℕ × ℕ) × Bool)

/-- The bit encoding of an end. -/
abbrev EndB : BitEncoding ((ℕ × ℕ) × Bool) := prodBitEncoding (prodBitEncoding NB NB) BB
/-- The bit encoding of a walk state. -/
abbrev walkB : BitEncoding WalkSt := prodBitEncoding NB (optionBitEncoding EndB)
/-- The bit encoding of a port with a word length. -/
abbrev wordLenB : BitEncoding ((ℕ × Bool) × ℕ) := prodBitEncoding PB NB

/-- **One word of the pass**, with its length. -/
def walkStep (st : WalkSt) (e : (ℕ × Bool) × ℕ) : WalkSt :=
  match st.2 with
  | some _ => st
  | none =>
      if st.1 < e.2 then (st.1, some (if e.1.2 then ((e.1.1, e.2 - 1 - st.1), false) else ((e.1.1, st.1), true)))
      else (st.1 - e.2, none)

/-- Folding the walk step on a found end leaves it unchanged. -/
theorem foldl_walkStep_some (es : List ((ℕ × Bool) × ℕ)) (n : ℕ) (x : (ℕ × ℕ) × Bool) :
    es.foldl walkStep (n, some x) = (n, some x) := by
  induction es with
  | nil => rfl
  | cons e es ih => rw [List.foldl_cons]; exact ih

/-- **The pass over the words with their lengths is the end of the target at the position.** -/
theorem foldl_walkStep (lenOf : ℕ → ℕ) : ∀ (bs : List (ℕ × Bool)) (n : ℕ),
    ((bs.map fun wb => (wb, lenOf wb.1)).foldl walkStep (n, none)).2 = tgtEndWalk lenOf bs n
  | [], _ => rfl
  | wb :: bs, n => by
      simp only [List.map_cons, List.foldl_cons, tgtEndWalk]
      by_cases hn : n < lenOf wb.1
      · rw [ite_eq_left hn]
        have : walkStep (n, none) (wb, lenOf wb.1) =
            (n, some (if wb.2 then ((wb.1, lenOf wb.1 - 1 - n), false) else ((wb.1, n), true))) := by
          simp [walkStep, hn]
        rw [this, foldl_walkStep_some]
      · rw [ite_eq_right hn]
        have : walkStep (n, none) (wb, lenOf wb.1) = (n - lenOf wb.1, none) := by simp [walkStep, hn]
        rw [this, foldl_walkStep lenOf bs]

/-- **One word of the pass**, input `(state, (word, length))`. -/
def walkStepProgram : Program (WalkSt × ((ℕ × Bool) × ℕ)) WalkSt (prodBitEncoding walkB wordLenB) walkB :=
  let I := prodBitEncoding walkB wordLenB
  let st : Program _ WalkSt I walkB := projectFirst _ _
  let n : Program _ ℕ I NB := (projectFirst NB _).comp st
  let found : Program _ (Option ((ℕ × ℕ) × Bool)) I (optionBitEncoding EndB) := (projectSecond NB _).comp st
  let w : Program _ ℕ I NB := (projectFirst NB BB).comp ((projectFirst PB NB).comp (projectSecond _ _))
  let rv : Program _ Bool I BB := (projectSecond NB BB).comp ((projectFirst PB NB).comp (projectSecond _ _))
  let L : Program _ ℕ I NB := (projectSecond PB NB).comp (projectSecond _ _)
  let endP : Program _ ((ℕ × ℕ) × Bool) I EndB :=
    ifProgram rv ((w.fanout (subtract.comp ((subtract.comp (L.fanout (constant I NB 1))).fanout n))).fanout
        (constant I BB false))
      ((w.fanout n).fanout (constant I BB true))
  ifProgram ((optionIsSome EndB).comp found) st
    (ifProgram (ltP n L) (n.fanout ((optionSome EndB).comp endP))
      ((subtract.comp (n.fanout L)).fanout (constant I _ none)))

/-- Running the program `walkStepProgram` on `(st, e)` returns `walkStep st e`. -/
theorem walkStepProgram_run (st : WalkSt) (e : (ℕ × Bool) × ℕ) : walkStepProgram.run (st, e) = walkStep st e := by
  obtain ⟨n, found⟩ := st
  obtain ⟨⟨w, rv⟩, L⟩ := e
  simp only [walkStepProgram, ifProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    optionIsSome_run, ltP_run, constant_run, subtract_run, optionSome_run]
  cases found with
  | some x => rfl
  | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, walkStep]
      by_cases h : n < L
      · cases rv <;> simp [h]
      · simp [h]

/-- The numbers of a state of the pass have at most `m` bits. -/
def WOK (m : ℕ) (st : WalkSt) : Prop :=
  natBitEncoding.size st.1 ≤ m ∧ ∀ x ∈ st.2.toList, natBitEncoding.size x.1.1 ≤ m ∧ natBitEncoding.size x.1.2 ≤ m

/-- A walk step keeps the walk state bounded. -/
theorem walkStep_ok {m : ℕ} {st : WalkSt} (h : WOK m st) {e : (ℕ × Bool) × ℕ}
    (he : natBitEncoding.size e.1.1 ≤ m ∧ natBitEncoding.size e.2 ≤ m) : WOK m (walkStep st e) := by
  obtain ⟨n, found⟩ := st
  obtain ⟨hn, hf⟩ := h
  obtain ⟨⟨w, rv⟩, L⟩ := e
  cases found with
  | some x => exact ⟨hn, hf⟩
  | none =>
      by_cases hlt : n < L
      · have hw : walkStep (n, none) ((w, rv), L) =
            (n, some (if rv then ((w, L - 1 - n), false) else ((w, n), true))) := by simp [walkStep, hlt]
        rw [hw]
        refine ⟨hn, fun x hx => ?_⟩
        simp only [Option.toList_some, List.mem_singleton] at hx
        subst hx
        cases rv
        · exact ⟨he.1, hn⟩
        · exact ⟨he.1, CompileProg.sub_ok (CompileProg.sub_ok he.2)⟩
      · have hw : walkStep (n, none) ((w, rv), L) = (n - L, none) := by simp [walkStep, hlt]
        rw [hw]
        exact ⟨CompileProg.sub_ok hn, fun x hx => by simp at hx⟩

/-- A bounded walk state has size at most `12 m + 20`. -/
theorem walkState_size_le {m : ℕ} {st : WalkSt} (h : WOK m st) : walkB.size st ≤ 12 * m + 20 := by
  obtain ⟨n, found⟩ := st
  obtain ⟨hn, hf⟩ := h
  have e1 : walkB.size (n, found) = 2 * natBitEncoding.size n + 1 + (optionBitEncoding EndB).size found :=
    prodBitEncoding_size _ _ _
  rw [e1]
  cases found with
  | none =>
      have : (optionBitEncoding EndB).size none ≤ 2 := by rw [optionBitEncoding_size_none]; omega
      simp only at hn
      omega
  | some x =>
      obtain ⟨h1, h2⟩ := hf x (by simp)
      have e2 : (optionBitEncoding EndB).size (some x) ≤ 1 + EndB.size x + 1 := by
        rw [optionBitEncoding_size_some]; omega
      have e3 : EndB.size x = 2 * (2 * natBitEncoding.size x.1.1 + 1 + natBitEncoding.size x.1.2) + 1 + 1 := by
        simp only [prodBitEncoding_size, boolBitEncoding_size]
      simp only at hn
      omega

/-- The constant of the prefix bound of the pass. -/
def walkConstant : ℕ := 60

/-- The intermediate states of the walk fold are bounded by a monomial in the input size. -/
theorem walk_prefixBound :
    TM2ThreadedListFold.IntermediateStateSizeBound walkB wordLenB (fun x => walkStep x.1 x.2)
      (monomialMajorant walkConstant 1) := by
  intro st entries consumed remaining hsplit
  have hin : (TM2ThreadedListFold.inputEncoding walkB wordLenB).size (st, entries) =
      2 * walkB.size st + 1 + (listBitEncoding wordLenB).size entries := prodBitEncoding_size _ _ _
  generalize (TM2ThreadedListFold.inputEncoding walkB wordLenB).size (st, entries) = n at hin ⊢
  have run : TM2ThreadedListFold.stateAfter (fun x => walkStep x.1 x.2) st consumed =
      consumed.foldl walkStep st := rfl
  rw [run]
  have hst : WOK n st := by
    obtain ⟨k, found⟩ := st
    have e1 : walkB.size (k, found) = 2 * natBitEncoding.size k + 1 + (optionBitEncoding EndB).size found :=
      prodBitEncoding_size _ _ _
    refine ⟨by simp only; omega, fun x hx => ?_⟩
    cases found with
    | none => simp at hx
    | some y =>
        simp only [Option.toList_some, List.mem_singleton] at hx
        subst hx
        have e2 : EndB.size x + 1 = (optionBitEncoding EndB).size (some x) := by
          rw [optionBitEncoding_size_some]
        have e3 : EndB.size x = 2 * (2 * natBitEncoding.size x.1.1 + 1 + natBitEncoding.size x.1.2) + 1 + 1 := by
          simp only [prodBitEncoding_size, boolBitEncoding_size]
        omega
  have hc : ∀ e ∈ consumed, natBitEncoding.size e.1.1 ≤ n ∧ natBitEncoding.size e.2 ≤ n := by
    intro e he
    have he' : e ∈ entries := by rw [hsplit]; exact List.mem_append_left _ he
    have h1 : wordLenB.size e ≤ (listBitEncoding wordLenB).size entries :=
      elementSize_le_listBitEncodingSize wordLenB he'
    have e1 : wordLenB.size e = 2 * (2 * natBitEncoding.size e.1.1 + 1 + boolBitEncoding.size e.1.2) + 1 +
        natBitEncoding.size e.2 := by
      simp only [prodBitEncoding_size]
    omega
  have key : ∀ (cs : List ((ℕ × Bool) × ℕ)) (s : WalkSt), WOK n s →
      (∀ e ∈ cs, natBitEncoding.size e.1.1 ≤ n ∧ natBitEncoding.size e.2 ≤ n) → WOK n (cs.foldl walkStep s) := by
    intro cs
    induction cs with
    | nil => intro s hs _; exact hs
    | cons e cs ih =>
        intro s hs hcs
        rw [List.foldl_cons]
        exact ih _ (walkStep_ok hs (hcs e List.mem_cons_self)) fun e' he' => hcs e' (List.mem_cons_of_mem _ he')
  have hsz := walkState_size_le (key consumed st hst hc)
  calc walkB.size (consumed.foldl walkStep st) ≤ 12 * n + 20 := hsz
    _ ≤ 60 * (n + 1) ^ 1 := by rw [pow_one]; omega
    _ = (monomialMajorant walkConstant 1).eval n := by rw [monomialMajorant_eval, walkConstant]

/-- The client of the pass. -/
def walkStepClient : Program (WalkSt × ((ℕ × Bool) × ℕ)) WalkSt (prodBitEncoding walkB wordLenB) walkB :=
  walkStepProgram.transport (fun x => walkStep x.1 x.2) fun x => by
    obtain ⟨st, e⟩ := x
    exact walkStepProgram_run st e

/-- **The pass over the words of the target with their lengths.** -/
def walkFoldProgram : Program (WalkSt × List ((ℕ × Bool) × ℕ)) WalkSt
    (TM2ThreadedListFold.inputEncoding walkB wordLenB) walkB :=
  threadedListFold walkB wordLenB walkStepClient walkConstant 1 walk_prefixBound

/-- Running the program `walkFoldProgram` on `(st, es)` returns `es.foldl walkStep st`. -/
theorem walkFoldProgram_run (st : WalkSt) (es : List ((ℕ × Bool) × ℕ)) :
    walkFoldProgram.run (st, es) = es.foldl walkStep st := by
  show es.foldl (fun st x => walkStepClient.run (st, x)) st = _
  rfl

/-- **The end of the target at a position**, input `(n, words with their lengths)`. -/
def tgtEndWalkProgram : Program (ℕ × List ((ℕ × Bool) × ℕ)) (Option ((ℕ × ℕ) × Bool))
    (prodBitEncoding NB (listBitEncoding wordLenB)) (optionBitEncoding EndB) :=
  let I := prodBitEncoding NB (listBitEncoding wordLenB)
  let n : Program _ ℕ I NB := projectFirst _ _
  let es : Program _ (List ((ℕ × Bool) × ℕ)) I (listBitEncoding wordLenB) := projectSecond _ _
  (projectSecond NB _).comp (walkFoldProgram.comp ((n.fanout (constant I _ none)).fanout es))

/-- **The program of the pass computes the end of the target at the position.** -/
theorem tgtEndWalkProgram_run (lenOf : ℕ → ℕ) (bs : List (ℕ × Bool)) (n : ℕ) :
    tgtEndWalkProgram.run (n, bs.map fun wb => (wb, lenOf wb.1)) = tgtEndWalk lenOf bs n := by
  simp only [tgtEndWalkProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    constant_run, walkFoldProgram_run]
  exact foldl_walkStep lenOf bs n

end SymPlGH.Record.Direct.CutGraph
