module

public import SymPlGH.Paper.Section15TreeMapCaps
public import SymPlGH.Complexity.Structured.ThreadedListFold
public import SymPlGH.Even.Direct.RReduceProgram
public import SymPlGH.Evaluation.Odd.Record.Bent.BentReadTokens

/-!
# The caps of the string of a tree map as a program (Section 15, Theorem 15.20)

The token word of the canonical letter caps of a word (`RecordDatum.scanTokN`) is printed in polynomial time from the codes of the
word: at every position the reduced stack of the letters before it (a threaded fold whose stack is a sub-multiset of
the letters read, `capRun_subperm`), whether the letter closes a cap, and the tokens of that cap.

* `RecordDatum.scanTokN_eq_flatMap`: the token word position by position;
* `capPushProgram`, `capStackProgram`: the reduced stack as a program;
* `scanTokProgram`, `scanTokProgram_run`: the token word of the canonical caps as a program.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.EntryForm

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Evaluation.Odd.Record
open SymPlGH.Complexity.TM2ThreadedListFold

local notation "NB" => natBitEncoding
local notation "NL" => listBitEncoding natBitEncoding
local notation "TKB" => prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)
local notation "TKL" => listBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))

section Positions

variable (tab : List ℕ) (B : ℕ)

/-- The dual of a letter code read from a table. -/
def dualOf (a : ℕ) : ℕ := tab.getD a 0

/-- The reduced stack before the position `i`. -/
def stackFrom (st w : List ℕ) (i : ℕ) : List ℕ := capRun (dualOf tab) st (w.take i)

/-- Whether the letter at `i` closes a cap with the top of the stack. -/
def popFrom (st w : List ℕ) (i : ℕ) : Bool :=
  decide (0 < (stackFrom tab st w i).length) &&
    decide ((stackFrom tab st w i).headD 0 = dualOf tab (w.getD i 0))

/-- The tokens of the cap closed at `i`. -/
def stepFrom (st w : List ℕ) (i : ℕ) : List ExprToken :=
  if popFrom tab st w i then
    [(1, (stackFrom tab st w i).tail.reverse), (0, [B + w.getD i 0]), (4, []), (1, w.drop (i + 1)), (4, [])]
  else []

/-- The composition token of the cap closed at `i`. -/
def closeFrom (st w : List ℕ) (i : ℕ) : List ExprToken :=
  if popFrom tab st w i then [(3, [])] else []

theorem stackFrom_zero (st w : List ℕ) : stackFrom tab st w 0 = st := by
  simp [stackFrom, capRun]

theorem stackFrom_succ (st : List ℕ) (b : ℕ) (r : List ℕ) (i : ℕ) :
    stackFrom tab st (b :: r) (i + 1) = stackFrom tab (capPush (dualOf tab) st b) r i := by
  simp [stackFrom, capRun]

theorem popFrom_succ (st : List ℕ) (b : ℕ) (r : List ℕ) (i : ℕ) :
    popFrom tab st (b :: r) (i + 1) = popFrom tab (capPush (dualOf tab) st b) r i := by
  simp [popFrom, stackFrom_succ]

theorem stepFrom_succ (st : List ℕ) (b : ℕ) (r : List ℕ) (i : ℕ) :
    stepFrom tab B st (b :: r) (i + 1) = stepFrom tab B (capPush (dualOf tab) st b) r i := by
  simp [stepFrom, popFrom_succ, stackFrom_succ]

theorem closeFrom_succ (st : List ℕ) (b : ℕ) (r : List ℕ) (i : ℕ) :
    closeFrom tab st (b :: r) (i + 1) = closeFrom tab (capPush (dualOf tab) st b) r i := by
  simp [closeFrom, popFrom_succ]

theorem flatMap_range_succ {β : Type} (n : ℕ) (f : ℕ → List β) :
    (List.range (n + 1)).flatMap f = f 0 ++ (List.range n).flatMap (fun i => f (i + 1)) := by
  rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]

theorem closes_append (st w : List ℕ) :
    (List.range w.length).flatMap (closeFrom tab st w) ++ [(3, [])] =
      (3, []) :: (List.range w.length).flatMap (closeFrom tab st w) := by
  have h : ∀ x ∈ (List.range w.length).flatMap (closeFrom tab st w), x = ((3 : ℕ), ([] : List ℕ)) := by
    intro x hx
    obtain ⟨i, -, hi⟩ := List.mem_flatMap.mp hx
    unfold closeFrom at hi
    split_ifs at hi <;> simp_all
  rw [List.eq_replicate_iff.mpr ⟨rfl, h⟩, ← List.replicate_succ', List.replicate_succ]

/-- **The token word of the canonical caps, position by position.** -/
theorem RecordDatum.scanTokN_eq_flatMap : ∀ (w st : List ℕ),
    RecordDatum.scanTokN (dualOf tab) B st w =
      (List.range w.length).flatMap (stepFrom tab B st w) ++ [(1, [])] ++
        (List.range w.length).flatMap (closeFrom tab st w)
  | [], st => by simp [RecordDatum.scanTokN]
  | b :: r, st => by
    rw [List.length_cons, flatMap_range_succ, flatMap_range_succ]
    simp only [stepFrom_succ, closeFrom_succ]
    have h0s : stepFrom tab B st (b :: r) 0 =
        if popFrom tab st (b :: r) 0 then
          [(1, st.tail.reverse), (0, [B + b]), (4, []), (1, r), (4, [])] else [] := by
      simp [stepFrom, stackFrom_zero]
    have h0c : closeFrom tab st (b :: r) 0 = if popFrom tab st (b :: r) 0 then [(3, [])] else [] := rfl
    rw [h0s, h0c]
    match st with
    | [] =>
      have hp : popFrom tab [] (b :: r) 0 = false := by simp [popFrom, stackFrom_zero]
      simp only [hp, Bool.false_eq_true, ite_false, List.nil_append]
      rw [show RecordDatum.scanTokN (dualOf tab) B [] (b :: r) = RecordDatum.scanTokN (dualOf tab) B [b] r from rfl,
        RecordDatum.scanTokN_eq_flatMap r [b]]
      rfl
    | s :: st' =>
      by_cases hs : s = dualOf tab b
      · have hp : popFrom tab (s :: st') (b :: r) 0 = true := by simp [popFrom, stackFrom_zero, hs]
        have hpush : capPush (dualOf tab) (s :: st') b = st' := by simp [capPush, hs]
        simp only [hp, ite_true, hpush]
        rw [show RecordDatum.scanTokN (dualOf tab) B (s :: st') (b :: r) =
            [(1, st'.reverse), (0, [B + b]), (4, []), (1, r), (4, [])] ++ RecordDatum.scanTokN (dualOf tab) B st' r ++
              [(3, [])] by simp [RecordDatum.scanTokN, hs],
          RecordDatum.scanTokN_eq_flatMap r st']
        simp only [List.tail_cons, List.append_assoc]
        rw [closes_append]
        simp
      · have hp : popFrom tab (s :: st') (b :: r) 0 = false := by simp [popFrom, stackFrom_zero, hs]
        have hpush : capPush (dualOf tab) (s :: st') b = b :: s :: st' := by simp [capPush, hs]
        simp only [hp, Bool.false_eq_true, ite_false, List.nil_append, hpush]
        rw [show RecordDatum.scanTokN (dualOf tab) B (s :: st') (b :: r) = RecordDatum.scanTokN (dualOf tab) B (b :: s :: st') r by
            simp [RecordDatum.scanTokN, hs],
          RecordDatum.scanTokN_eq_flatMap r (b :: s :: st')]

end Positions

section Bound

variable {α : Type} [DecidableEq α] (dual : α → α)

theorem capPush_subperm (st : List α) (b : α) : (capPush dual st b).Subperm (b :: st) := by
  cases st with
  | nil => exact List.Subperm.refl _
  | cons s st =>
    by_cases hs : s = dual b
    · simp only [capPush, if_pos hs]
      exact ((List.sublist_cons_self s st).trans (List.sublist_cons_self b _)).subperm
    · simp only [capPush, if_neg hs]
      exact List.Subperm.refl _

/-- **The reduced stack is a sub-multiset of the letters read and the initial stack.** -/
theorem capRun_subperm : ∀ (l st : List α), (capRun dual st l).Subperm (l ++ st)
  | [], st => List.Subperm.refl _
  | b :: l, st => by
    have h := capRun_subperm l (capPush dual st b)
    have h2 : (l ++ capPush dual st b).Subperm (l ++ b :: st) :=
      (List.subperm_append_left l).2 (capPush_subperm dual st b)
    exact (h.trans h2).trans (List.perm_middle.subperm)

end Bound

section Programs

variable (tab : List ℕ) (B : ℕ)

/-- **One step of the reduced stack** as a program. -/
def capPushProgram : Program (List ℕ × ℕ) (List ℕ) (prodBitEncoding NL NB) NL :=
  let st : Program (List ℕ × ℕ) (List ℕ) (prodBitEncoding NL NB) NL := projectFirst NL NB
  let b : Program (List ℕ × ℕ) ℕ (prodBitEncoding NL NB) NB := projectSecond NL NB
  let db := (selectFramedListGetD NB 0).comp (b.fanout (constant (prodBitEncoding NL NB) NL tab))
  let top := (selectFramedListGetD NB 0).comp ((constant (prodBitEncoding NL NB) NB 0).fanout st)
  let nonempty := lessThan.comp ((constant (prodBitEncoding NL NB) NB 0).fanout ((lengthFramedList NB).comp st))
  let pop := andBoolProgram.comp (nonempty.fanout (equal.comp (top.fanout db)))
  (selectByBool NL).comp (pop.fanout (((dropFirstFramedList NB).comp st).fanout ((consFramedList NB).comp (b.fanout st))))

theorem capPushProgram_run (st : List ℕ) (b : ℕ) :
    (capPushProgram tab).run (st, b) = capPush (dualOf tab) st b := by
  simp only [capPushProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    constant_run, selectFramedListGetD_run, lengthFramedList_run, lessThan_run, equal_run, andBoolProgram_run,
    dropFirstFramedList_run, consFramedList_run, selectByBool_run]
  cases st with
  | nil => simp [capPush]
  | cons s st =>
    by_cases hs : s = dualOf tab b
    · simp [capPush, hs, dualOf, List.getD_eq_getElem?_getD]
    · have hs' : ¬ s = tab.getD b 0 := hs
      simp [capPush, hs, dualOf, List.getD_eq_getElem?_getD]

theorem capPush_stateAfter (st : List ℕ) (l : List ℕ) :
    stateAfter (fun p : List ℕ × ℕ => capPush (dualOf tab) p.1 p.2) st l = capRun (dualOf tab) st l := by
  induction l generalizing st with
  | nil => rfl
  | cons b l ih => exact ih _

/-- Every prefix stack is linearly bounded by the input of the fold. -/
theorem capPush_intermediateStateSizeBound :
    IntermediateStateSizeBound NL NB (capPushProgram tab).run (Complexity.monomialMajorant 1 1) := by
  intro initial entries consumed remaining hsplit
  have hrun : (capPushProgram tab).run = fun p : List ℕ × ℕ => capPush (dualOf tab) p.1 p.2 :=
    funext fun p => capPushProgram_run tab p.1 p.2
  rw [hrun, capPush_stateAfter]
  have hsub := SymPlGH.Record.Direct.CompileProg.listBitEncoding_size_subperm NB
    (capRun_subperm (dualOf tab) consumed initial)
  have happ := listBitEncoding_size_append NB consumed initial
  have hpre := SymPlGH.Record.Direct.CompileProg.listBitEncoding_size_eq_sum NB consumed
  have hent := listBitEncoding_size_append NB consumed remaining
  rw [← hsplit] at hent
  have hrem : 2 ≤ (listBitEncoding NB).size remaining := by
    rw [SymPlGH.Record.Direct.CompileProg.listBitEncoding_size_eq_sum]
    omega
  rw [Complexity.monomialMajorant_eval]
  simp only [inputEncoding, prodBitEncoding_size, pow_one]
  omega

/-- **The reduced stack before a position** as a program: the fold of the stack step over the letters before it. -/
def capStackProgram : Program (ℕ × List ℕ) (List ℕ) (prodBitEncoding NB NL) NL :=
  (threadedListFold NL NB (capPushProgram tab) 1 1 (capPush_intermediateStateSizeBound tab)).comp
    ((constant (prodBitEncoding NB NL) NL []).fanout (takeFramedList NB))

theorem capStackProgram_run (i : ℕ) (w : List ℕ) : (capStackProgram tab).run (i, w) = stackFrom tab [] w i := by
  simp only [capStackProgram, Program.comp_run, Program.fanout_run, constant_run, takeFramedList_run,
    threadedListFold_run]
  have hrun : (capPushProgram tab).run = fun p : List ℕ × ℕ => capPush (dualOf tab) p.1 p.2 :=
    funext fun p => capPushProgram_run tab p.1 p.2
  rw [hrun]
  unfold foldWords stackFrom capRun
  rfl

/-- Whether the letter at a position closes a cap, as a program. -/
def capPopProgram : Program (ℕ × List ℕ) Bool (prodBitEncoding NB NL) boolBitEncoding :=
  let i : Program (ℕ × List ℕ) ℕ (prodBitEncoding NB NL) NB := projectFirst NB NL
  let w : Program (ℕ × List ℕ) (List ℕ) (prodBitEncoding NB NL) NL := projectSecond NB NL
  let stk := capStackProgram tab
  let wi := (selectFramedListGetD NB 0).comp (i.fanout w)
  let db := (selectFramedListGetD NB 0).comp (wi.fanout (constant (prodBitEncoding NB NL) NL tab))
  let top := (selectFramedListGetD NB 0).comp ((constant (prodBitEncoding NB NL) NB 0).fanout stk)
  let nonempty := lessThan.comp ((constant (prodBitEncoding NB NL) NB 0).fanout ((lengthFramedList NB).comp stk))
  andBoolProgram.comp (nonempty.fanout (equal.comp (top.fanout db)))

theorem capPopProgram_run (i : ℕ) (w : List ℕ) : (capPopProgram tab).run (i, w) = popFrom tab [] w i := by
  simp only [capPopProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    constant_run, selectFramedListGetD_run, lengthFramedList_run, lessThan_run, equal_run, andBoolProgram_run,
    capStackProgram_run, popFrom, dualOf]
  simp only [List.getD_eq_getElem?_getD]
  cases stackFrom tab [] w i <;> rfl

/-- The tokens of the cap closed at a position, as a program. -/
def capStepProgram : Program (ℕ × List ℕ) (List ExprToken) (prodBitEncoding NB NL) TKL :=
  let IE := prodBitEncoding NB NL
  let i : Program (ℕ × List ℕ) ℕ IE NB := projectFirst NB NL
  let w : Program (ℕ × List ℕ) (List ℕ) IE NL := projectSecond NB NL
  let wi := (selectFramedListGetD NB 0).comp (i.fanout w)
  let tok := fun (t : ℕ) (l : Program (ℕ × List ℕ) (List ℕ) IE NL) => (constant IE NB t).fanout l
  let toks := listFixedPrograms IE TKB [tok 1 ((reverseFramedList NB).comp ((dropFirstFramedList NB).comp
      (capStackProgram tab))),
    tok 0 ((singletonFramedList NB).comp (add.comp ((constant IE NB B).fanout wi))),
    tok 4 (constant IE NL []),
    tok 1 ((dropVariableFramedList NB).comp ((add.comp (i.fanout (constant IE NB 1))).fanout w)),
    tok 4 (constant IE NL [])]
  (selectByBool TKL).comp ((capPopProgram tab).fanout (toks.fanout (constant IE TKL [])))

theorem capStepProgram_run (i : ℕ) (w : List ℕ) : (capStepProgram tab B).run (i, w) = stepFrom tab B [] w i := by
  simp only [capStepProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    constant_run, selectFramedListGetD_run, listFixedPrograms_run, reverseFramedList, dropFirstFramedList_run,
    capStackProgram_run, singletonFramedList_run, add_run, dropVariableFramedList_run, selectByBool_run,
    capPopProgram_run, stepFrom]
  split_ifs <;> simp [List.getD_eq_getElem?_getD, capStackProgram_run]

/-- The composition token of the cap closed at a position, as a program. -/
def capCloseProgram : Program (ℕ × List ℕ) (List ExprToken) (prodBitEncoding NB NL) TKL :=
  (selectByBool TKL).comp ((capPopProgram tab).fanout
    ((constant (prodBitEncoding NB NL) TKL [(3, [])]).fanout (constant (prodBitEncoding NB NL) TKL [])))

theorem capCloseProgram_run (i : ℕ) (w : List ℕ) : (capCloseProgram tab).run (i, w) = closeFrom tab [] w i := by
  simp only [capCloseProgram, Program.comp_run, Program.fanout_run, constant_run, selectByBool_run,
    capPopProgram_run, closeFrom]

/-- The tokens of a program at every position of a word, in order. -/
def everyPositionProgram (f : Program (ℕ × List ℕ) (List ExprToken) (prodBitEncoding NB NL) TKL) :
    Program (List ℕ) (List ExprToken) NL TKL :=
  (flattenFramedList TKB).comp ((mapFramedList f).comp
    ((attachRetainedToFramedList NB NL).comp
      (((framedPrefixRange NB).comp ((lengthFramedList NB).fanout (Program.identity NL))).fanout
        (Program.identity NL))))

theorem everyPositionProgram_run (f : Program (ℕ × List ℕ) (List ExprToken) (prodBitEncoding NB NL) TKL)
    (w : List ℕ) : (everyPositionProgram f).run w = (List.range w.length).flatMap fun i => f.run (i, w) := by
  simp only [everyPositionProgram, Program.comp_run, Program.fanout_run, lengthFramedList_run,
    Program.identity_run, framedPrefixRange_run, min_self, attachRetainedToFramedList_run, mapFramedList_run,
    flattenFramedList_run, List.map_map, List.flatMap_def]
  rfl

/-- **The token word of the canonical caps of a word** as a program. -/
def scanTokProgram : Program (List ℕ) (List ExprToken) NL TKL :=
  (appendFramedList TKB).comp
    (((appendFramedList TKB).comp ((everyPositionProgram (capStepProgram tab B)).fanout
      (constant NL TKL [(1, [])]))).fanout (everyPositionProgram (capCloseProgram tab)))

theorem scanTokProgram_run (w : List ℕ) : (scanTokProgram tab B).run w = RecordDatum.scanTokN (dualOf tab) B [] w := by
  rw [RecordDatum.scanTokN_eq_flatMap]
  simp only [scanTokProgram, Program.comp_run, Program.fanout_run, appendFramedList_run, constant_run,
    everyPositionProgram_run, capStepProgram_run, capCloseProgram_run]

end Programs

end SymPlGH.Paper.EntryForm
