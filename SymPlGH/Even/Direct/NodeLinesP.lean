module

public import SymPlGH.Even.Direct.LabelledTextLiftsProgram
public import SymPlGH.Even.Direct.RecordWordBridge

/-!
# The line nodes of a word program as a program

Lemmas 14.34 and 14.36, with the
keys of the typed tables at the line nodes (Lemmas 14.24 and 14.37).

For a test `good` of the letters, a word passes when every letter and its dual pass (`lineFlag`). One pass over a word
program lists the flags of the words of its nodes (`lineTable`, `lineTable_getD`): the empty word passes, a letter by
the test, a concatenation when both children do, a dual when its child does. As a program (`lineTableProgram`), the
pass threads the table of the flags along the nodes, so it runs in polynomial time without expanding the words.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct.CompileProg (NB BB PB ifProgram ifProgram_run wordNodeCodeProgram wordNodeCodeProgram_run CodeB andP
  andP_run)

/-! ## The flags of the words of the nodes -/

section Flags

variable (good : Letter → Bool)

/-- **A word passes** when every letter and its dual pass the test. -/
def lineFlag (w : Word) : Bool := w.all fun y => good y && good (dualLetter y)

/-- **The flag of the word of a node** from the flags of the earlier nodes. -/
def nodeLineFlag (acc : List Bool) : WordNode ℕ ℕ → Bool
  | .empty => true
  | .letter a o => good (a, o) && good (a, !o)
  | .cat x y => acc.getD x true && acc.getD y true
  | .dual x => acc.getD x true

/-- One node of the word program: its flag appended. -/
def lineFlagStep (acc : List Bool) (node : WordNode ℕ ℕ) : List Bool := acc ++ [nodeLineFlag good acc node]

/-- The line flag at an index is the line flag of the word there. -/
theorem getD_map_lineFlag (acc : List Word) (i : ℕ) :
    (acc.map (lineFlag good)).getD i true = lineFlag good (acc.getD i []) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases acc[i]? <;> rfl

/-- A word and its dual have the same line flag. -/
theorem lineFlag_dualWord (w : Word) : lineFlag good (WordNode.dualWord w) = lineFlag good w := by
  unfold lineFlag WordNode.dualWord
  rw [List.all_map, List.all_reverse]
  congr 1
  funext y
  simp only [Function.comp_apply, dualLetter, Bool.not_not]
  exact Bool.and_comm _ _

/-- The node line flag on the flags of words is the flag of the read word. -/
theorem nodeLineFlag_read (acc : List Word) (node : WordNode ℕ ℕ) :
    nodeLineFlag good (acc.map (lineFlag good)) node = lineFlag good (node.read fun i => acc.getD i []) := by
  cases node with
  | empty => rfl
  | letter a o => simp [nodeLineFlag, lineFlag, WordNode.read, dualLetter]
  | cat x y => simp only [nodeLineFlag, getD_map_lineFlag, lineFlag, WordNode.read, List.all_append]
  | dual x => simp only [nodeLineFlag, getD_map_lineFlag, WordNode.read, lineFlag_dualWord]

/-- **The pass over the word program lists the flags of the words of its nodes.** -/
theorem foldl_lineFlagStep : ∀ (ws : WordProgram) (acc : List Word),
    ws.foldl (lineFlagStep good) (acc.map (lineFlag good)) = (WordProgram.readsFrom acc ws).map (lineFlag good)
  | [], _ => rfl
  | n :: rest, acc => by
      rw [List.foldl_cons, WordProgram.readsFrom, ← foldl_lineFlagStep rest]
      congr 1
      simp [lineFlagStep, nodeLineFlag_read]

/-- **The table of the flags of the words of a word program.** -/
def lineTable (ws : WordProgram) : List Bool := ws.foldl (lineFlagStep good) []

/-- **The flag of a node in the table is the flag of its word** (`true` off the program). -/
theorem lineTable_getD (ws : WordProgram) (i : ℕ) : (lineTable good ws).getD i true = lineFlag good (ws.word i) := by
  have h := foldl_lineFlagStep good ws []
  simp only [List.map_nil] at h
  rw [lineTable, h, getD_map_lineFlag]
  rfl

/-- **A word passes exactly when every letter and its dual pass.** -/
theorem lineFlag_iff (w : Word) : lineFlag good w = true ↔ ∀ y ∈ w, good y = true ∧ good (dualLetter y) = true := by
  simp [lineFlag]

end Flags

/-! ## The program -/

section Program

variable (good : Letter → Bool) (goodP : Program (ℕ × Bool) Bool PB BB) (good_run : ∀ y, goodP.run y = good y)

/-- The flag of a node from its code. -/
def nodeLineCode (acc : List Bool) (c : ℕ × ℕ × ℕ) : Bool :=
  if c.1 = 1 then nodeLineFlag good acc (.letter c.2.1 false)
  else if c.1 = 2 then nodeLineFlag good acc (.letter c.2.1 true)
  else if c.1 = 3 then nodeLineFlag good acc (.cat c.2.1 c.2.2)
  else if c.1 = 4 then nodeLineFlag good acc (.dual c.2.1)
  else nodeLineFlag good acc .empty

/-- The line flag on a node code is the flag on the node. -/
theorem nodeLineCode_code (acc : List Bool) (x : WordNode ℕ ℕ) :
    nodeLineCode good acc (wordNodeCode x) = nodeLineFlag good acc x := by
  rcases x with _ | ⟨a, _ | _⟩ | ⟨x, y⟩ | x <;> rfl

/-- **The flag of a node** from the table so far and its code, as a program. -/
def nodeLineProgram : Program (List Bool × (ℕ × ℕ × ℕ)) Bool (prodBitEncoding (listBitEncoding BB) CodeB) BB :=
  let I := prodBitEncoding (listBitEncoding BB) CodeB
  let tab : Program _ (List Bool) I (listBitEncoding BB) := projectFirst _ _
  let code : Program _ (ℕ × ℕ × ℕ) I CodeB := projectSecond (listBitEncoding BB) CodeB
  let tag : Program _ ℕ I NB := (projectFirst NB _).comp code
  let a : Program _ ℕ I NB := (projectFirst NB NB).comp ((projectSecond NB _).comp code)
  let c : Program _ ℕ I NB := (projectSecond NB NB).comp ((projectSecond NB _).comp code)
  let isTag (t : ℕ) : Program _ Bool I BB := equal.comp (tag.fanout (constant I NB t))
  let gp (o : Bool) : Program _ Bool I BB := goodP.comp (a.fanout (constant I BB o))
  let get (i : Program _ ℕ I NB) : Program _ Bool I BB := (selectFramedListGetD BB true).comp (i.fanout tab)
  ifProgram (isTag 1) (andP (gp false) (gp true)) (ifProgram (isTag 2) (andP (gp true) (gp false))
    (ifProgram (isTag 3) (andP (get a) (get c)) (ifProgram (isTag 4) (get a) (constant I BB true))))

include good_run in
/-- Running the program `nodeLineProgram goodP` on `(acc, c)` returns `nodeLineCode good acc c`. -/
theorem nodeLineProgram_run (acc : List Bool) (c : ℕ × ℕ × ℕ) :
    (nodeLineProgram goodP).run (acc, c) = nodeLineCode good acc c := by
  obtain ⟨t, a, b⟩ := c
  simp only [nodeLineProgram, ifProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, equal_run, constant_run, selectFramedListGetD_run, andP_run, good_run, nodeLineCode]
  by_cases h1 : t = 1
  · subst h1; simp [nodeLineFlag]
  · by_cases h2 : t = 2
    · subst h2; simp [nodeLineFlag]
    · by_cases h3 : t = 3
      · subst h3; simp [nodeLineFlag, List.getD_eq_getElem?_getD]
      · by_cases h4 : t = 4
        · subst h4; simp [nodeLineFlag, List.getD_eq_getElem?_getD]
        · simp [h1, h2, h3, h4, nodeLineFlag]

/-- **One node of the pass over the word program**, input `(table, node)`. -/
def lineFlagStepProgram : Program (List Bool × WordNode ℕ ℕ) (List Bool)
    (prodBitEncoding (listBitEncoding BB) wordNodeBits) (listBitEncoding BB) :=
  let tab := projectFirst (listBitEncoding BB) wordNodeBits
  (appendFramedList BB).comp (tab.fanout ((singletonFramedList BB).comp
    ((nodeLineProgram goodP).comp (tab.fanout
      (wordNodeCodeProgram.comp (projectSecond (listBitEncoding BB) wordNodeBits))))))

include good_run in
/-- Running the program `lineFlagStepProgram goodP` on `(acc, x)` returns `lineFlagStep good acc x`. -/
theorem lineFlagStepProgram_run (acc : List Bool) (x : WordNode ℕ ℕ) :
    (lineFlagStepProgram goodP).run (acc, x) = lineFlagStep good acc x := by
  simp only [lineFlagStepProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    wordNodeCodeProgram_run, nodeLineProgram_run good goodP good_run, nodeLineCode_code,
    singletonFramedList_run, appendFramedList_run]
  rfl

/-- The constant of the prefix bound of the pass. -/
def lineConstant : ℕ := 8

include good_run in
/-- The intermediate states of the line flag fold are bounded by a monomial in the input size. -/
theorem line_prefixBound :
    TM2ThreadedListFold.IntermediateStateSizeBound (listBitEncoding BB) wordNodeBits (lineFlagStepProgram goodP).run
      (monomialMajorant lineConstant 1) := by
  intro acc entries consumed remaining hsplit
  have hin : (TM2ThreadedListFold.inputEncoding (listBitEncoding BB) wordNodeBits).size (acc, entries) =
      2 * (listBitEncoding BB).size acc + 1 + (listBitEncoding wordNodeBits).size entries := prodBitEncoding_size _ _ _
  generalize (TM2ThreadedListFold.inputEncoding (listBitEncoding BB) wordNodeBits).size (acc, entries) = n at hin ⊢
  have run : TM2ThreadedListFold.stateAfter (lineFlagStepProgram goodP).run acc consumed =
      consumed.foldl (lineFlagStep good) acc := by
    simp only [TM2ThreadedListFold.stateAfter, lineFlagStepProgram_run good goodP good_run]
  rw [run]
  have hlen : ∀ (xs : List (WordNode ℕ ℕ)) (a : List Bool),
      (xs.foldl (lineFlagStep good) a).length = a.length + xs.length := by
    intro xs
    induction xs with
    | nil => intro a; simp
    | cons x xs ih => intro a; rw [List.foldl_cons, ih]; simp [lineFlagStep]; omega
  have hsz := listBitEncoding_size_le BB (consumed.foldl (lineFlagStep good) acc) 1
    (fun p _ => by simp [boolBitEncoding_size])
  rw [hlen] at hsz
  have l1 : acc.length ≤ (listBitEncoding BB).size acc := length_le_listBitEncodingSize BB acc
  have l2 : entries.length ≤ (listBitEncoding wordNodeBits).size entries :=
    length_le_listBitEncodingSize wordNodeBits entries
  have l3 : consumed.length ≤ entries.length := by rw [hsplit]; simp
  have hl : acc.length + consumed.length ≤ n := by omega
  rw [monomialMajorant_eval, pow_one]
  unfold lineConstant
  nlinarith

/-- **The table of the flags of the words of a word program**, by one pass. -/
def lineTableProgram : Program WordProgram (List Bool) (listBitEncoding wordNodeBits) (listBitEncoding BB) :=
  (threadedListFold (listBitEncoding BB) wordNodeBits (lineFlagStepProgram goodP) lineConstant 1
    (line_prefixBound good goodP good_run)).comp
    ((constant _ (listBitEncoding BB) []).fanout (Program.identity _))

/-- Running the program `lineTableProgram good goodP good_run` on `ws` returns `lineTable good ws`. -/
theorem lineTableProgram_run (ws : WordProgram) :
    (lineTableProgram good goodP good_run).run ws = lineTable good ws := by
  simp only [lineTableProgram, Program.comp_run, Program.fanout_run, constant_run, Program.identity_run,
    threadedListFold_run, TM2ThreadedListFold.foldWords]
  simp only [lineFlagStepProgram_run good goodP good_run]
  rfl

end Program

end SymPlGH.Record.Direct
