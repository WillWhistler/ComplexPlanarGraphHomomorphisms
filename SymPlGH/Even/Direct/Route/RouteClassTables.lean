module

public import SymPlGH.Even.Direct.Route.RouteDomainProgram
public import SymPlGH.Evaluation.Odd.Record.ExteriorClasses

/-!
# The classes of the occurrences of the text, as a program

For Lemma 14.36: the class functions are applied along a path, giving a class at the right lift; word
functions are composed and inverted at word nodes, and the same procedure computes each unselected class
map along the exterior path. At the level of the macro drawing a path crosses polynomially many bundles, and
crossing a whole bundle uses its word function; with Lemma 14.37.

The class of the node of every occurrence of the text is read on the compressed expression from the exterior class,
a tensor product moving the class of its first arm by the class function of the output word of its second arm
(`CExpr.occAt` with the action `fun g => ExtClass.word (outLettersC X ws g)`). It is computed in polynomial time from
the tokens of the compressed expression and its word program, the class functions being finite tables:

* `wordClassTable`, `wordClassTableProgram`: one pass over the word program gives the class function of the word of
  every node and of its dual (a letter steps, a concatenation composes, a dual exchanges the two; the dual of a word
  has its own entry, a step being a function of the classes that need not be invertible);
* `tokenClassFn`, `tokenClassFnProgram`: the class function of the output word of the node of every token, read off
  that table;
* `CExpr.occOffsets`, `CExpr.occAt_eq_offsets`: every occurrence is read at a function of the class at the root, its
  offset; `classOffsetStep`, `foldl_classOffsetStep_tokens`, `classFoldProgram`: one pass over the tokens with a stack
  of offsets, every intermediate stack linear in the input (`classFold_prefixBound`);
* `occClassesProgram`, `occClassesProgram_run`: the coupons and the classes of the occurrences from the exterior
  class.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct.CompileProg (NB BB PB ifProgram ifProgram_run wordNodeCodeProgram wordNodeCodeProgram_run CodeB)
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The classes of `C_0` as a finite type -/

namespace SymPlGH.Evaluation.Odd.Record.LiftedLetters.ExtClass

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {M : MoritaLines R laws}

/-- **The classes of `C_0` listed**, when the lifts are finitely many. -/
instance instFintype [Finite H] : Fintype (T.ExtClass M) := Fintype.ofFinite _

/-- The class at the left end of a concatenation: the right word first. -/
theorem word_append : ∀ (u v : List (Fin n)) (β : T.ExtClass M), word (u ++ v) β = word u (word v β)
  | [], _, _ => rfl
  | a :: u, v, β => by
      change step a (word (u ++ v) β) = step a (word u (word v β))
      rw [word_append u v β]

/-- **The class function of a concatenation is the composite of the class functions**, the left word applied last. -/
theorem word_append_fn (u v : List (Fin n)) :
    (word (u ++ v) : T.ExtClass M → T.ExtClass M) = word u ∘ word v :=
  funext (word_append u v)

/-- The class map of the empty word is the identity. -/
theorem word_nil_fn : (word [] : T.ExtClass M → T.ExtClass M) = id :=
  funext fun _ => rfl

/-- The class map of a one-letter word is its step. -/
theorem word_singleton_fn (a : Fin n) : (word [a] : T.ExtClass M → T.ExtClass M) = step a :=
  funext fun _ => rfl

end SymPlGH.Evaluation.Odd.Record.LiftedLetters.ExtClass

namespace SymPlGH.Record.Direct

/-! ## The offsets of the occurrences -/

namespace CExpr

variable {n : ℕ} {S : CouponSignature n} {B : Type}

/-- **The offsets of the occurrences of the variables** for an action by functions: at every occurrence variable its
coupon and the function `φ` such that, from the state `β` at the root, the occurrence is read at `φ β`, nothing at a
start variable; a tensor product composes the offsets of its first arm with the function of its second arm. -/
def occOffsets (Ψ : CExpr S → B → B) : CExpr S → List (Option (Fin S.coupons × (B → B)))
  | .occ k => [some (k, id)]
  | .read _ => [none]
  | .table _ _ _ => []
  | .identity _ => []
  | .cup _ => []
  | .cap _ => []
  | .select ls => ls.map fun _ => none
  | .comp f g => occOffsets Ψ f ++ occOffsets Ψ g
  | .tensor f g => (occOffsets Ψ f).map (Option.map fun p => (p.1, p.2 ∘ Ψ g)) ++ occOffsets Ψ g

/-- **The occurrences are read off their offsets**: from the state `β` at the root, every occurrence is read at its
offset applied to `β`. -/
theorem occAt_eq_offsets (Ψ : CExpr S → B → B) : ∀ (β : B) (c : CExpr S),
    occAt Ψ β c = (occOffsets Ψ c).map (Option.map fun p => (p.1, p.2 β))
  | _, .occ _ => rfl
  | _, .read _ => rfl
  | _, .table _ _ _ => rfl
  | _, .identity _ => rfl
  | _, .cup _ => rfl
  | _, .cap _ => rfl
  | _, .select ls => by simp [occAt, occOffsets]
  | β, .comp f g => by
      simp only [occAt, occOffsets, List.map_append, occAt_eq_offsets Ψ β f, occAt_eq_offsets Ψ β g]
  | β, .tensor f g => by
      simp only [occAt, occOffsets, List.map_append, List.map_map, occAt_eq_offsets Ψ (Ψ g β) f,
        occAt_eq_offsets Ψ β g]
      congr 1
      refine List.map_congr_left fun o _ => ?_
      cases o <;> rfl

end CExpr

/-! ## The class functions of the words of a word program -/

section Words

variable {L : ExactFieldPresentation} {R R' : RecordDatum L} {laws : R'.Laws} {H : Type} [Group H]
  (T : LiftedLetters R' R.letters H) (M : MoritaLines R' laws) (X : CompressedExpansion R.signature)

/-- The class functions: functions of the classes of `C_0`. -/
abbrev ClassFn := T.ExtClass M → T.ExtClass M

/-- **The class functions of a word and of its dual** (the word functions of Lemma 14.36). -/
def wordClassPair (w : Word) : ClassFn T M × ClassFn T M :=
  (LiftedLetters.ExtClass.word (w.map X.letterOf),
    LiftedLetters.ExtClass.word ((WordNode.dualWord w).map X.letterOf))

/-- **The class functions of the word of a node and of its dual** from those of the earlier nodes: a letter steps, a
concatenation composes them with the left word applied last, a dual exchanges the two. -/
def nodeClassFns (acc : List (ClassFn T M × ClassFn T M)) : WordNode ℕ ℕ → ClassFn T M × ClassFn T M
  | .empty => (id, id)
  | .letter a o =>
      (LiftedLetters.ExtClass.step (X.letterOf (a, o)), LiftedLetters.ExtClass.step (X.letterOf (a, !o)))
  | .cat x y => ((acc.getD x (id, id)).1 ∘ (acc.getD y (id, id)).1, (acc.getD y (id, id)).2 ∘ (acc.getD x (id, id)).2)
  | .dual x => ((acc.getD x (id, id)).2, (acc.getD x (id, id)).1)

/-- One node of the word program: its class functions appended. -/
def wordClassStep (acc : List (ClassFn T M × ClassFn T M)) (node : WordNode ℕ ℕ) :
    List (ClassFn T M × ClassFn T M) :=
  acc ++ [nodeClassFns T M X acc node]

/-- The class pair of the empty word is the identity pair. -/
theorem wordClassPair_nil : wordClassPair T M X [] = (id, id) := by
  simp [wordClassPair, WordNode.dualWord, LiftedLetters.ExtClass.word_nil_fn]

/-- The class pair at an index is the pair of the word there. -/
theorem getD_map_wordClassPair (acc : List Word) (i : ℕ) :
    (acc.map (wordClassPair T M X)).getD i (id, id) = wordClassPair T M X (acc.getD i []) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases acc[i]? with
  | none => exact (wordClassPair_nil T M X).symm
  | some w => rfl

/-- The node class maps on the pairs of words are the pair of the read word. -/
theorem nodeClassFns_read (acc : List Word) (node : WordNode ℕ ℕ) :
    nodeClassFns T M X (acc.map (wordClassPair T M X)) node =
      wordClassPair T M X (node.read fun i => acc.getD i []) := by
  cases node with
  | empty => exact (wordClassPair_nil T M X).symm
  | letter a o =>
      simp [nodeClassFns, wordClassPair, WordNode.read, WordNode.dualWord, LiftedLetters.ExtClass.word_singleton_fn]
  | cat x y =>
      simp only [nodeClassFns, getD_map_wordClassPair, wordClassPair, WordNode.read, List.map_append,
        LiftedLetters.ExtClass.word_append_fn, WordNode.dualWord_append]
  | dual x =>
      simp only [nodeClassFns, getD_map_wordClassPair, wordClassPair, WordNode.read, dualWord_dualWord]

/-- **The pass over the word program lists the class functions of the words of its nodes and of their duals.** -/
theorem foldl_wordClassStep : ∀ (ws : WordProgram) (acc : List Word),
    ws.foldl (wordClassStep T M X) (acc.map (wordClassPair T M X)) =
      (WordProgram.readsFrom acc ws).map (wordClassPair T M X)
  | [], _ => rfl
  | n :: rest, acc => by
      rw [List.foldl_cons, WordProgram.readsFrom, ← foldl_wordClassStep rest]
      congr 1
      simp [wordClassStep, nodeClassFns_read]

/-- **The table of the class functions of the words of a word program and of their duals.** -/
def wordClassTable (ws : WordProgram) : List (ClassFn T M × ClassFn T M) := ws.foldl (wordClassStep T M X) []

/-- The class table at an index is the pair of the word there. -/
theorem wordClassTable_getD (ws : WordProgram) (i : ℕ) :
    (wordClassTable T M X ws).getD i (id, id) = wordClassPair T M X (ws.word i) := by
  have h := foldl_wordClassStep T M X ws []
  simp only [List.map_nil] at h
  rw [wordClassTable, h, getD_map_wordClassPair]
  rfl

/-- The class function of the word at an oriented address. -/
def portClassFn (ws : WordProgram) (q : ℕ × Bool) : ClassFn T M :=
  LiftedLetters.ExtClass.word ((portWordAt ws q).map X.letterOf)

/-- The class function of the dual of the word at an oriented address. -/
def dualPortClassFn (ws : WordProgram) (q : ℕ × Bool) : ClassFn T M :=
  LiftedLetters.ExtClass.word ((WordNode.dualWord (portWordAt ws q)).map X.letterOf)

/-- The port class map is read off the table. -/
theorem portClassFn_table (ws : WordProgram) (q : ℕ × Bool) :
    portClassFn T M X ws q =
      if q.2 then ((wordClassTable T M X ws).getD q.1 (id, id)).2
      else ((wordClassTable T M X ws).getD q.1 (id, id)).1 := by
  rw [wordClassTable_getD]
  obtain ⟨i, b⟩ := q
  cases b <;> simp [portClassFn, portWordAt, wordClassPair]

/-- The dual port class map is read off the table. -/
theorem dualPortClassFn_table (ws : WordProgram) (q : ℕ × Bool) :
    dualPortClassFn T M X ws q =
      if q.2 then ((wordClassTable T M X ws).getD q.1 (id, id)).1
      else ((wordClassTable T M X ws).getD q.1 (id, id)).2 := by
  rw [wordClassTable_getD]
  obtain ⟨i, b⟩ := q
  cases b <;> simp [dualPortClassFn, portWordAt, wordClassPair, dualWord_dualWord]

/-! ### The class functions of the tokens -/

/-- **The class function of a token**: of the output word of its node; of its letter at a reader and at a letter of a
selection. -/
def tokenClassFn (ws : WordProgram) (t : CToken) : ClassFn T M :=
  if t.1 = 0 then
    (if h : t.2.1 < R.signature.coupons then LiftedLetters.ExtClass.word (R.signature.output ⟨t.2.1, h⟩) else id)
  else if t.1 = 1 ∨ t.1 = 7 then ((tokenLetter (R := R) t.2.1).map LiftedLetters.ExtClass.step).getD id
  else if t.1 = 2 then portClassFn T M X ws t.2.2.2
  else if t.1 = 3 then portClassFn T M X ws t.2.2.1
  else if t.1 = 4 then portClassFn T M X ws t.2.2.1 ∘ dualPortClassFn T M X ws t.2.2.1
  else id

/-- The class function of a token read off a table of the word program: of the output word of a coupon, of the letter
of a reader, of the port word of a table or an identity, of the word and its dual at a cup. -/
def tokenClassFnOf (table : List (ClassFn T M × ClassFn T M)) (t : CToken) : ClassFn T M :=
  if t.1 = 0 then
    (List.ofFn fun k : Fin R.signature.coupons => LiftedLetters.ExtClass.word (R.signature.output k)).getD t.2.1 id
  else if t.1 = 1 ∨ t.1 = 7 then
    (List.ofFn fun a : Fin R.letters => (LiftedLetters.ExtClass.step a : ClassFn T M)).getD t.2.1 id
  else if t.1 = 2 then
    (if t.2.2.2.2 then (table.getD t.2.2.2.1 (id, id)).2 else (table.getD t.2.2.2.1 (id, id)).1)
  else if t.1 = 3 then
    (if t.2.2.1.2 then (table.getD t.2.2.1.1 (id, id)).2 else (table.getD t.2.2.1.1 (id, id)).1)
  else if t.1 = 4 then
    (if t.2.2.1.2 then (table.getD t.2.2.1.1 (id, id)).2 else (table.getD t.2.2.1.1 (id, id)).1) ∘
      (if t.2.2.1.2 then (table.getD t.2.2.1.1 (id, id)).1 else (table.getD t.2.2.1.1 (id, id)).2)
  else id

/-- **The class function of a token read off the table is the class function of the output word of its node.** -/
theorem tokenClassFnOf_table (ws : WordProgram) (t : CToken) :
    tokenClassFnOf T M (wordClassTable T M X ws) t = tokenClassFn T M X ws t := by
  unfold tokenClassFnOf tokenClassFn
  rw [getD_ofFn_eq, getD_ofFn_eq]
  have hl : ∀ a : ℕ, ((tokenLetter (R := R) a).map (LiftedLetters.ExtClass.step (T := T) (M := M))).getD id =
      if h : a < R.letters then LiftedLetters.ExtClass.step ⟨a, h⟩ else id := by
    intro a
    unfold tokenLetter
    split_ifs <;> rfl
  simp only [hl, portClassFn_table, dualPortClassFn_table]

/-! ### The stack reading of the offsets -/

/-- The entry of a variable: the coupon of an occurrence with its offset, nothing at a start variable. -/
abbrev OccOffset := Option (Fin R.signature.coupons × ClassFn T M)

/-- **One token of the stack reading of the offsets of the classes**: a node pushes the class function of its output
word with the offsets of its variables; a letter of a selection extends the selection on top; a composite joins the
offsets of its two arms, and a tensor product composes the offsets of its first arm with the class function of the
output of its second. -/
def classOffsetStep (st : List (ClassFn T M × List (OccOffset T M))) (tp : CToken × ClassFn T M) :
    List (ClassFn T M × List (OccOffset T M)) :=
  if tp.1.1 = 8 then ((st[0]?.getD (id, [])).1, (st[1]?.getD (id, [])).2 ++ (st[0]?.getD (id, [])).2) :: st.drop 2
  else if tp.1.1 = 9 then
    ((st[1]?.getD (id, [])).1 ∘ (st[0]?.getD (id, [])).1,
      (st[1]?.getD (id, [])).2.map (Option.map fun p => (p.1, p.2 ∘ (st[0]?.getD (id, [])).1)) ++
        (st[0]?.getD (id, [])).2) :: st.drop 2
  else if tp.1.1 = 7 then ((st[0]?.getD (id, [])).1 ∘ tp.2, (st[0]?.getD (id, [])).2 ++ [none]) :: st.drop 1
  else if tp.1.1 = 0 then (tp.2, [(tokenCoupon R.signature tp.1.2.1).map fun k => (k, id)]) :: st
  else if tp.1.1 = 1 then (tp.2, [none]) :: st
  else if tp.1.1 = 6 then (id, []) :: st
  else (tp.2, []) :: st

/-- The letters of a selection extend the selection on top of the stack. -/
theorem foldl_classOffsetStep_letters (ws : WordProgram) (rest : List (CToken × ClassFn T M))
    (st : List (ClassFn T M × List (OccOffset T M))) :
    ∀ (ls' ls : List (Fin R.letters)),
      ((ls'.map fun a => (CExpr.letterTok a, tokenClassFn T M X ws (CExpr.letterTok a))) ++ rest).foldl
          (classOffsetStep T M) ((LiftedLetters.ExtClass.word ls, ls.map fun _ => none) :: st) =
        rest.foldl (classOffsetStep T M)
          ((LiftedLetters.ExtClass.word (ls ++ ls'), (ls ++ ls').map fun _ => none) :: st)
  | [], ls => by simp
  | b :: ls', ls => by
      rw [List.map_cons, List.cons_append, List.foldl_cons]
      have hb : tokenClassFn T M X ws (CExpr.letterTok b) = LiftedLetters.ExtClass.step b := by
        simp [tokenClassFn, tokenLetter, b.isLt]
      have hstep : classOffsetStep T M ((LiftedLetters.ExtClass.word ls, ls.map fun _ => none) :: st)
          (CExpr.letterTok b, tokenClassFn T M X ws (CExpr.letterTok b)) =
          (LiftedLetters.ExtClass.word (ls ++ [b]), (ls ++ [b]).map fun _ => none) :: st := by
        rw [hb, LiftedLetters.ExtClass.word_append_fn, LiftedLetters.ExtClass.word_singleton_fn]
        simp [classOffsetStep]
      rw [hstep, foldl_classOffsetStep_letters ws rest st ls' (ls ++ [b])]
      simp

/-- **The stack reading of the tokens of a compressed expression pushes the class function of its output letters with
the offsets of its occurrences.** -/
theorem foldl_classOffsetStep_tokens (ws : WordProgram) : ∀ (c : CExpr R.signature) (rest : List (CToken × ClassFn T M))
    (st : List (ClassFn T M × List (OccOffset T M))),
    ((c.tokens.map fun t => (t, tokenClassFn T M X ws t)) ++ rest).foldl (classOffsetStep T M) st =
      rest.foldl (classOffsetStep T M) ((LiftedLetters.ExtClass.word (outLettersC X ws c),
        CExpr.occOffsets (fun g => LiftedLetters.ExtClass.word (outLettersC X ws g)) c) :: st)
  | .occ k, rest, st => by
      simp [CExpr.tokens, classOffsetStep, tokenClassFn, k.isLt, outLettersC, CExpr.occOffsets, tokenCoupon]
  | .read a, rest, st => by
      simp [CExpr.tokens, classOffsetStep, tokenClassFn, tokenLetter, a.isLt, outLettersC, CExpr.occOffsets,
        LiftedLetters.ExtClass.word_singleton_fn]
  | .table l s t, rest, st => by
      simp [CExpr.tokens, classOffsetStep, tokenClassFn, outLettersC, CExpr.occOffsets, portClassFn]
  | .identity w, rest, st => by
      simp [CExpr.tokens, classOffsetStep, tokenClassFn, outLettersC, CExpr.occOffsets, portClassFn]
  | .cup w, rest, st => by
      simp [CExpr.tokens, classOffsetStep, tokenClassFn, outLettersC, CExpr.occOffsets, portClassFn,
        dualPortClassFn, LiftedLetters.ExtClass.word_append_fn]
  | .cap w, rest, st => by
      simp [CExpr.tokens, classOffsetStep, tokenClassFn, outLettersC, CExpr.occOffsets,
        LiftedLetters.ExtClass.word_nil_fn]
  | .select ls, rest, st => by
      simp only [CExpr.tokens, List.map_cons, List.cons_append, List.foldl_cons]
      have h6 : classOffsetStep T M st ((6, 0, (0, false), (0, false)),
          tokenClassFn T M X ws (6, 0, (0, false), (0, false))) =
          (LiftedLetters.ExtClass.word [], ([] : List (Fin R.letters)).map fun _ => none) :: st := by
        simp [classOffsetStep, LiftedLetters.ExtClass.word_nil_fn]
      rw [h6, List.map_map]
      have := foldl_classOffsetStep_letters T M X ws rest st ls []
      simpa [Function.comp_def, outLettersC, CExpr.occOffsets] using this
  | .comp f g, rest, st => by
      simp only [CExpr.tokens, List.map_append, List.append_assoc]
      rw [foldl_classOffsetStep_tokens ws f, foldl_classOffsetStep_tokens ws g]
      simp [classOffsetStep, outLettersC, CExpr.occOffsets]
  | .tensor f g, rest, st => by
      simp only [CExpr.tokens, List.map_append, List.append_assoc]
      rw [foldl_classOffsetStep_tokens ws f, foldl_classOffsetStep_tokens ws g]
      simp [classOffsetStep, outLettersC, CExpr.occOffsets, LiftedLetters.ExtClass.word_append_fn]

/-- **The classes of the occurrences from the exterior class, read from the tokens.** -/
theorem occAt_of_tokens (ws : WordProgram) (c : CExpr R.signature) :
    ((((c.tokens.map fun t => (t, tokenClassFn T M X ws t)).foldl (classOffsetStep T M) [])[0]?.getD (id, [])).2).map
        (Option.map fun p => (p.1, p.2 (LiftedLetters.ExtClass.root T M))) =
      CExpr.occAt (fun g => LiftedLetters.ExtClass.word (outLettersC X ws g)) (LiftedLetters.ExtClass.root T M) c := by
  have h := foldl_classOffsetStep_tokens T M X ws c [] []
  rw [List.append_nil] at h
  rw [h, CExpr.occAt_eq_offsets]
  rfl

end Words

/-! ## The programs -/

section Programs

attribute [local instance] Classical.propDecidable

variable {L : ExactFieldPresentation} {R R' : RecordDatum L} {laws : R'.Laws} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters R' R.letters H) (M : MoritaLines R' laws) (X : CompressedExpansion R.signature)
  (letterP : Program (ℕ × Bool) ℕ PB NB) (letter_run : ∀ x, letterP.run x = (X.letterOf x).val)

/-- The encoding of a class function, by its number among the finitely many. -/
abbrev classFnBits : BitEncoding (ClassFn T M) := finTypeBits (ClassFn T M)

/-- The encoding of the class functions of a word and of its dual. -/
abbrev classPairBits : BitEncoding (ClassFn T M × ClassFn T M) := prodBitEncoding (classFnBits T M) (classFnBits T M)

/-- The encoding of the table of the class functions of the words. -/
abbrev classTableBits : BitEncoding (List (ClassFn T M × ClassFn T M)) := listBitEncoding (classPairBits T M)

/-- The composite of two class functions as a program. -/
def composeClassProgram : Program (ClassFn T M × ClassFn T M) (ClassFn T M) (classPairBits T M) (classFnBits T M) :=
  ofFiniteDomain _ _ fun p => p.1 ∘ p.2

/-- Running the program `composeClassProgram T M` on `p` returns `p.1 ∘ p.2`. -/
@[simp] theorem composeClassProgram_run (p : ClassFn T M × ClassFn T M) :
    (composeClassProgram T M).run p = p.1 ∘ p.2 := rfl

/-- The class function of a letter: the step of its datum letter. -/
def letterClassProgram : Program (ℕ × Bool) (ClassFn T M) PB (classFnBits T M) :=
  (selectFramedListGetD (classFnBits T M) id).comp
    (letterP.fanout (constant PB (listBitEncoding (classFnBits T M))
      (List.ofFn fun a : Fin R.letters => (LiftedLetters.ExtClass.step a : ClassFn T M))))

include letter_run in
/-- Running the program `letterClassProgram T M letterP` on `x` returns `LiftedLetters.ExtClass.step
(X.letterOf x)`. -/
theorem letterClassProgram_run (x : ℕ × Bool) :
    (letterClassProgram T M letterP).run x = LiftedLetters.ExtClass.step (X.letterOf x) := by
  simp only [letterClassProgram, Program.comp_run, Program.fanout_run, constant_run, selectFramedListGetD_run,
    letter_run]
  simp

/-- The class functions of a node from its code. -/
def nodeClassFnsCode (acc : List (ClassFn T M × ClassFn T M)) (c : ℕ × ℕ × ℕ) : ClassFn T M × ClassFn T M :=
  if c.1 = 1 then nodeClassFns T M X acc (.letter c.2.1 false)
  else if c.1 = 2 then nodeClassFns T M X acc (.letter c.2.1 true)
  else if c.1 = 3 then nodeClassFns T M X acc (.cat c.2.1 c.2.2)
  else if c.1 = 4 then nodeClassFns T M X acc (.dual c.2.1)
  else nodeClassFns T M X acc .empty

omit [Fintype H] in
/-- The node class maps on a node code are those on the node. -/
theorem nodeClassFnsCode_code (acc : List (ClassFn T M × ClassFn T M)) (x : WordNode ℕ ℕ) :
    nodeClassFnsCode T M X acc (wordNodeCode x) = nodeClassFns T M X acc x := by
  rcases x with _ | ⟨a, _ | _⟩ | ⟨x, y⟩ | x <;> rfl

/-- **The class functions of a node** from the table so far and its code, as a program. -/
def nodeClassFnsProgram : Program (List (ClassFn T M × ClassFn T M) × (ℕ × ℕ × ℕ)) (ClassFn T M × ClassFn T M)
    (prodBitEncoding (classTableBits T M) CodeB) (classPairBits T M) :=
  let E := classFnBits T M
  let P := classPairBits T M
  let I := prodBitEncoding (classTableBits T M) CodeB
  let tab : Program _ (List (ClassFn T M × ClassFn T M)) I (classTableBits T M) := projectFirst _ _
  let code : Program _ (ℕ × ℕ × ℕ) I CodeB := projectSecond (classTableBits T M) CodeB
  let tag : Program _ ℕ I NB := (projectFirst NB _).comp code
  let a : Program _ ℕ I NB := (projectFirst NB NB).comp ((projectSecond NB _).comp code)
  let c : Program _ ℕ I NB := (projectSecond NB NB).comp ((projectSecond NB _).comp code)
  let isTag (t : ℕ) : Program _ Bool I BB := equal.comp (tag.fanout (constant I NB t))
  let lp (o : Bool) : Program _ (ClassFn T M) I E :=
    (letterClassProgram T M letterP).comp (a.fanout (constant I BB o))
  let get (i : Program _ ℕ I NB) : Program _ (ClassFn T M × ClassFn T M) I P :=
    (selectFramedListGetD P (id, id)).comp (i.fanout tab)
  let p1 (g : Program _ (ClassFn T M × ClassFn T M) I P) : Program _ (ClassFn T M) I E := (projectFirst E E).comp g
  let p2 (g : Program _ (ClassFn T M × ClassFn T M) I P) : Program _ (ClassFn T M) I E := (projectSecond E E).comp g
  let cmp (x y : Program _ (ClassFn T M) I E) : Program _ (ClassFn T M) I E :=
    (composeClassProgram T M).comp (x.fanout y)
  let letterF : Program _ (ClassFn T M × ClassFn T M) I P := (lp false).fanout (lp true)
  let letterT : Program _ (ClassFn T M × ClassFn T M) I P := (lp true).fanout (lp false)
  let catR : Program _ (ClassFn T M × ClassFn T M) I P :=
    (cmp (p1 (get a)) (p1 (get c))).fanout (cmp (p2 (get c)) (p2 (get a)))
  let dualR : Program _ (ClassFn T M × ClassFn T M) I P := (p2 (get a)).fanout (p1 (get a))
  ifProgram (isTag 1) letterF (ifProgram (isTag 2) letterT (ifProgram (isTag 3) catR (ifProgram (isTag 4) dualR (constant I P (id, id)))))

include letter_run in
/-- Running the program `nodeClassFnsProgram T M letterP` on `(acc, c)` returns `nodeClassFnsCode T
M X acc c`. -/
theorem nodeClassFnsProgram_run (acc : List (ClassFn T M × ClassFn T M)) (c : ℕ × ℕ × ℕ) :
    (nodeClassFnsProgram T M letterP).run (acc, c) = nodeClassFnsCode T M X acc c := by
  obtain ⟨t, a, b⟩ := c
  simp only [nodeClassFnsProgram, ifProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, equal_run, constant_run, selectFramedListGetD_run, composeClassProgram_run,
    letterClassProgram_run T M X letterP letter_run, nodeClassFnsCode]
  by_cases h1 : t = 1
  · subst h1; simp [nodeClassFns]
  · by_cases h2 : t = 2
    · subst h2; simp [nodeClassFns]
    · by_cases h3 : t = 3
      · subst h3; simp [nodeClassFns, List.getD_eq_getElem?_getD]
      · by_cases h4 : t = 4
        · subst h4; simp [nodeClassFns, List.getD_eq_getElem?_getD]
        · simp [h1, h2, h3, h4, nodeClassFns]

/-- **One node of the pass over the word program**, input `(table, node)`. -/
def wordClassStepProgram : Program (List (ClassFn T M × ClassFn T M) × WordNode ℕ ℕ)
    (List (ClassFn T M × ClassFn T M)) (prodBitEncoding (classTableBits T M) wordNodeBits) (classTableBits T M) :=
  let tab := projectFirst (classTableBits T M) wordNodeBits
  (appendFramedList (classPairBits T M)).comp (tab.fanout ((singletonFramedList (classPairBits T M)).comp
    ((nodeClassFnsProgram T M letterP).comp (tab.fanout
      (wordNodeCodeProgram.comp (projectSecond (classTableBits T M) wordNodeBits))))))

include letter_run in
/-- Running the program `wordClassStepProgram T M letterP` on `(acc, x)` returns `wordClassStep T M
X acc x`. -/
theorem wordClassStepProgram_run (acc : List (ClassFn T M × ClassFn T M)) (x : WordNode ℕ ℕ) :
    (wordClassStepProgram T M letterP).run (acc, x) = wordClassStep T M X acc x := by
  simp only [wordClassStepProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    wordNodeCodeProgram_run, nodeClassFnsProgram_run T M X letterP letter_run, nodeClassFnsCode_code,
    singletonFramedList_run, appendFramedList_run]
  rfl

/-- The uniform bound of the bits of a class function. -/
abbrev classBitBound : ℕ := finBitEncodingUniformBound (Fintype.card (ClassFn T M))

/-- The bit size of a class map is at most the class bound. -/
theorem classFnBits_size_le (φ : ClassFn T M) : (classFnBits T M).size φ ≤ classBitBound T M :=
  finTypeBits_size_le _ φ

/-- The bit size of a class pair is at most three times the class bound plus one. -/
theorem classPairBits_size_le (p : ClassFn T M × ClassFn T M) :
    (classPairBits T M).size p ≤ 3 * classBitBound T M + 1 := by
  have h1 := classFnBits_size_le T M p.1
  have h2 := classFnBits_size_le T M p.2
  have e : (classPairBits T M).size p = 2 * (classFnBits T M).size p.1 + 1 + (classFnBits T M).size p.2 :=
    prodBitEncoding_size _ _ _
  omega

/-- The constant of the prefix bound of the pass over the word program. -/
def wordClassConstant : ℕ := 2 * (3 * classBitBound T M + 2) + 2

include letter_run in
/-- The intermediate states of the class fold are bounded by a monomial in the input size. -/
theorem wordClass_prefixBound :
    TM2ThreadedListFold.IntermediateStateSizeBound (classTableBits T M) wordNodeBits
      (wordClassStepProgram T M letterP).run (monomialMajorant (wordClassConstant T M) 1) := by
  intro acc entries consumed remaining hsplit
  have hin : (TM2ThreadedListFold.inputEncoding (classTableBits T M) wordNodeBits).size (acc, entries) =
      2 * (classTableBits T M).size acc + 1 + (listBitEncoding wordNodeBits).size entries :=
    prodBitEncoding_size _ _ _
  generalize (TM2ThreadedListFold.inputEncoding (classTableBits T M) wordNodeBits).size (acc, entries) = n at hin ⊢
  have run : TM2ThreadedListFold.stateAfter (wordClassStepProgram T M letterP).run acc consumed =
      consumed.foldl (wordClassStep T M X) acc := by
    simp only [TM2ThreadedListFold.stateAfter, wordClassStepProgram_run T M X letterP letter_run]
  rw [run]
  have hlen : ∀ (xs : List (WordNode ℕ ℕ)) (a : List (ClassFn T M × ClassFn T M)),
      (xs.foldl (wordClassStep T M X) a).length = a.length + xs.length := by
    intro xs
    induction xs with
    | nil => intro a; simp
    | cons x xs ih => intro a; rw [List.foldl_cons, ih]; simp [wordClassStep]; omega
  have hsz := listBitEncoding_size_le (classPairBits T M) (consumed.foldl (wordClassStep T M X) acc)
    (3 * classBitBound T M + 1) (fun p _ => classPairBits_size_le T M p)
  rw [hlen] at hsz
  have l1 : acc.length ≤ (classTableBits T M).size acc := length_le_listBitEncodingSize (classPairBits T M) acc
  have l2 : entries.length ≤ (listBitEncoding wordNodeBits).size entries :=
    length_le_listBitEncodingSize wordNodeBits entries
  have l3 : consumed.length ≤ entries.length := by rw [hsplit]; simp
  have hl : acc.length + consumed.length ≤ n := by omega
  have k1 : (acc.length + consumed.length) * (3 * classBitBound T M + 1 + 1) ≤ n * (3 * classBitBound T M + 2) :=
    Nat.mul_le_mul hl (by omega)
  rw [monomialMajorant_eval, pow_one]
  unfold wordClassConstant
  nlinarith

/-- **The table of the class functions of the words of a word program and of their duals**, by one pass. -/
def wordClassTableProgram : Program WordProgram (List (ClassFn T M × ClassFn T M)) (listBitEncoding wordNodeBits)
    (classTableBits T M) :=
  (threadedListFold (classTableBits T M) wordNodeBits (wordClassStepProgram T M letterP) (wordClassConstant T M) 1
    (wordClass_prefixBound T M X letterP letter_run)).comp
    ((constant _ (classTableBits T M) []).fanout (Program.identity _))

/-- Running the program `wordClassTableProgram T M X letterP letter_run` on `ws` returns
`wordClassTable T M X ws`. -/
theorem wordClassTableProgram_run (ws : WordProgram) :
    (wordClassTableProgram T M X letterP letter_run).run ws = wordClassTable T M X ws := by
  simp only [wordClassTableProgram, Program.comp_run, Program.fanout_run, constant_run, Program.identity_run,
    threadedListFold_run, TM2ThreadedListFold.foldWords]
  simp only [wordClassStepProgram_run T M X letterP letter_run]
  rfl

/-- **The class function of a token** read off the table of the word program, as a program. -/
def tokenClassFnProgram : Program (CToken × List (ClassFn T M × ClassFn T M)) (ClassFn T M)
    (prodBitEncoding ctokenBits (classTableBits T M)) (classFnBits T M) :=
  let E := classFnBits T M
  let I := prodBitEncoding ctokenBits (classTableBits T M)
  let tok : Program _ CToken I ctokenBits := projectFirst _ _
  let tab : Program _ (List (ClassFn T M × ClassFn T M)) I (classTableBits T M) := projectSecond _ _
  let rest := prodBitEncoding NB (prodBitEncoding PB PB)
  let ports : Program _ ((ℕ × Bool) × (ℕ × Bool)) I (prodBitEncoding PB PB) :=
    (projectSecond NB (prodBitEncoding PB PB)).comp ((projectSecond NB rest).comp tok)
  let tag : Program _ ℕ I NB := (projectFirst NB rest).comp tok
  let num : Program _ ℕ I NB := (projectFirst NB (prodBitEncoding PB PB)).comp ((projectSecond NB rest).comp tok)
  let q1 : Program _ (ℕ × Bool) I PB := (projectFirst PB PB).comp ports
  let q2 : Program _ (ℕ × Bool) I PB := (projectSecond PB PB).comp ports
  let isTag (t : ℕ) : Program _ Bool I BB := equal.comp (tag.fanout (constant I NB t))
  let get (q : Program _ (ℕ × Bool) I PB) : Program _ (ClassFn T M × ClassFn T M) I (classPairBits T M) :=
    (selectFramedListGetD (classPairBits T M) (id, id)).comp (((projectFirst NB BB).comp q).fanout tab)
  let flag (q : Program _ (ℕ × Bool) I PB) : Program _ Bool I BB := (projectSecond NB BB).comp q
  let port (q : Program _ (ℕ × Bool) I PB) : Program _ (ClassFn T M) I E :=
    ifProgram (flag q) ((projectSecond E E).comp (get q)) ((projectFirst E E).comp (get q))
  let dualPort (q : Program _ (ℕ × Bool) I PB) : Program _ (ClassFn T M) I E :=
    ifProgram (flag q) ((projectFirst E E).comp (get q)) ((projectSecond E E).comp (get q))
  let coupon : Program _ (ClassFn T M) I E := (selectFramedListGetD E id).comp (num.fanout (constant I
    (listBitEncoding E)
      (List.ofFn fun k : Fin R.signature.coupons => LiftedLetters.ExtClass.word (R.signature.output k))))
  let letter : Program _ (ClassFn T M) I E :=
    (selectFramedListGetD E id).comp (num.fanout (constant I (listBitEncoding E)
      (List.ofFn fun a : Fin R.letters => (LiftedLetters.ExtClass.step a : ClassFn T M))))
  ifProgram (isTag 0) coupon (ifProgram (orBoolProgram.comp ((isTag 1).fanout (isTag 7))) letter (ifProgram (isTag 2) (port q2)
    (ifProgram (isTag 3) (port q1) (ifProgram (isTag 4) ((composeClassProgram T M).comp ((port q1).fanout (dualPort q1)))
      (constant I E id)))))

/-- Running the program `tokenClassFnProgram T M` on `(t, table)` returns `tokenClassFnOf T M table
t`. -/
theorem tokenClassFnProgram_run (t : CToken) (table : List (ClassFn T M × ClassFn T M)) :
    (tokenClassFnProgram T M).run (t, table) = tokenClassFnOf T M table t := by
  obtain ⟨tag, num, ⟨i₁, b₁⟩, ⟨i₂, b₂⟩⟩ := t
  simp only [tokenClassFnProgram, ifProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, equal_run, constant_run, selectFramedListGetD_run, composeClassProgram_run,
    orBoolProgram_run, tokenClassFnOf, List.getD_eq_getElem?_getD]
  by_cases h0 : tag = 0
  · subst h0; simp
  · by_cases h17 : tag = 1 ∨ tag = 7
    · simp [h0, h17]
    · by_cases h2 : tag = 2
      · subst h2; cases b₂ <;> simp
      · by_cases h3 : tag = 3
        · subst h3; cases b₁ <;> simp
        · by_cases h4 : tag = 4
          · subst h4; cases b₁ <;> simp
          · simp [h0, h17, h2, h3, h4]

/-- The encoding of a token with a class function. -/
abbrev tokenClassBits : BitEncoding (CToken × ClassFn T M) := prodBitEncoding ctokenBits (classFnBits T M)

/-- A token with the class function of its node, as a program. -/
def tokenClassEntryProgram : Program (CToken × List (ClassFn T M × ClassFn T M)) (CToken × ClassFn T M)
    (prodBitEncoding ctokenBits (classTableBits T M)) (tokenClassBits T M) :=
  (projectFirst ctokenBits (classTableBits T M)).fanout (tokenClassFnProgram T M)

/-! ### The stack reading of the offsets as a program -/

/-- The encoding of the entry of a variable. -/
abbrev occOffsetBits : BitEncoding (OccOffset T M) := finTypeBits (OccOffset T M)

/-- The encoding of an entry of the stack: the class function of the output word and the entries of the variables. -/
abbrev classEntryBits : BitEncoding (ClassFn T M × List (OccOffset T M)) :=
  prodBitEncoding (classFnBits T M) (listBitEncoding (occOffsetBits T M))

/-- The encoding of the stack. -/
abbrev classStackBits : BitEncoding (List (ClassFn T M × List (OccOffset T M))) := listBitEncoding (classEntryBits T M)

/-- The offset of an occurrence composed with a class function, as a program. -/
def offsetComposeProgram : Program (OccOffset T M × ClassFn T M) (OccOffset T M)
    (prodBitEncoding (occOffsetBits T M) (classFnBits T M)) (occOffsetBits T M) :=
  ofFiniteDomain _ _ fun p => p.1.map fun q => (q.1, q.2 ∘ p.2)

/-- The entry of the occurrence of a coupon number, as a program. -/
def couponEntryProgram : Program ℕ (OccOffset T M) NB (occOffsetBits T M) :=
  (ofFiniteDomain (optionBitEncoding (finBitEncoding R.signature.coupons)) (occOffsetBits T M)
    fun o => o.map fun k => (k, (id : ClassFn T M))).comp (tokenLetterProgram R.signature.coupons)

/-- Running the program `couponEntryProgram T M` on `a` returns `(tokenCoupon R.signature a).map fun
k => (k, (id : ClassFn T M))`. -/
theorem couponEntryProgram_run (a : ℕ) :
    (couponEntryProgram T M).run a = (tokenCoupon R.signature a).map fun k => (k, (id : ClassFn T M)) := by
  simp only [couponEntryProgram, Program.comp_run, ofFiniteDomain_run, tokenLetterProgram_run_lt]
  rfl

/-- **One token of the stack reading of the offsets of the classes** as a program, input
`(stack, (token, class function))`. -/
def classOffsetStepProgram : Program (List (ClassFn T M × List (OccOffset T M)) × (CToken × ClassFn T M))
    (List (ClassFn T M × List (OccOffset T M))) (prodBitEncoding (classStackBits T M) (tokenClassBits T M))
    (classStackBits T M) :=
  let E := classFnBits T M
  let O := listBitEncoding (occOffsetBits T M)
  let SB := classStackBits T M
  let I := prodBitEncoding SB (tokenClassBits T M)
  let st : Program _ (List (ClassFn T M × List (OccOffset T M))) I SB := projectFirst _ _
  let tp : Program _ (CToken × ClassFn T M) I (tokenClassBits T M) := projectSecond SB (tokenClassBits T M)
  let tok : Program _ CToken I ctokenBits := (projectFirst ctokenBits E).comp tp
  let ψ : Program _ (ClassFn T M) I E := (projectSecond ctokenBits E).comp tp
  let rest := prodBitEncoding NB (prodBitEncoding PB PB)
  let tag : Program _ ℕ I NB := (projectFirst NB rest).comp tok
  let num : Program _ ℕ I NB := (projectFirst NB (prodBitEncoding PB PB)).comp ((projectSecond NB rest).comp tok)
  let isTag (t : ℕ) : Program _ Bool I BB := equal.comp (tag.fanout (constant I NB t))
  let entryAt (k : ℕ) : Program _ (ClassFn T M × List (OccOffset T M)) I (classEntryBits T M) :=
    (selectFramedListGetD (classEntryBits T M) (id, [])).comp ((constant I NB k).fanout st)
  let e1 (k : ℕ) : Program _ (ClassFn T M) I E := (projectFirst E O).comp (entryAt k)
  let e2 (k : ℕ) : Program _ (List (OccOffset T M)) I O := (projectSecond E O).comp (entryAt k)
  let drop (k : ℕ) : Program _ (List (ClassFn T M × List (OccOffset T M))) I SB :=
    (dropVariableFramedList (classEntryBits T M)).comp ((constant I NB k).fanout st)
  let mapR (l : Program _ (List (OccOffset T M)) I O) (h : Program _ (ClassFn T M) I E) :
      Program _ (List (OccOffset T M)) I O :=
    (mapFramedList (offsetComposeProgram T M)).comp
      ((attachRetainedToFramedList (occOffsetBits T M) E).comp (l.fanout h))
  let app (l l' : Program _ (List (OccOffset T M)) I O) : Program _ (List (OccOffset T M)) I O :=
    (appendFramedList (occOffsetBits T M)).comp (l.fanout l')
  let push (h : Program _ (ClassFn T M) I E) (l : Program _ (List (OccOffset T M)) I O)
      (s : Program _ (List (ClassFn T M × List (OccOffset T M))) I SB) :
      Program _ (List (ClassFn T M × List (OccOffset T M))) I SB :=
    (consFramedList (classEntryBits T M)).comp ((h.fanout l).fanout s)
  let cmp (x y : Program _ (ClassFn T M) I E) : Program _ (ClassFn T M) I E :=
    (composeClassProgram T M).comp (x.fanout y)
  let idC : Program _ (ClassFn T M) I E := constant I E id
  let noneE : Program _ (List (OccOffset T M)) I O := constant I O [none]
  let nil : Program _ (List (OccOffset T M)) I O := constant I O []
  let occE : Program _ (List (OccOffset T M)) I O :=
    (singletonFramedList (occOffsetBits T M)).comp ((couponEntryProgram T M).comp num)
  let compR := push (e1 0) (app (e2 1) (e2 0)) (drop 2)
  let tens_r := push (cmp (e1 1) (e1 0)) (app (mapR (e2 1) (e1 0)) (e2 0)) (drop 2)
  let letterR := push (cmp (e1 0) ψ) (app (e2 0) noneE) (drop 1)
  ifProgram (isTag 8) compR (ifProgram (isTag 9) tens_r (ifProgram (isTag 7) letterR (ifProgram (isTag 0) (push ψ occE st)
    (ifProgram (isTag 1) (push ψ noneE st) (ifProgram (isTag 6) (push idC nil st) (push ψ nil st))))))

/-- Running the program `classOffsetStepProgram T M` on `(st, tp)` returns `classOffsetStep T M st
tp`. -/
theorem classOffsetStepProgram_run (st : List (ClassFn T M × List (OccOffset T M))) (tp : CToken × ClassFn T M) :
    (classOffsetStepProgram T M).run (st, tp) = classOffsetStep T M st tp := by
  obtain ⟨⟨tag, num, q1, q2⟩, ψ⟩ := tp
  simp only [classOffsetStepProgram, ifProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, equal_run, constant_run, selectFramedListGetD_run, dropVariableFramedList_run,
    mapFramedList_run, attachRetainedToFramedList_run, appendFramedList_run, consFramedList_run,
    singletonFramedList_run, composeClassProgram_run, couponEntryProgram_run, List.map_map, classOffsetStep]
  by_cases h8 : tag = 8
  · subst h8; simp
  · by_cases h9 : tag = 9
    · subst h9
      simp [offsetComposeProgram, Function.comp_def]
    · by_cases h7 : tag = 7
      · subst h7; simp
      · by_cases h0 : tag = 0
        · subst h0; simp
        · by_cases h1 : tag = 1
          · subst h1; simp
          · by_cases h6 : tag = 6
            · subst h6; simp
            · simp [h8, h9, h7, h0, h1, h6]

/-! ### The size of the stack -/

/-- The number of entries and offsets of a stack. -/
def classStackCount (st : List (ClassFn T M × List (OccOffset T M))) : ℕ :=
  st.length + (st.map fun e => e.2.length).sum

omit [Fintype H] in
/-- The stack count of a stack headed by `e` adds one and the length of `e`. -/
theorem classStackCount_cons (e : ClassFn T M × List (OccOffset T M)) (st : List (ClassFn T M × List (OccOffset T M))) :
    classStackCount T M (e :: st) = 1 + e.2.length + classStackCount T M st := by
  simp [classStackCount]
  omega

omit [Fintype H] in
/-- **One token adds at most two entries or offsets to the stack.** -/
theorem classStackCount_classOffsetStep (st : List (ClassFn T M × List (OccOffset T M))) (tp : CToken × ClassFn T M) :
    classStackCount T M (classOffsetStep T M st tp) ≤ classStackCount T M st + 2 := by
  unfold classOffsetStep
  split_ifs
  · rcases st with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · simp [classStackCount]
    · simp [classStackCount]
    · simp [classStackCount]; omega
  · rcases st with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · simp [classStackCount]
    · simp [classStackCount]
    · simp [classStackCount]; omega
  · rcases st with _ | ⟨a, rest⟩
    · simp [classStackCount]
    · simp [classStackCount]; omega
  · simp only [classStackCount_cons, List.length_cons, List.length_nil]; omega
  · simp only [classStackCount_cons, List.length_cons, List.length_nil]; omega
  · simp only [classStackCount_cons, List.length_nil]; omega
  · simp only [classStackCount_cons, List.length_nil]; omega

omit [Fintype H] in
/-- Folding the class offset step does not increase the stack count beyond the consumed tokens. -/
theorem classStackCount_foldl (st : List (ClassFn T M × List (OccOffset T M))) :
    ∀ consumed : List (CToken × ClassFn T M),
      classStackCount T M (consumed.foldl (classOffsetStep T M) st) ≤ classStackCount T M st + 2 * consumed.length
  | [] => by simp
  | tp :: consumed => by
      rw [List.foldl_cons]
      have h1 := classStackCount_foldl (classOffsetStep T M st tp) consumed
      have h2 := classStackCount_classOffsetStep T M st tp
      simp only [List.length_cons]
      omega

/-- The uniform bound of the bits of the entry of a variable. -/
abbrev occOffsetBound : ℕ := finBitEncodingUniformBound (Fintype.card (OccOffset T M))

/-- The bit size of an occurrence offset is at most the offset bound. -/
theorem occOffsetBits_size_le (x : OccOffset T M) : (occOffsetBits T M).size x ≤ occOffsetBound T M :=
  finTypeBits_size_le _ x

omit [Fintype H] in
/-- Summing an affine function of the entry lengths over a stack, in closed form. -/
theorem classStackCount_sum (A B : ℕ) : ∀ st : List (ClassFn T M × List (OccOffset T M)),
    (st.map fun e => A + B * e.2.length).sum = A * st.length + B * (st.map fun e => e.2.length).sum
  | [] => by simp
  | a :: st => by
      simp only [List.map_cons, List.sum_cons, List.length_cons, classStackCount_sum A B st]
      ring

/-- The constant of the bits of an entry of the stack per entry and offset. -/
abbrev classStackConstant : ℕ := 2 * classBitBound T M + 4 + 2 * (occOffsetBound T M + 1)

/-- **A stack has at most a constant number of bits per entry and offset.** -/
theorem classStackBits_size_le (st : List (ClassFn T M × List (OccOffset T M))) :
    (classStackBits T M).size st ≤ 2 * (classStackConstant T M * classStackCount T M st + 1) := by
  have hf : ∀ e : ClassFn T M × List (OccOffset T M), (classEntryBits T M).size e ≤
      2 * classBitBound T M + 3 + 2 * (occOffsetBound T M + 1) * e.2.length := by
    intro e
    have e1 : (classEntryBits T M).size e =
        2 * (classFnBits T M).size e.1 + 1 + (listBitEncoding (occOffsetBits T M)).size e.2 :=
      prodBitEncoding_size _ _ _
    have h1 := classFnBits_size_le T M e.1
    have h2 := listBitEncoding_size_le (occOffsetBits T M) e.2 (occOffsetBound T M)
      (fun x _ => occOffsetBits_size_le T M x)
    nlinarith
  have h : (classStackBits T M).size st ≤ 2 * ((st.map fun e => 2 * classBitBound T M + 3 +
      2 * (occOffsetBound T M + 1) * e.2.length).sum + st.length + 1) :=
    CompileProg.listSize_le_sum (classEntryBits T M)
      (fun e => 2 * classBitBound T M + 3 + 2 * (occOffsetBound T M + 1) * e.2.length) hf st
  rw [classStackCount_sum] at h
  have hc : classStackCount T M st = st.length + (st.map fun e => e.2.length).sum := rfl
  rw [hc]
  unfold classStackConstant
  generalize classBitBound T M = b at h ⊢
  generalize occOffsetBound T M = o at h ⊢
  generalize st.length = l at h ⊢
  generalize (st.map fun e => e.2.length).sum = m at h ⊢
  have e : (2 * b + 4 + 2 * (o + 1)) * (l + m) =
      (2 * b + 3) * l + 2 * (o + 1) * m + l + (2 * (o + 1) * l + (2 * b + 4) * m) := by ring
  rw [e]
  omega

/-- The stack count is at most the bit size of the stack. -/
theorem classStackCount_le_size (st : List (ClassFn T M × List (OccOffset T M))) :
    classStackCount T M st ≤ (classStackBits T M).size st := by
  have h : (st.map fun e => e.2.length).sum + st.length ≤ (classStackBits T M).size st :=
    CompileProg.sum_le_listSize (classEntryBits T M) (fun e => e.2.length) (by
    intro e
    have e1 : (classEntryBits T M).size e =
        2 * (classFnBits T M).size e.1 + 1 + (listBitEncoding (occOffsetBits T M)).size e.2 :=
      prodBitEncoding_size _ _ _
    have h2 : e.2.length ≤ (listBitEncoding (occOffsetBits T M)).size e.2 :=
      length_le_listBitEncodingSize (occOffsetBits T M) e.2
    omega) st
  unfold classStackCount
  omega

/-- The constant of the prefix bound of the stack reading. -/
def classConstant : ℕ := 4 * classStackConstant T M + 2

/-- The intermediate states of the class offset fold are bounded by a monomial in the input size. -/
theorem classFold_prefixBound :
    TM2ThreadedListFold.IntermediateStateSizeBound (classStackBits T M) (tokenClassBits T M)
      (classOffsetStepProgram T M).run (monomialMajorant (classConstant T M) 1) := by
  intro st entries consumed remaining hsplit
  have hin : (TM2ThreadedListFold.inputEncoding (classStackBits T M) (tokenClassBits T M)).size (st, entries) =
      2 * (classStackBits T M).size st + 1 + (listBitEncoding (tokenClassBits T M)).size entries :=
    prodBitEncoding_size _ _ _
  generalize (TM2ThreadedListFold.inputEncoding (classStackBits T M) (tokenClassBits T M)).size (st, entries) = n
    at hin ⊢
  have run : TM2ThreadedListFold.stateAfter (classOffsetStepProgram T M).run st consumed =
      consumed.foldl (classOffsetStep T M) st := by
    simp only [TM2ThreadedListFold.stateAfter, classOffsetStepProgram_run]
  rw [run]
  have h1 := classStackBits_size_le T M (consumed.foldl (classOffsetStep T M) st)
  have h2 := classStackCount_foldl T M st consumed
  have h3 := classStackCount_le_size T M st
  have l2 : entries.length ≤ (listBitEncoding (tokenClassBits T M)).size entries :=
    length_le_listBitEncodingSize (tokenClassBits T M) entries
  have l3 : consumed.length ≤ entries.length := by rw [hsplit]; simp
  have hc : classStackCount T M (consumed.foldl (classOffsetStep T M) st) ≤ 2 * n := by omega
  have k : classStackConstant T M * classStackCount T M (consumed.foldl (classOffsetStep T M) st) ≤
      classStackConstant T M * (2 * n) := Nat.mul_le_mul (le_refl _) hc
  rw [monomialMajorant_eval, pow_one]
  unfold classConstant
  nlinarith

/-- **The stack reading of the offsets of the classes of the tokens**, by one pass. -/
def classFoldProgram : Program (List (ClassFn T M × List (OccOffset T M)) × List (CToken × ClassFn T M))
    (List (ClassFn T M × List (OccOffset T M)))
    (TM2ThreadedListFold.inputEncoding (classStackBits T M) (tokenClassBits T M)) (classStackBits T M) :=
  threadedListFold (classStackBits T M) (tokenClassBits T M) (classOffsetStepProgram T M) (classConstant T M) 1
    (classFold_prefixBound T M)

/-- Running the program `classFoldProgram T M` on `(st, es)` returns `es.foldl (classOffsetStep T M)
st`. -/
theorem classFoldProgram_run (st : List (ClassFn T M × List (OccOffset T M))) (es : List (CToken × ClassFn T M)) :
    (classFoldProgram T M).run (st, es) = es.foldl (classOffsetStep T M) st := by
  simp only [classFoldProgram, threadedListFold_run, TM2ThreadedListFold.foldWords]
  simp only [classOffsetStepProgram_run]

/-- The encoding of an occurrence with its class. -/
abbrev occClassBits : BitEncoding (Option (Fin R.signature.coupons × T.ExtClass M)) :=
  finTypeBits (Option (Fin R.signature.coupons × T.ExtClass M))

/-- **The coupons and the classes of the occurrences of the variables of the text** from the exterior class, from the
tokens of the compressed expression and its word program. -/
def occClassesProgram : Program (List CToken × WordProgram) (List (Option (Fin R.signature.coupons × T.ExtClass M)))
    (prodBitEncoding (listBitEncoding ctokenBits) (listBitEncoding wordNodeBits))
    (listBitEncoding (occClassBits T M)) :=
  let I := prodBitEncoding (listBitEncoding ctokenBits) (listBitEncoding wordNodeBits)
  let toks : Program _ (List CToken) I (listBitEncoding ctokenBits) := projectFirst _ _
  let ws : Program _ WordProgram I (listBitEncoding wordNodeBits) := projectSecond _ _
  let table := (wordClassTableProgram T M X letterP letter_run).comp ws
  let annotated : Program _ (List (CToken × ClassFn T M)) I (listBitEncoding (tokenClassBits T M)) :=
    (mapFramedList (tokenClassEntryProgram T M)).comp ((attachRetainedToFramedList ctokenBits
      (classTableBits T M)).comp (toks.fanout table))
  let stack := (classFoldProgram T M).comp ((constant I (classStackBits T M) []).fanout annotated)
  let top := (selectFramedListGetD (classEntryBits T M) (id, [])).comp ((constant I NB 0).fanout stack)
  (mapFramedList (ofFiniteDomain (occOffsetBits T M) (occClassBits T M)
      fun o => o.map fun p => (p.1, p.2 (LiftedLetters.ExtClass.root T M)))).comp
    ((projectSecond (classFnBits T M) (listBitEncoding (occOffsetBits T M))).comp top)

/-- **The program lists the coupons and the classes of the occurrences of the variables of the text**, read from the
exterior class by the class functions of the output words. -/
theorem occClassesProgram_run (c : CExpr R.signature) (ws : WordProgram) :
    (occClassesProgram T M X letterP letter_run).run (c.tokens, ws) =
      CExpr.occAt (fun g => LiftedLetters.ExtClass.word (outLettersC X ws g)) (LiftedLetters.ExtClass.root T M) c := by
  have ha : (c.tokens.map fun t => (tokenClassEntryProgram T M).run (t, wordClassTable T M X ws)) =
      c.tokens.map fun t => (t, tokenClassFn T M X ws t) := by
    refine List.map_congr_left fun t _ => ?_
    simp only [tokenClassEntryProgram, Program.fanout_run, projectFirst_run, tokenClassFnProgram_run,
      tokenClassFnOf_table]
  rw [← occAt_of_tokens T M X ws c]
  simp only [occClassesProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    constant_run, wordClassTableProgram_run, attachRetainedToFramedList_run, mapFramedList_run, List.map_map,
    Function.comp_def, ha, classFoldProgram_run, selectFramedListGetD_run]
  rfl

end Programs

end SymPlGH.Record.Direct
