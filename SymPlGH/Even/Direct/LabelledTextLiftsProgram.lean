module

public import SymPlGH.Even.Direct.LabelledTextLifts
public import SymPlGH.Even.Direct.Compile.CompileProgramWindowsFold
public import SymPlGH.Encoding.FinListUniformSize

/-!
# The kinds of the variables of the text at the lifts, as a program

Lemmas 14.35 and 14.37. The kinds of the variables of the text at the lifts are computed in polynomial
time from the tokens of the compressed expression and its word program:

* `wordPermTableProgram`: one pass over the word program gives the permutation of the word of every node and of its
  dual (`foldl_wordPermStep`; a concatenation multiplies in traversal order, a dual exchanges the two);
* `tokenPermProgram`: the permutation of the output word of the node of every token, read off that table;
* `liftFoldProgram`: one pass over the tokens with a stack of offsets (`liftOffsetStep`,
  `foldl_liftOffsetStep_tokens`), every intermediate stack linear in the input (`liftFold_prefixBound`);
* `liftKindsProgram`: the kinds at the lifts from the root lift `1` (`liftKindsProgram_run`);
* `labelledKindProgram`: for the route, the kinds of the labelled record route at the state of a context
  (`labelledKindProgram_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct.CompileProg (NB BB PB ifProgram ifProgram_run wordNodeCodeProgram wordNodeCodeProgram_run CodeB)
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## Elements of a finite type as bits -/

/-- **The bit encoding of an element of a finite type** by its number. -/
def finTypeBits (α : Type) [Fintype α] : BitEncoding α where
  encode a := (finBitEncoding (Fintype.card α)).encode (Fintype.equivFin α a)
  decode bits := ((finBitEncoding (Fintype.card α)).decode bits).map (Fintype.equivFin α).symm
  decode_encode a := by
    rw [(finBitEncoding (Fintype.card α)).decode_encode]
    simp

/-- The bit size of an element of a finite type is at most the uniform bound. -/
theorem finTypeBits_size_le (α : Type) [Fintype α] (a : α) :
    (finTypeBits α).size a ≤ finBitEncodingUniformBound (Fintype.card α) :=
  finBitEncoding_size_le_uniformBound _ _

/-! ## The permutations of the words of a word program -/

section Words

variable {L : ExactFieldPresentation} {R R' : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters R' R.letters H) (X : CompressedExpansion R.signature)

/-- The permutation of a word and of its dual. -/
def wordPermPair (w : Word) : H × H :=
  (wordPerm T.σ (w.map X.letterOf), wordPerm T.σ ((WordNode.dualWord w).map X.letterOf))

/-- **The permutations of the word of a node and of its dual** from those of the earlier nodes. -/
def nodePerms (acc : List (H × H)) : WordNode ℕ ℕ → H × H
  | .empty => (1, 1)
  | .letter a o => (T.σ (X.letterOf (a, o)), T.σ (X.letterOf (a, !o)))
  | .cat x y => ((acc.getD y (1, 1)).1 * (acc.getD x (1, 1)).1, (acc.getD x (1, 1)).2 * (acc.getD y (1, 1)).2)
  | .dual x => ((acc.getD x (1, 1)).2, (acc.getD x (1, 1)).1)

/-- One node of the word program: its permutations appended. -/
def wordPermStep (acc : List (H × H)) (node : WordNode ℕ ℕ) : List (H × H) := acc ++ [nodePerms T X acc node]

/-- The permutation pair at an index is the pair of the word there. -/
theorem getD_map_wordPermPair (acc : List Word) (i : ℕ) :
    (acc.map (wordPermPair T X)).getD i (1, 1) = wordPermPair T X (acc.getD i []) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases acc[i]? <;> rfl

/-- The node permutations on the pairs of words are the pair of the read word. -/
theorem nodePerms_read (acc : List Word) (node : WordNode ℕ ℕ) :
    nodePerms T X (acc.map (wordPermPair T X)) node = wordPermPair T X (node.read fun i => acc.getD i []) := by
  cases node with
  | empty => rfl
  | letter a o =>
      simp [nodePerms, wordPermPair, WordNode.read, WordNode.dualWord]
  | cat x y =>
      simp only [nodePerms, getD_map_wordPermPair, wordPermPair, WordNode.read, List.map_append, wordPerm_append,
        WordNode.dualWord_append]
  | dual x =>
      simp only [nodePerms, getD_map_wordPermPair, wordPermPair, WordNode.read, dualWord_dualWord]

/-- **The pass over the word program lists the permutations of the words of its nodes and of their duals.** -/
theorem foldl_wordPermStep : ∀ (ws : WordProgram) (acc : List Word),
    ws.foldl (wordPermStep T X) (acc.map (wordPermPair T X)) = (WordProgram.readsFrom acc ws).map (wordPermPair T X)
  | [], _ => rfl
  | n :: rest, acc => by
      rw [List.foldl_cons, WordProgram.readsFrom, ← foldl_wordPermStep rest]
      congr 1
      simp [wordPermStep, nodePerms_read]

/-- **The table of the permutations of the words of a word program and of their duals.** -/
def wordPermTable (ws : WordProgram) : List (H × H) := ws.foldl (wordPermStep T X) []

/-- The table of word permutations at an index is the pair of the word there. -/
theorem wordPermTable_getD (ws : WordProgram) (i : ℕ) :
    (wordPermTable T X ws).getD i (1, 1) = wordPermPair T X (ws.word i) := by
  have h := foldl_wordPermStep T X ws []
  simp only [List.map_nil] at h
  rw [wordPermTable, h, getD_map_wordPermPair]
  rfl

/-- The port word permutation is read off the table. -/
theorem portWordPerm_table (ws : WordProgram) (q : ℕ × Bool) :
    portWordPerm T X ws q =
      if q.2 then ((wordPermTable T X ws).getD q.1 (1, 1)).2 else ((wordPermTable T X ws).getD q.1 (1, 1)).1 := by
  rw [wordPermTable_getD]
  obtain ⟨i, b⟩ := q
  cases b <;> simp [portWordPerm, portWordAt, wordPermPair]

/-- The dual port permutation is read off the table. -/
theorem dualPortPerm_table (ws : WordProgram) (q : ℕ × Bool) :
    dualPortPerm T X ws q =
      if q.2 then ((wordPermTable T X ws).getD q.1 (1, 1)).1 else ((wordPermTable T X ws).getD q.1 (1, 1)).2 := by
  rw [wordPermTable_getD]
  obtain ⟨i, b⟩ := q
  cases b <;> simp [dualPortPerm, portWordAt, wordPermPair, dualWord_dualWord]

/-- The permutations of a node from its code. -/
def nodePermsCode (acc : List (H × H)) (c : ℕ × ℕ × ℕ) : H × H :=
  if c.1 = 1 then nodePerms T X acc (.letter c.2.1 false)
  else if c.1 = 2 then nodePerms T X acc (.letter c.2.1 true)
  else if c.1 = 3 then nodePerms T X acc (.cat c.2.1 c.2.2)
  else if c.1 = 4 then nodePerms T X acc (.dual c.2.1)
  else nodePerms T X acc .empty

/-- The node permutations on a node code are those on the node. -/
theorem nodePermsCode_code (acc : List (H × H)) (x : WordNode ℕ ℕ) :
    nodePermsCode T X acc (wordNodeCode x) = nodePerms T X acc x := by
  rcases x with _ | ⟨a, _ | _⟩ | ⟨x, y⟩ | x <;> rfl

/-- The permutation of the output word of the node of a token, read off the table of the word program: of the
output word of a coupon, of the letter of a reader, of the port word of a table or an identity, of the word and its
dual at a cup. -/
def tokenPermOf (table : List (H × H)) (t : CToken) : H :=
  if t.1 = 0 then (List.ofFn fun k : Fin R.signature.coupons => wordPerm T.σ (R.signature.output k)).getD t.2.1 1
  else if t.1 = 1 ∨ t.1 = 7 then (List.ofFn T.σ).getD t.2.1 1
  else if t.1 = 2 then
    (if t.2.2.2.2 then (table.getD t.2.2.2.1 (1, 1)).2 else (table.getD t.2.2.2.1 (1, 1)).1)
  else if t.1 = 3 then
    (if t.2.2.1.2 then (table.getD t.2.2.1.1 (1, 1)).2 else (table.getD t.2.2.1.1 (1, 1)).1)
  else if t.1 = 4 then
    (if t.2.2.1.2 then (table.getD t.2.2.1.1 (1, 1)).1 else (table.getD t.2.2.1.1 (1, 1)).2) *
      (if t.2.2.1.2 then (table.getD t.2.2.1.1 (1, 1)).2 else (table.getD t.2.2.1.1 (1, 1)).1)
  else 1

/-- The entry of a list of a function is its value in range and the default otherwise. -/
theorem getD_ofFn_eq {α : Type} {m : ℕ} (g : Fin m → α) (d : α) (i : ℕ) :
    (List.ofFn g).getD i d = if h : i < m then g ⟨i, h⟩ else d := by
  rw [List.getD_eq_getElem?_getD]
  split_ifs with h
  · simp [h]
  · simp [h]

/-- **The permutation of a token read off the table is the permutation of the output word of its node.** -/
theorem tokenPermOf_table (ws : WordProgram) (t : CToken) :
    tokenPermOf T (wordPermTable T X ws) t = tokenPerm T X ws t := by
  unfold tokenPermOf tokenPerm
  rw [getD_ofFn_eq, getD_ofFn_eq]
  have hl : ∀ a : ℕ, ((tokenLetter (R := R) a).map T.σ).getD 1 = if h : a < R.letters then T.σ ⟨a, h⟩ else 1 := by
    intro a
    unfold tokenLetter
    split_ifs <;> rfl
  simp only [hl, portWordPerm_table, dualPortPerm_table]

end Words

/-! ## The programs -/

section Programs

variable {L : ExactFieldPresentation} {R R' : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters R' R.letters H) (X : CompressedExpansion R.signature)
  (letterP : Program (ℕ × Bool) ℕ PB NB) (letter_run : ∀ x, letterP.run x = (X.letterOf x).val)

/-- The encoding of an element of `H`. -/
abbrev liftBits (H : Type) [Fintype H] : BitEncoding H := finTypeBits H

/-- The encoding of a pair of elements of `H`. -/
abbrev liftPairBits (H : Type) [Fintype H] : BitEncoding (H × H) := prodBitEncoding (liftBits H) (liftBits H)

/-- The encoding of the table of the permutations of the words. -/
abbrev liftTableBits (H : Type) [Fintype H] : BitEncoding (List (H × H)) := listBitEncoding (liftPairBits H)

/-- The product of two elements as a program. -/
def mulHProgram : Program (H × H) H (liftPairBits H) (liftBits H) := ofFiniteDomain _ _ fun p => p.1 * p.2

/-- Running the program `mulHProgram` on `p` returns `p.1 * p.2`. -/
@[simp] theorem mulHProgram_run (p : H × H) : (mulHProgram (H := H)).run p = p.1 * p.2 := rfl

/-- The permutation of a letter: of its datum letter. -/
def letterPermProgram : Program (ℕ × Bool) H PB (liftBits H) :=
  (selectFramedListGetD (liftBits H) 1).comp
    (letterP.fanout (constant PB (listBitEncoding (liftBits H)) (List.ofFn T.σ)))

include letter_run in
/-- Running the program `letterPermProgram T letterP` on `x` returns `T.σ (X.letterOf x)`. -/
theorem letterPermProgram_run (x : ℕ × Bool) : (letterPermProgram T letterP).run x = T.σ (X.letterOf x) := by
  simp only [letterPermProgram, Program.comp_run, Program.fanout_run, constant_run, selectFramedListGetD_run,
    letter_run]
  simp

/-- **The permutations of a node** from the table so far and its code, as a program. -/
def nodePermsProgram :
    Program (List (H × H) × (ℕ × ℕ × ℕ)) (H × H) (prodBitEncoding (liftTableBits H) CodeB) (liftPairBits H) :=
  let E := liftBits H
  let P := liftPairBits H
  let I := prodBitEncoding (liftTableBits H) CodeB
  let tab : Program _ (List (H × H)) I (liftTableBits H) := projectFirst _ _
  let code : Program _ (ℕ × ℕ × ℕ) I CodeB := projectSecond (liftTableBits H) CodeB
  let tag : Program _ ℕ I NB := (projectFirst NB _).comp code
  let a : Program _ ℕ I NB := (projectFirst NB NB).comp ((projectSecond NB _).comp code)
  let c : Program _ ℕ I NB := (projectSecond NB NB).comp ((projectSecond NB _).comp code)
  let isTag (t : ℕ) : Program _ Bool I BB := equal.comp (tag.fanout (constant I NB t))
  let lp (o : Bool) : Program _ H I E :=
    (letterPermProgram T letterP).comp (a.fanout (constant I BB o))
  let get (i : Program _ ℕ I NB) : Program _ (H × H) I P :=
    (selectFramedListGetD P (1, 1)).comp (i.fanout tab)
  let p1 (g : Program _ (H × H) I P) : Program _ H I E := (projectFirst E E).comp g
  let p2 (g : Program _ (H × H) I P) : Program _ H I E := (projectSecond E E).comp g
  let mul (x y : Program _ H I E) : Program _ H I E := mulHProgram.comp (x.fanout y)
  let letterF : Program _ (H × H) I P := (lp false).fanout (lp true)
  let letterT : Program _ (H × H) I P := (lp true).fanout (lp false)
  let catR : Program _ (H × H) I P := (mul (p1 (get c)) (p1 (get a))).fanout (mul (p2 (get a)) (p2 (get c)))
  let dualR : Program _ (H × H) I P := (p2 (get a)).fanout (p1 (get a))
  ifProgram (isTag 1) letterF (ifProgram (isTag 2) letterT (ifProgram (isTag 3) catR (ifProgram (isTag 4) dualR (constant I P (1, 1)))))

include letter_run in
/-- Running the program `nodePermsProgram T letterP` on `(acc, c)` returns `nodePermsCode T X acc
c`. -/
theorem nodePermsProgram_run (acc : List (H × H)) (c : ℕ × ℕ × ℕ) :
    (nodePermsProgram T letterP).run (acc, c) = nodePermsCode T X acc c := by
  obtain ⟨t, a, b⟩ := c
  simp only [nodePermsProgram, ifProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, equal_run, constant_run, selectFramedListGetD_run, mulHProgram_run,
    letterPermProgram_run T X letterP letter_run, nodePermsCode]
  by_cases h1 : t = 1
  · subst h1; simp [nodePerms]
  · by_cases h2 : t = 2
    · subst h2; simp [nodePerms]
    · by_cases h3 : t = 3
      · subst h3; simp [nodePerms, List.getD_eq_getElem?_getD]
      · by_cases h4 : t = 4
        · subst h4; simp [nodePerms, List.getD_eq_getElem?_getD]
        · simp [h1, h2, h3, h4, nodePerms]

/-- **One node of the pass over the word program**, input `(table, node)`. -/
def wordPermStepProgram : Program (List (H × H) × WordNode ℕ ℕ) (List (H × H))
    (prodBitEncoding (liftTableBits H) wordNodeBits) (liftTableBits H) :=
  let tab := projectFirst (liftTableBits H) wordNodeBits
  (appendFramedList (liftPairBits H)).comp (tab.fanout ((singletonFramedList (liftPairBits H)).comp
    ((nodePermsProgram T letterP).comp (tab.fanout
      (wordNodeCodeProgram.comp (projectSecond (liftTableBits H) wordNodeBits))))))

include letter_run in
/-- Running the program `wordPermStepProgram T letterP` on `(acc, x)` returns `wordPermStep T X acc
x`. -/
theorem wordPermStepProgram_run (acc : List (H × H)) (x : WordNode ℕ ℕ) :
    (wordPermStepProgram T letterP).run (acc, x) = wordPermStep T X acc x := by
  simp only [wordPermStepProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    wordNodeCodeProgram_run, nodePermsProgram_run T X letterP letter_run, nodePermsCode_code,
    singletonFramedList_run, appendFramedList_run]
  rfl

/-- The uniform bound of the bits of an element of `H`. -/
abbrev liftBitBound (H : Type) [Fintype H] : ℕ := finBitEncodingUniformBound (Fintype.card H)

omit [Group H] in
/-- The bit size of a lift is at most the lift bound. -/
theorem liftBits_size_le (a : H) : (liftBits H).size a ≤ liftBitBound H := finTypeBits_size_le H a

omit [Group H] in
/-- The bit size of a pair of lifts is at most three times the lift bound plus one. -/
theorem liftPairBits_size_le (p : H × H) : (liftPairBits H).size p ≤ 3 * liftBitBound H + 1 := by
  have h1 := liftBits_size_le p.1
  have h2 := liftBits_size_le p.2
  have e : (liftPairBits H).size p = 2 * (liftBits H).size p.1 + 1 + (liftBits H).size p.2 := prodBitEncoding_size _ _ _
  omega

/-- The constant of the prefix bound of the pass over the word program. -/
def wordPermConstant (H : Type) [Fintype H] : ℕ := 2 * (3 * liftBitBound H + 2) + 2

include letter_run in
/-- The intermediate states of the word permutation fold are bounded by a monomial in the input
size. -/
theorem wordPerm_prefixBound :
    TM2ThreadedListFold.IntermediateStateSizeBound (liftTableBits H) wordNodeBits (wordPermStepProgram T letterP).run
      (monomialMajorant (wordPermConstant H) 1) := by
  intro acc entries consumed remaining hsplit
  have hin : (TM2ThreadedListFold.inputEncoding (liftTableBits H) wordNodeBits).size (acc, entries) =
      2 * (liftTableBits H).size acc + 1 + (listBitEncoding wordNodeBits).size entries := prodBitEncoding_size _ _ _
  generalize (TM2ThreadedListFold.inputEncoding (liftTableBits H) wordNodeBits).size (acc, entries) = n at hin ⊢
  have run : TM2ThreadedListFold.stateAfter (wordPermStepProgram T letterP).run acc consumed =
      consumed.foldl (wordPermStep T X) acc := by
    simp only [TM2ThreadedListFold.stateAfter, wordPermStepProgram_run T X letterP letter_run]
  rw [run]
  have hlen : ∀ (xs : List (WordNode ℕ ℕ)) (a : List (H × H)),
      (xs.foldl (wordPermStep T X) a).length = a.length + xs.length := by
    intro xs
    induction xs with
    | nil => intro a; simp
    | cons x xs ih => intro a; rw [List.foldl_cons, ih]; simp [wordPermStep]; omega
  have hsz := listBitEncoding_size_le (liftPairBits H) (consumed.foldl (wordPermStep T X) acc) (3 * liftBitBound H + 1)
    (fun p _ => liftPairBits_size_le p)
  rw [hlen] at hsz
  have l1 : acc.length ≤ (liftTableBits H).size acc := length_le_listBitEncodingSize (liftPairBits H) acc
  have l2 : entries.length ≤ (listBitEncoding wordNodeBits).size entries :=
    length_le_listBitEncodingSize wordNodeBits entries
  have l3 : consumed.length ≤ entries.length := by rw [hsplit]; simp
  have hl : acc.length + consumed.length ≤ n := by omega
  have k1 : (acc.length + consumed.length) * (3 * liftBitBound H + 1 + 1) ≤ n * (3 * liftBitBound H + 2) :=
    Nat.mul_le_mul hl (by omega)
  rw [monomialMajorant_eval, pow_one]
  unfold wordPermConstant
  nlinarith

/-- **The table of the permutations of the words of a word program and of their duals**, by one pass. -/
def wordPermTableProgram : Program WordProgram (List (H × H)) (listBitEncoding wordNodeBits) (liftTableBits H) :=
  (threadedListFold (liftTableBits H) wordNodeBits (wordPermStepProgram T letterP) (wordPermConstant H) 1
    (wordPerm_prefixBound T X letterP letter_run)).comp
    ((constant _ (liftTableBits H) []).fanout (Program.identity _))

/-- Running the program `wordPermTableProgram T X letterP letter_run` on `ws` returns `wordPermTable
T X ws`. -/
theorem wordPermTableProgram_run (ws : WordProgram) :
    (wordPermTableProgram T X letterP letter_run).run ws = wordPermTable T X ws := by
  simp only [wordPermTableProgram, Program.comp_run, Program.fanout_run, constant_run, Program.identity_run,
    threadedListFold_run, TM2ThreadedListFold.foldWords]
  simp only [wordPermStepProgram_run T X letterP letter_run]
  rfl

/-- The encoding of a token with a permutation. -/
abbrev tokenLiftBits (H : Type) [Fintype H] : BitEncoding (CToken × H) := prodBitEncoding ctokenBits (liftBits H)

/-- **The permutation of a token** read off the table of the word program, as a program. -/
def tokenPermProgram :
    Program (CToken × List (H × H)) H (prodBitEncoding ctokenBits (liftTableBits H)) (liftBits H) :=
  let E := liftBits H
  let I := prodBitEncoding ctokenBits (liftTableBits H)
  let tok : Program _ CToken I ctokenBits := projectFirst _ _
  let tab : Program _ (List (H × H)) I (liftTableBits H) := projectSecond _ _
  let rest := prodBitEncoding NB (prodBitEncoding PB PB)
  let ports : Program _ ((ℕ × Bool) × (ℕ × Bool)) I (prodBitEncoding PB PB) :=
    (projectSecond NB (prodBitEncoding PB PB)).comp ((projectSecond NB rest).comp tok)
  let tag : Program _ ℕ I NB := (projectFirst NB rest).comp tok
  let num : Program _ ℕ I NB := (projectFirst NB (prodBitEncoding PB PB)).comp ((projectSecond NB rest).comp tok)
  let q1 : Program _ (ℕ × Bool) I PB := (projectFirst PB PB).comp ports
  let q2 : Program _ (ℕ × Bool) I PB := (projectSecond PB PB).comp ports
  let isTag (t : ℕ) : Program _ Bool I BB := equal.comp (tag.fanout (constant I NB t))
  let get (q : Program _ (ℕ × Bool) I PB) : Program _ (H × H) I (liftPairBits H) :=
    (selectFramedListGetD (liftPairBits H) (1, 1)).comp (((projectFirst NB BB).comp q).fanout tab)
  let flag (q : Program _ (ℕ × Bool) I PB) : Program _ Bool I BB := (projectSecond NB BB).comp q
  let port (q : Program _ (ℕ × Bool) I PB) : Program _ H I E :=
    ifProgram (flag q) ((projectSecond E E).comp (get q)) ((projectFirst E E).comp (get q))
  let dualPort (q : Program _ (ℕ × Bool) I PB) : Program _ H I E :=
    ifProgram (flag q) ((projectFirst E E).comp (get q)) ((projectSecond E E).comp (get q))
  let coupon : Program _ H I E := (selectFramedListGetD E 1).comp (num.fanout (constant I
    (listBitEncoding E) (List.ofFn fun k : Fin R.signature.coupons => wordPerm T.σ (R.signature.output k))))
  let letter : Program _ H I E :=
    (selectFramedListGetD E 1).comp (num.fanout (constant I (listBitEncoding E) (List.ofFn T.σ)))
  ifProgram (isTag 0) coupon (ifProgram (orBoolProgram.comp ((isTag 1).fanout (isTag 7))) letter (ifProgram (isTag 2) (port q2)
    (ifProgram (isTag 3) (port q1) (ifProgram (isTag 4) (mulHProgram.comp ((dualPort q1).fanout (port q1)))
      (constant I E 1)))))

/-- Running the program `tokenPermProgram T` on `(t, table)` returns `tokenPermOf T table t`. -/
theorem tokenPermProgram_run (t : CToken) (table : List (H × H)) :
    (tokenPermProgram T).run (t, table) = tokenPermOf T table t := by
  obtain ⟨tag, num, ⟨i₁, b₁⟩, ⟨i₂, b₂⟩⟩ := t
  simp only [tokenPermProgram, ifProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    equal_run, constant_run, selectFramedListGetD_run, mulHProgram_run, orBoolProgram_run, tokenPermOf,
    List.getD_eq_getElem?_getD]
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

/-- A token with the permutation of its node, as a program. -/
def tokenEntryProgram : Program (CToken × List (H × H)) (CToken × H)
    (prodBitEncoding ctokenBits (liftTableBits H)) (tokenLiftBits H) :=
  (projectFirst ctokenBits (liftTableBits H)).fanout (tokenPermProgram T)

/-! ### The stack reading of the offsets -/

/-- The encoding of a variable with its offset. -/
abbrev offsetBits (n : ℕ) (H : Type) [Fintype H] : BitEncoding (Option (Fin n) × H) :=
  prodBitEncoding (optionBitEncoding (finBitEncoding n)) (liftBits H)

/-- The encoding of the offsets of the variables of a node. -/
abbrev offsetListBits (n : ℕ) (H : Type) [Fintype H] : BitEncoding (List (Option (Fin n) × H)) :=
  listBitEncoding (offsetBits n H)

/-- The encoding of an entry of the stack: the permutation of the output word and the offsets. -/
abbrev stackEntryBits (n : ℕ) (H : Type) [Fintype H] : BitEncoding (H × List (Option (Fin n) × H)) :=
  prodBitEncoding (liftBits H) (offsetListBits n H)

/-- The encoding of the stack. -/
abbrev offsetStackBits (n : ℕ) (H : Type) [Fintype H] : BitEncoding (List (H × List (Option (Fin n) × H))) :=
  listBitEncoding (stackEntryBits n H)

/-- The inverse as a program. -/
def invHProgram : Program H H (liftBits H) (liftBits H) := ofFiniteDomain _ _ fun a => a⁻¹

/-- Running the program `invHProgram` on `a` returns `a⁻¹`. -/
@[simp] theorem invHProgram_run (a : H) : (invHProgram (H := H)).run a = a⁻¹ := rfl

/-- The offset of a variable multiplied on the right, as a program. -/
def offsetMulProgram (n : ℕ) : Program ((Option (Fin n) × H) × H) (Option (Fin n) × H)
    (prodBitEncoding (offsetBits n H) (liftBits H)) (offsetBits n H) :=
  ofFiniteDomain _ _ fun p => (p.1.1, p.1.2 * p.2)

/-- The letter of a token number as a program. -/
def tokenLetterProgram (n : ℕ) : Program ℕ (Option (Fin n)) NB (optionBitEncoding (finBitEncoding n)) :=
  (firstOptionalValueForKey NB (finBitEncoding n)).comp ((Program.identity NB).fanout
    ((constant NB (listBitEncoding NB) (List.range n)).fanout
      (constant NB (listBitEncoding (finBitEncoding n)) (List.ofFn fun i : Fin n => i))))

/-- Running the program `tokenLetterProgram R.letters` on `a` returns `tokenLetter (R := R) a`. -/
theorem tokenLetterProgram_run (a : ℕ) : (tokenLetterProgram R.letters).run a = tokenLetter (R := R) a := by
  simp only [tokenLetterProgram, Program.comp_run, Program.fanout_run, Program.identity_run, constant_run,
    firstOptionalValueForKey_run, tokenLetter]
  by_cases h : a < R.letters
  · have hi : (List.range R.letters).idxOf a = a := by
      have := (List.nodup_range (n := R.letters)).idxOf_getElem a (by simpa using h)
      simpa using this
    simp [hi, h]
  · simp [h]

/-- **One token of the stack reading of the offsets** as a program, input `(stack, (token, permutation))`. -/
def liftOffsetStepProgram : Program (List (H × List (Option (Fin R.letters) × H)) × (CToken × H))
    (List (H × List (Option (Fin R.letters) × H))) (prodBitEncoding (offsetStackBits R.letters H) (tokenLiftBits H))
    (offsetStackBits R.letters H) :=
  let n := R.letters
  let E := liftBits H
  let O := offsetListBits n H
  let SB := offsetStackBits n H
  let I := prodBitEncoding SB (tokenLiftBits H)
  let st : Program _ (List (H × List (Option (Fin n) × H))) I SB := projectFirst _ _
  let tp : Program _ (CToken × H) I (tokenLiftBits H) := projectSecond SB (tokenLiftBits H)
  let tok : Program _ CToken I ctokenBits := (projectFirst ctokenBits E).comp tp
  let π : Program _ H I E := (projectSecond ctokenBits E).comp tp
  let rest := prodBitEncoding NB (prodBitEncoding PB PB)
  let tag : Program _ ℕ I NB := (projectFirst NB rest).comp tok
  let num : Program _ ℕ I NB := (projectFirst NB (prodBitEncoding PB PB)).comp ((projectSecond NB rest).comp tok)
  let isTag (t : ℕ) : Program _ Bool I BB := equal.comp (tag.fanout (constant I NB t))
  let entryAt (k : ℕ) : Program _ (H × List (Option (Fin n) × H)) I (stackEntryBits n H) :=
    (selectFramedListGetD (stackEntryBits n H) (1, [])).comp ((constant I NB k).fanout st)
  let e1 (k : ℕ) : Program _ H I E := (projectFirst E O).comp (entryAt k)
  let e2 (k : ℕ) : Program _ (List (Option (Fin n) × H)) I O := (projectSecond E O).comp (entryAt k)
  let drop (k : ℕ) : Program _ (List (H × List (Option (Fin n) × H))) I SB :=
    (dropVariableFramedList (stackEntryBits n H)).comp ((constant I NB k).fanout st)
  let mapR (l : Program _ (List (Option (Fin n) × H)) I O) (h : Program _ H I E) :
      Program _ (List (Option (Fin n) × H)) I O :=
    (mapFramedList (offsetMulProgram n)).comp ((attachRetainedToFramedList (offsetBits n H) E).comp (l.fanout h))
  let app (l l' : Program _ (List (Option (Fin n) × H)) I O) : Program _ (List (Option (Fin n) × H)) I O :=
    (appendFramedList (offsetBits n H)).comp (l.fanout l')
  let push (h : Program _ H I E) (l : Program _ (List (Option (Fin n) × H)) I O)
      (s : Program _ (List (H × List (Option (Fin n) × H))) I SB) :
      Program _ (List (H × List (Option (Fin n) × H))) I SB :=
    (consFramedList (stackEntryBits n H)).comp ((h.fanout l).fanout s)
  let one : Program _ H I E := constant I E 1
  let none1 : Program _ (List (Option (Fin n) × H)) I O := constant I O [(none, 1)]
  let nil : Program _ (List (Option (Fin n) × H)) I O := constant I O []
  let readE : Program _ (List (Option (Fin n) × H)) I O :=
    (singletonFramedList (offsetBits n H)).comp (((tokenLetterProgram n).comp num).fanout (invHProgram.comp π))
  let compR := push (e1 0) (app (e2 1) (e2 0)) (drop 2)
  let tens_r := push (mulHProgram.comp ((e1 0).fanout (e1 1))) (app (mapR (e2 1) (invHProgram.comp (e1 0))) (e2 0))
    (drop 2)
  let letterR := push (mulHProgram.comp (π.fanout (e1 0))) (app (mapR (e2 0) (invHProgram.comp π)) readE) (drop 1)
  ifProgram (isTag 8) compR (ifProgram (isTag 9) tens_r (ifProgram (isTag 7) letterR (ifProgram (isTag 0) (push π none1 st)
    (ifProgram (isTag 1) (push π readE st) (ifProgram (isTag 6) (push one nil st) (push π nil st))))))

/-- Running the program `liftOffsetStepProgram (R := R) (H := H)` on `(st, tp)` returns
`liftOffsetStep (R := R) st tp`. -/
theorem liftOffsetStepProgram_run (st : List (H × List (Option (Fin R.letters) × H))) (tp : CToken × H) :
    (liftOffsetStepProgram (R := R) (H := H)).run (st, tp) = liftOffsetStep (R := R) st tp := by
  obtain ⟨⟨tag, num, q1, q2⟩, π⟩ := tp
  simp only [liftOffsetStepProgram, ifProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    equal_run, constant_run, selectFramedListGetD_run, dropVariableFramedList_run, mapFramedList_run,
    attachRetainedToFramedList_run, appendFramedList_run, consFramedList_run, singletonFramedList_run,
    mulHProgram_run, invHProgram_run, tokenLetterProgram_run, List.map_map, liftOffsetStep]
  by_cases h8 : tag = 8
  · subst h8; simp
  · by_cases h9 : tag = 9
    · subst h9
      simp [offsetMulProgram, Function.comp_def]
    · by_cases h7 : tag = 7
      · subst h7
        simp [offsetMulProgram, Function.comp_def]
      · by_cases h0 : tag = 0
        · subst h0; simp
        · by_cases h1 : tag = 1
          · subst h1; simp
          · by_cases h6 : tag = 6
            · subst h6; simp
            · simp [h8, h9, h7, h0, h1, h6]

/-! ### The size of the stack -/

/-- The number of entries and offsets of a stack. -/
def offsetStackCount (st : List (H × List (Option (Fin R.letters) × H))) : ℕ :=
  st.length + (st.map fun e => e.2.length).sum

omit [Group H] [Fintype H] in
/-- The stack count of a stack headed by `e` adds one and the length of `e`. -/
theorem offsetStackCount_cons (e : H × List (Option (Fin R.letters) × H))
    (st : List (H × List (Option (Fin R.letters) × H))) :
    offsetStackCount (R := R) (e :: st) = 1 + e.2.length + offsetStackCount (R := R) st := by
  simp [offsetStackCount]
  omega

omit [Fintype H] in
/-- **One token adds at most two entries or offsets to the stack.** -/
theorem offsetStackCount_liftOffsetStep (st : List (H × List (Option (Fin R.letters) × H))) (tp : CToken × H) :
    offsetStackCount (R := R) (liftOffsetStep (R := R) st tp) ≤ offsetStackCount (R := R) st + 2 := by
  unfold liftOffsetStep
  split_ifs
  · rcases st with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · simp [offsetStackCount]
    · simp [offsetStackCount]
    · simp [offsetStackCount]; omega
  · rcases st with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · simp [offsetStackCount]
    · simp [offsetStackCount]
    · simp [offsetStackCount]; omega
  · rcases st with _ | ⟨a, rest⟩
    · simp [offsetStackCount]
    · simp [offsetStackCount]; omega
  · simp only [offsetStackCount_cons, List.length_cons, List.length_nil]; omega
  · simp only [offsetStackCount_cons, List.length_cons, List.length_nil]; omega
  · simp only [offsetStackCount_cons, List.length_nil]; omega
  · simp only [offsetStackCount_cons, List.length_nil]; omega

omit [Fintype H] in
/-- Folding the offset step does not increase the stack count beyond the consumed tokens. -/
theorem offsetStackCount_foldl (st : List (H × List (Option (Fin R.letters) × H))) :
    ∀ consumed : List (CToken × H),
      offsetStackCount (R := R) (consumed.foldl (liftOffsetStep (R := R)) st) ≤
        offsetStackCount (R := R) st + 2 * consumed.length
  | [] => by simp
  | tp :: consumed => by
      rw [List.foldl_cons]
      have h1 := offsetStackCount_foldl (liftOffsetStep (R := R) st tp) consumed
      have h2 := offsetStackCount_liftOffsetStep (R := R) st tp
      simp only [List.length_cons]
      omega

/-- The uniform bound of the bits of a variable with its offset. -/
abbrev offsetBound (n : ℕ) (H : Type) [Fintype H] : ℕ := 2 * (finBitEncodingUniformBound n + 1) + 1 + liftBitBound H

omit [Group H] in
/-- The bit size of an offset entry is at most the offset bound. -/
theorem offsetBits_size_le (n : ℕ) (x : Option (Fin n) × H) : (offsetBits n H).size x ≤ offsetBound n H := by
  have h1 := liftBits_size_le x.2
  have e : (offsetBits n H).size x = 2 * (optionBitEncoding (finBitEncoding n)).size x.1 + 1 + (liftBits H).size x.2 :=
    prodBitEncoding_size _ _ _
  have h2 : (optionBitEncoding (finBitEncoding n)).size x.1 ≤ finBitEncodingUniformBound n + 1 := by
    cases x.1 with
    | none => simp
    | some v =>
        have := finBitEncoding_size_le_uniformBound n v
        rw [optionBitEncoding_size_some]
        omega
  unfold offsetBound
  omega

omit [Group H] [Fintype H] in
/-- Summing `A + B * length` over the entries of a stack gives `A` times the number of entries plus
    `B` times the summed entry lengths. -/
theorem offsetStackCount_sum (A B : ℕ) : ∀ st : List (H × List (Option (Fin R.letters) × H)),
    (st.map fun e => A + B * e.2.length).sum = A * st.length + B * (st.map fun e => e.2.length).sum
  | [] => by simp
  | a :: st => by
      simp only [List.map_cons, List.sum_cons, List.length_cons, offsetStackCount_sum A B st]
      ring

/-- The constant of the bits of an entry of the stack per entry and offset. -/
abbrev stackConstant (n : ℕ) (H : Type) [Fintype H] : ℕ := 2 * liftBitBound H + 4 + 2 * (offsetBound n H + 1)

omit [Group H] in
/-- **A stack has at most a constant number of bits per entry and offset.** -/
theorem offsetStackBits_size_le (st : List (H × List (Option (Fin R.letters) × H))) :
    (offsetStackBits R.letters H).size st ≤ 2 * (stackConstant R.letters H * offsetStackCount (R := R) st + 1) := by
  have hf : ∀ e : H × List (Option (Fin R.letters) × H), (stackEntryBits R.letters H).size e ≤
      2 * liftBitBound H + 3 + 2 * (offsetBound R.letters H + 1) * e.2.length := by
    intro e
    have e1 : (stackEntryBits R.letters H).size e =
        2 * (liftBits H).size e.1 + 1 + (offsetListBits R.letters H).size e.2 := prodBitEncoding_size _ _ _
    have h1 := liftBits_size_le e.1
    have h2 := listBitEncoding_size_le (offsetBits R.letters H) e.2 (offsetBound R.letters H)
      (fun x _ => offsetBits_size_le R.letters x)
    have h3 : (offsetListBits R.letters H).size e.2 = (listBitEncoding (offsetBits R.letters H)).size e.2 := rfl
    nlinarith
  have h : (offsetStackBits R.letters H).size st ≤ 2 * ((st.map fun e => 2 * liftBitBound H + 3 +
      2 * (offsetBound R.letters H + 1) * e.2.length).sum + st.length + 1) :=
    CompileProg.listSize_le_sum (stackEntryBits R.letters H)
      (fun e => 2 * liftBitBound H + 3 + 2 * (offsetBound R.letters H + 1) * e.2.length) hf st
  rw [offsetStackCount_sum] at h
  have hc : offsetStackCount (R := R) st = st.length + (st.map fun e => e.2.length).sum := rfl
  rw [hc]
  unfold stackConstant
  nlinarith

omit [Group H] in
/-- The stack count is at most the bit size of the stack. -/
theorem offsetStackCount_le_size (st : List (H × List (Option (Fin R.letters) × H))) :
    offsetStackCount (R := R) st ≤ (offsetStackBits R.letters H).size st := by
  have h : (st.map fun e => e.2.length).sum + st.length ≤ (offsetStackBits R.letters H).size st :=
    CompileProg.sum_le_listSize (stackEntryBits R.letters H) (fun e => e.2.length) (by
    intro e
    have e1 : (stackEntryBits R.letters H).size e =
        2 * (liftBits H).size e.1 + 1 + (offsetListBits R.letters H).size e.2 := prodBitEncoding_size _ _ _
    have h2 : e.2.length ≤ (offsetListBits R.letters H).size e.2 :=
      length_le_listBitEncodingSize (offsetBits R.letters H) e.2
    omega) st
  unfold offsetStackCount
  omega

/-- The constant of the prefix bound of the stack reading. -/
def liftConstant (n : ℕ) (H : Type) [Fintype H] : ℕ := 4 * stackConstant n H + 2

/-- The intermediate states of the lift fold are bounded by a monomial in the input size. -/
theorem liftFold_prefixBound :
    TM2ThreadedListFold.IntermediateStateSizeBound (offsetStackBits R.letters H) (tokenLiftBits H)
      (liftOffsetStepProgram (R := R) (H := H)).run (monomialMajorant (liftConstant R.letters H) 1) := by
  intro st entries consumed remaining hsplit
  have hin : (TM2ThreadedListFold.inputEncoding (offsetStackBits R.letters H) (tokenLiftBits H)).size (st, entries) =
      2 * (offsetStackBits R.letters H).size st + 1 + (listBitEncoding (tokenLiftBits H)).size entries :=
    prodBitEncoding_size _ _ _
  generalize (TM2ThreadedListFold.inputEncoding (offsetStackBits R.letters H) (tokenLiftBits H)).size (st, entries) = n
    at hin ⊢
  have run : TM2ThreadedListFold.stateAfter (liftOffsetStepProgram (R := R) (H := H)).run st consumed =
      consumed.foldl (liftOffsetStep (R := R)) st := by
    simp only [TM2ThreadedListFold.stateAfter, liftOffsetStepProgram_run]
  rw [run]
  have h1 := offsetStackBits_size_le (R := R) (consumed.foldl (liftOffsetStep (R := R)) st)
  have h2 := offsetStackCount_foldl (R := R) st consumed
  have h3 := offsetStackCount_le_size (R := R) st
  have l2 : entries.length ≤ (listBitEncoding (tokenLiftBits H)).size entries :=
    length_le_listBitEncodingSize (tokenLiftBits H) entries
  have l3 : consumed.length ≤ entries.length := by rw [hsplit]; simp
  have hc : offsetStackCount (R := R) (consumed.foldl (liftOffsetStep (R := R)) st) ≤ 2 * n := by omega
  have k : stackConstant R.letters H * offsetStackCount (R := R) (consumed.foldl (liftOffsetStep (R := R)) st) ≤
      stackConstant R.letters H * (2 * n) := Nat.mul_le_mul (le_refl _) hc
  rw [monomialMajorant_eval, pow_one]
  unfold liftConstant
  nlinarith

/-- **The stack reading of the offsets of the tokens**, by one pass. -/
def liftFoldProgram : Program (List (H × List (Option (Fin R.letters) × H)) × List (CToken × H))
    (List (H × List (Option (Fin R.letters) × H)))
    (TM2ThreadedListFold.inputEncoding (offsetStackBits R.letters H) (tokenLiftBits H)) (offsetStackBits R.letters H) :=
  threadedListFold (offsetStackBits R.letters H) (tokenLiftBits H) (liftOffsetStepProgram (R := R) (H := H))
    (liftConstant R.letters H) 1 liftFold_prefixBound

/-- Running the program `liftFoldProgram (R := R) (H := H)` on `(st, es)` returns `es.foldl
(liftOffsetStep (R := R)) st`. -/
theorem liftFoldProgram_run (st : List (H × List (Option (Fin R.letters) × H))) (es : List (CToken × H)) :
    (liftFoldProgram (R := R) (H := H)).run (st, es) = es.foldl (liftOffsetStep (R := R)) st := by
  simp only [liftFoldProgram, threadedListFold_run, TM2ThreadedListFold.foldWords]
  simp only [liftOffsetStepProgram_run]

/-- The kind index at the lifts from the root lift of a variable with its offset, as a program. -/
def kindOfOffsetProgram : Program (Option (Fin R.letters) × H) (Fin (R'.letters + 1)) (offsetBits R.letters H)
    (kindBits R'.letters) :=
  ofFiniteDomain _ _ fun x => (offsetKind T 1 x).kindIndex

/-- **The kinds of the variables of the text at the lifts from the root lift**, from the tokens of the compressed
expression and its word program. -/
def liftKindsProgram : Program (List CToken × WordProgram) (List (Fin (R'.letters + 1)))
    (prodBitEncoding (listBitEncoding ctokenBits) (listBitEncoding wordNodeBits)) (kindListBits R'.letters) :=
  let I := prodBitEncoding (listBitEncoding ctokenBits) (listBitEncoding wordNodeBits)
  let toks : Program _ (List CToken) I (listBitEncoding ctokenBits) := projectFirst _ _
  let ws : Program _ WordProgram I (listBitEncoding wordNodeBits) := projectSecond _ _
  let table := (wordPermTableProgram T X letterP letter_run).comp ws
  let annotated : Program _ (List (CToken × H)) I (listBitEncoding (tokenLiftBits H)) :=
    (mapFramedList (tokenEntryProgram T)).comp ((attachRetainedToFramedList ctokenBits (liftTableBits H)).comp
      (toks.fanout table))
  let stack := (liftFoldProgram (R := R) (H := H)).comp ((constant I (offsetStackBits R.letters H) []).fanout annotated)
  let top := (selectFramedListGetD (stackEntryBits R.letters H) (1, [])).comp ((constant I NB 0).fanout stack)
  (mapFramedList (kindOfOffsetProgram T)).comp ((projectSecond (liftBits H) (offsetListBits R.letters H)).comp top)

/-- **The program lists the kinds of the variables of the text at the lifts from the root lift.** -/
theorem liftKindsProgram_run (c : CExpr R.signature) (ws : WordProgram) :
    (liftKindsProgram T X letterP letter_run).run (c.tokens, ws) =
      (CExpr.liftVarKinds T X ws c 1).map LabShape.kindIndex := by
  have ha : (c.tokens.map fun t => (tokenEntryProgram T).run (t, wordPermTable T X ws)) =
      c.tokens.map fun t => (t, tokenPerm T X ws t) := by
    refine List.map_congr_left fun t _ => ?_
    simp only [tokenEntryProgram, Program.fanout_run, projectFirst_run, tokenPermProgram_run, tokenPermOf_table]
  simp only [liftKindsProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    constant_run, wordPermTableProgram_run, attachRetainedToFramedList_run, mapFramedList_run, List.map_map,
    Function.comp_def, ha, liftFoldProgram_run, selectFramedListGetD_run]
  rw [← liftKinds_of_tokens T X ws c]
  rfl

end Programs

/-! ## The route -/

namespace CompileProg

variable {n : ℕ} {S : CouponSignature n} {X : CompressedExpansion S} {progOf : MacroState → DecoProgram}
  {addrOf raOf : MacroState → ℕ → ℕ}

end CompileProg

section Route

variable {V : Type} [Fintype V] [DecidableEq V] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ} (TD : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)) {L : ExactFieldPresentation}
  [StarRing L.K] {f : ℂ → L.K} {conj : L.K →+* L.K} (s : Letter → Equiv.Perm V)
  (C : EvenDatumCore K' e names dimOf) (T : ReplayTable L.K) (rail : Letter → Bool)
  (table : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)))
  {NT : NodeTables (C.datum f conj).signature}

end Route

end SymPlGH.Record.Direct
