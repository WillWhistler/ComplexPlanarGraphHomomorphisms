module

public import SymPlGH.Even.Direct.Replay.ReplayOracleElim
public import SymPlGH.Even.Direct.IdWordDeco
public import SymPlGH.Even.Direct.Compile.CompileProgramDeco
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEntryInstance
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProgramBasics
public import SymPlGH.Complexity.Structured.FramedListSplitAt
public import SymPlGH.Complexity.Structured.ThreadedListFold

/-!
# Group terms and word nodes as bits

Lemma 14.23 (the list of a crossing is a group word in the leaf lists,
stored by a straight-line program with product and inverse nodes; the words are references to earlier words, of
polynomial size).

* `AccTerm.tokens`, `AccTerm.parse`, `accTermBits`: a group term is encoded by its postfix tokens (a tag and the index
  of a variable or a frame), read back by a stack parser (`AccTerm.parse_tokens`); its size is that of the framed list
  of its tokens (`accTermBits_size`).
* `AccProg.accStep`, `AccProg.compileAccProgram`: compiling a term after a program of group words (`compileAcc`) writes
  one node per token, so it is a threaded fold over the tokens with a stack of addresses (`foldl_accStep_tokens`). A
  token adds one node and one address, its numbers below the length of the program or read off the input, so every
  prefix state is quadratic in the input (`accStep_prefixBound`).
* `wNodeBits`: a node of a word program is encoded as its decorated node (`WNode.toDeco`), so a word program has the
  bits of its decorated program (`wProgAsDecoProgram`); a decorated node is read back as a word node (`WNode.ofDeco`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured

/-! ## Group terms as postfix tokens -/

namespace AccTerm

/-- **The postfix tokens of a group term**: children first, constructor last. A token is a tag (`0` a variable, `1` a
frame, `2` the unit, `3` a product, `4` an inverse) and the index of the variable or of the frame. -/
def tokens : AccTerm → List (ℕ × ℕ)
  | var i => [(0, i)]
  | frame j => [(1, j)]
  | one => [(2, 0)]
  | mul a b => tokens a ++ tokens b ++ [(3, 0)]
  | inv a => tokens a ++ [(4, 0)]

/-- One step of the stack parser of tokens. -/
def parseStep (stack : List AccTerm) : ℕ × ℕ → Option (List AccTerm)
  | (0, i) => some (var i :: stack)
  | (1, j) => some (frame j :: stack)
  | (2, _) => some (one :: stack)
  | (3, _) =>
      match stack with
      | b :: a :: st => some (mul a b :: st)
      | _ => none
  | (4, _) =>
      match stack with
      | a :: st => some (inv a :: st)
      | _ => none
  | _ => none

/-- Parsing the tokens of a term pushes the term on the stack. -/
theorem parse_tokens_append (a : AccTerm) (rest : List (ℕ × ℕ)) (stack : List AccTerm) :
    (a.tokens ++ rest).foldlM parseStep stack = rest.foldlM parseStep (a :: stack) := by
  induction a generalizing rest stack with
  | var i => simp [tokens, parseStep]
  | frame j => simp [tokens, parseStep]
  | one => simp [tokens, parseStep]
  | mul a b iha ihb =>
      rw [tokens, List.append_assoc, List.append_assoc, iha, ihb]
      simp [parseStep]
  | inv a iha =>
      rw [tokens, List.append_assoc, iha]
      simp [parseStep]

/-- **Parse a token list**: exactly one term must remain. -/
def parse (ts : List (ℕ × ℕ)) : Option AccTerm :=
  (ts.foldlM parseStep []).bind fun
    | [a] => some a
    | _ => none

/-- **The parser reads a term back from its tokens.** -/
theorem parse_tokens (a : AccTerm) : parse a.tokens = some a := by
  have run := parse_tokens_append a [] []
  rw [List.append_nil] at run
  rw [parse, run]
  rfl

/-- The token list of a term determines the term. -/
theorem tokens_injective : Function.Injective tokens := by
  intro a b h
  have h' := congrArg parse h
  rw [parse_tokens, parse_tokens] at h'
  exact Option.some.inj h'

/-- The token list of a term is nonempty. -/
theorem tokens_ne_nil (a : AccTerm) : a.tokens ≠ [] := by
  cases a <;> simp [tokens]

end AccTerm

/-- The encoding of a token of a group term: its tag and its index. -/
abbrev accTokBits : BitEncoding (ℕ × ℕ) := prodBitEncoding natBitEncoding natBitEncoding

/-- **The encoding of group terms**: the framed list of their postfix tokens. -/
def accTermBits : BitEncoding AccTerm where
  encode a := (listBitEncoding accTokBits).encode a.tokens
  decode bits := ((listBitEncoding accTokBits).decode bits).bind AccTerm.parse
  decode_encode a := by
    rw [(listBitEncoding accTokBits).decode_encode]
    exact AccTerm.parse_tokens a

/-- The size of a group term is that of the framed list of its tokens. -/
theorem accTermBits_size (a : AccTerm) : accTermBits.size a = (listBitEncoding accTokBits).size a.tokens := rfl

/-! ## Compiling a group term by a fold over its tokens -/

namespace AccProg

open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run LNB lt_two_pow_of_size size_le_of_lt_two_pow)
open SymPlGH.Evaluation.Odd.Record.EvenProg (gwBits gwCode getDP getDP_run isNatProgram isNatProgram_run appP appP_run singleProgram
  singleProgram_run consP consP_run)

/-! ### Small combinators -/

section Combinators

variable {I A B : Type} {eI : BitEncoding I} {eA : BitEncoding A} {eB : BitEncoding B}

/-- The first entry of a pair computed by a program. -/
def fstP (p : Program I (A × B) eI (prodBitEncoding eA eB)) : Program I A eI eA := (projectFirst eA eB).comp p

/-- The second entry of a pair computed by a program. -/
def sndP (p : Program I (A × B) eI (prodBitEncoding eA eB)) : Program I B eI eB := (projectSecond eA eB).comp p

/-- Running the program `fstP p` on `i` returns `(p.run i).1`. -/
@[simp] theorem fstP_run (p : Program I (A × B) eI (prodBitEncoding eA eB)) (i : I) : (fstP p).run i = (p.run i).1 :=
  rfl

/-- Running the program `sndP p` on `i` returns `(p.run i).2`. -/
@[simp] theorem sndP_run (p : Program I (A × B) eI (prodBitEncoding eA eB)) (i : I) : (sndP p).run i = (p.run i).2 :=
  rfl

end Combinators

/-- **The tokens of a group term** (the same bits). -/
def tokensProgram : Program AccTerm (List (ℕ × ℕ)) accTermBits (listBitEncoding accTokBits) :=
  Structured.Program.ofEncodedWord (listBitEncoding accTokBits) (encodeAsBits accTermBits) AccTerm.tokens
    fun _ => rfl

/-- Running the program `tokensProgram` on `a` returns `a.tokens`. -/
@[simp] theorem tokensProgram_run (a : AccTerm) : tokensProgram.run a = a.tokens := rfl

/-- The encoding of the code of a node of group words. -/
abbrev gWCB : BitEncoding (ℕ × ℕ × ℕ) := prodBitEncoding NB (prodBitEncoding NB NB)
/-- The encoding of a program of group words. -/
abbrev gWB : BitEncoding (List GroupWordNode) := listBitEncoding gwBits
/-- The encoding of a program of group words with a stack of addresses. -/
abbrev gSB : BitEncoding (List GroupWordNode × List ℕ) := prodBitEncoding gWB LNB
/-- The encoding of the input of one token of the compilation. -/
abbrev gSTB : BitEncoding ((List GroupWordNode × List ℕ) × (ℕ × ℕ)) := prodBitEncoding gSB accTokBits

/-- **A node of group words from its code**, the code computed by a program. -/
def gwNodeProgram {I : Type} {eI : BitEncoding I} (code : Program I (ℕ × ℕ × ℕ) eI gWCB) (f : I → GroupWordNode)
    (h : ∀ i, code.run i = gwCode (f i)) : Program I GroupWordNode eI gwBits :=
  Structured.Program.ofEncodedWord gwBits ((encodeAsBits gWCB).comp code) f fun i => by
    simp only [Program.comp_run, encodeAsBits_run, h]
    rfl

/-- Under `h`, running the program `gwNodeProgram code f h` on `i` returns `f i`. -/
@[simp] theorem gwNodeProgram_run {I : Type} {eI : BitEncoding I} (code : Program I (ℕ × ℕ × ℕ) eI gWCB)
    (f : I → GroupWordNode) (h : ∀ i, code.run i = gwCode (f i)) (i : I) : (gwNodeProgram code f h).run i = f i :=
  rfl

/-- The node written for a token, the addresses of its operands read off the stack. -/
def accNode (stack : List ℕ) (t : ℕ × ℕ) : GroupWordNode :=
  if t.1 = 0 then .leaf t.2
  else if t.1 = 3 then .mul (stack.getD 1 0) (stack.getD 0 0)
  else if t.1 = 4 then .inv (stack.getD 0 0)
  else .one

/-- The stack without the operands of a token. -/
def accPop (stack : List ℕ) (t : ℕ × ℕ) : List ℕ :=
  if t.1 = 3 then stack.drop 2 else if t.1 = 4 then stack.drop 1 else stack

/-- **One token of the compilation of a term**: its node written, the operands replaced by its address. -/
def accStep (s : List GroupWordNode × List ℕ) (t : ℕ × ℕ) : List GroupWordNode × List ℕ :=
  (s.1 ++ [accNode s.2 t], s.1.length :: accPop s.2 t)

/-- **The fold over the tokens of a term compiles the term**: its nodes written, its address pushed. -/
theorem foldl_accStep_tokens (a : AccTerm) : ∀ (rest : List (ℕ × ℕ)) (P : List GroupWordNode) (stack : List ℕ),
    (a.tokens ++ rest).foldl accStep (P, stack) =
      rest.foldl accStep ((compileAcc a P).1, (compileAcc a P).2 :: stack) := by
  induction a with
  | var i => intro rest P stack; simp [AccTerm.tokens, accStep, accNode, accPop, compileAcc]
  | frame j => intro rest P stack; simp [AccTerm.tokens, accStep, accNode, accPop, compileAcc]
  | one => intro rest P stack; simp [AccTerm.tokens, accStep, accNode, accPop, compileAcc]
  | mul a b iha ihb =>
      intro rest P stack
      rw [AccTerm.tokens, List.append_assoc, List.append_assoc, iha, ihb]
      simp [accStep, accNode, accPop, compileAcc]
  | inv a iha =>
      intro rest P stack
      rw [AccTerm.tokens, List.append_assoc, iha]
      simp [accStep, accNode, accPop, compileAcc]

/-- The code of the node of a token, as a program. -/
def accCodeProgram : Program ((List GroupWordNode × List ℕ) × (ℕ × ℕ)) (ℕ × ℕ × ℕ) gSTB gWCB :=
  let I := gSTB
  let st : Program _ (List ℕ) I LNB := (projectSecond gWB LNB).comp (projectFirst _ _)
  let tag : Program _ ℕ I NB := (projectFirst NB NB).comp (projectSecond _ _)
  let pay : Program _ ℕ I NB := (projectSecond NB NB).comp (projectSecond _ _)
  let z : Program _ ℕ I NB := constant I NB 0
  let s0 : Program _ ℕ I NB := getDP (constant I NB 0) st 0
  let s1 : Program _ ℕ I NB := getDP (constant I NB 1) st 0
  ifProgram (isNatProgram tag 0) (z.fanout (pay.fanout z))
    (ifProgram (isNatProgram tag 3) ((constant I NB 2).fanout (s1.fanout s0))
      (ifProgram (isNatProgram tag 4) ((constant I NB 3).fanout (s0.fanout z)) (constant I gWCB (1, 0, 0))))

/-- Running the program `accCodeProgram` on `x` returns `gwCode (accNode x.1.2 x.2)`. -/
theorem accCodeProgram_run (x : (List GroupWordNode × List ℕ) × (ℕ × ℕ)) :
    accCodeProgram.run x = gwCode (accNode x.1.2 x.2) := by
  obtain ⟨⟨P, st⟩, t, p⟩ := x
  simp only [accCodeProgram, ifProgram_run, isNatProgram_run, Program.fanout_run, Program.comp_run, projectFirst_run,
    projectSecond_run, constant_run, getDP_run, accNode]
  by_cases h0 : t = 0
  · simp [h0, gwCode]
  · by_cases h3 : t = 3
    · simp [h3, gwCode]
    · by_cases h4 : t = 4
      · simp [h4, gwCode]
      · simp [h0, h3, h4, gwCode]

/-- One token of the compilation, as a program. -/
def accStepProgram0 : Program ((List GroupWordNode × List ℕ) × (ℕ × ℕ)) (List GroupWordNode × List ℕ) gSTB gSB :=
  let I := gSTB
  let P : Program _ (List GroupWordNode) I gWB := (projectFirst gWB LNB).comp (projectFirst _ _)
  let st : Program _ (List ℕ) I LNB := (projectSecond gWB LNB).comp (projectFirst _ _)
  let tag : Program _ ℕ I NB := (projectFirst NB NB).comp (projectSecond _ _)
  let node : Program _ GroupWordNode I gwBits :=
    gwNodeProgram accCodeProgram (fun x => accNode x.1.2 x.2) accCodeProgram_run
  let pop : Program _ (List ℕ) I LNB :=
    ifProgram (isNatProgram tag 3) ((dropVariableFramedList NB).comp ((constant I NB 2).fanout st))
      (ifProgram (isNatProgram tag 4) ((dropVariableFramedList NB).comp ((constant I NB 1).fanout st)) st)
  (appP P (singleProgram node)).fanout (consP ((lengthFramedList gwBits).comp P) pop)

/-- Running the program `accStepProgram0` on `x` returns `accStep x.1 x.2`. -/
theorem accStepProgram0_run (x : (List GroupWordNode × List ℕ) × (ℕ × ℕ)) :
    accStepProgram0.run x = accStep x.1 x.2 := by
  obtain ⟨⟨P, st⟩, t, p⟩ := x
  simp only [accStepProgram0, Program.fanout_run, Program.comp_run, projectFirst_run, projectSecond_run, appP_run,
    singleProgram_run, gwNodeProgram_run, consP_run, lengthFramedList_run, ifProgram_run, isNatProgram_run, constant_run,
    dropVariableFramedList_run, accStep, accPop]
  by_cases h3 : t = 3
  · simp [h3]
  · by_cases h4 : t = 4
    · simp [h4]
    · simp [h3, h4]

/-- **One token of the compilation of a term**, its run the step. -/
def accStepProgram : Program ((List GroupWordNode × List ℕ) × (ℕ × ℕ)) (List GroupWordNode × List ℕ) gSTB gSB :=
  accStepProgram0.transport (fun x => accStep x.1 x.2) accStepProgram0_run

/-! ### The states of the fold -/

/-- The numbers of a node of group words lie below a bound. -/
def GwLT (B : ℕ) (g : GroupWordNode) : Prop := (gwCode g).2.1 < B ∧ (gwCode g).2.2 < B

/-- The tag of a group word node code is at most three. -/
theorem gwCode_fst_le (g : GroupWordNode) : (gwCode g).1 ≤ 3 := by
  cases g <;> simp [gwCode]

/-- The bit size of a group word node is the sum of the sizes of its code fields with framing bits. -/
theorem gwBits_size_eq (g : GroupWordNode) : gwBits.size g = 2 * natBitEncoding.size (gwCode g).1 + 1 +
    (2 * natBitEncoding.size (gwCode g).2.1 + 1 + natBitEncoding.size (gwCode g).2.2) := by
  show gWCB.size (gwCode g) = _
  simp only [prodBitEncoding_size]

/-- **A node with numbers of at most `m` bits has at most `3 m + 6` bits.** -/
theorem gwBits_size_le {m : ℕ} {g : GroupWordNode} (h : GwLT (2 ^ m) g) : gwBits.size g ≤ 3 * m + 6 := by
  have e := gwBits_size_eq g
  have h1 : natBitEncoding.size (gwCode g).1 ≤ 2 :=
    size_le_of_lt_two_pow (show (gwCode g).1 < 2 ^ 2 by have := gwCode_fst_le g; norm_num; omega)
  have h2 := size_le_of_lt_two_pow h.1
  have h3 := size_le_of_lt_two_pow h.2
  omega

/-- The numbers of a node lie below two to its size. -/
theorem gwLT_of_size {g : GroupWordNode} {n : ℕ} (h : gwBits.size g ≤ n) : GwLT (2 ^ n) g := by
  have e := gwBits_size_eq g
  exact ⟨lt_two_pow_of_size (by omega), lt_two_pow_of_size (by omega)⟩

/-- An entry with default zero of a list bounded by a positive `B` is below `B`. -/
theorem getD_lt_of_forall {l : List ℕ} {B : ℕ} (h : ∀ v ∈ l, v < B) (hB : 0 < B) (i : ℕ) : l.getD i 0 < B := by
  rw [List.getD_eq_getElem?_getD]
  cases hi : l[i]? with
  | none => simpa using hB
  | some v => exact h v (List.mem_of_getElem? hi)

/-- One accumulation step keeps the nodes and values below `B`. -/
theorem accStep_inv {B : ℕ} {s : List GroupWordNode × List ℕ} {t : ℕ × ℕ} (hP : ∀ g ∈ s.1, GwLT B g)
    (hS : ∀ v ∈ s.2, v < B) (ht : t.2 < B) (hl : s.1.length < B) :
    (∀ g ∈ (accStep s t).1, GwLT B g) ∧ (∀ v ∈ (accStep s t).2, v < B) ∧
      (accStep s t).1.length = s.1.length + 1 ∧ (accStep s t).2.length ≤ s.2.length + 1 := by
  have hB : 0 < B := by omega
  have g0 := getD_lt_of_forall hS hB 0
  have g1 := getD_lt_of_forall hS hB 1
  refine ⟨?_, ?_, by simp [accStep], ?_⟩
  · intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · exact hP g hg
    · rw [List.mem_singleton.mp hg]
      unfold accNode GwLT
      split_ifs <;> simp only [gwCode] <;> omega
  · intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact hl
    · unfold accPop at hv
      split_ifs at hv
      · exact hS v (List.mem_of_mem_drop hv)
      · exact hS v (List.mem_of_mem_drop hv)
      · exact hS v hv
  · simp only [accStep, List.length_cons, accPop]
    split_ifs <;> simp

/-- Folding the accumulation step keeps the nodes and values below `B`. -/
theorem foldl_accStep_inv {B : ℕ} : ∀ (ts : List (ℕ × ℕ)) (s : List GroupWordNode × List ℕ),
    (∀ g ∈ s.1, GwLT B g) → (∀ v ∈ s.2, v < B) → (∀ t ∈ ts, t.2 < B) → s.1.length + ts.length ≤ B →
      (∀ g ∈ (ts.foldl accStep s).1, GwLT B g) ∧ (∀ v ∈ (ts.foldl accStep s).2, v < B) ∧
        (ts.foldl accStep s).1.length = s.1.length + ts.length ∧
        (ts.foldl accStep s).2.length ≤ s.2.length + ts.length
  | [], s, hP, hS, _, _ => ⟨hP, hS, by simp, by simp⟩
  | t :: ts, s, hP, hS, ht, hl => by
      simp only [List.length_cons] at hl
      obtain ⟨a1, a2, a3, a4⟩ := accStep_inv (t := t) hP hS (ht t List.mem_cons_self) (by omega)
      obtain ⟨b1, b2, b3, b4⟩ := foldl_accStep_inv ts (accStep s t) a1 a2
        (fun t' h => ht t' (List.mem_cons_of_mem _ h)) (by omega)
      refine ⟨b1, b2, ?_, ?_⟩ <;> simp only [List.foldl_cons, List.length_cons] <;> omega

/-- `2 n` is at most `2 ^ (n + 1)`. -/
theorem two_mul_le_two_pow (n : ℕ) : 2 * n ≤ 2 ^ (n + 1) := by
  have := Nat.lt_two_pow_self (n := n)
  rw [pow_succ]
  omega

/-- **A compiled term keeps the bound of the numbers**: its nodes have numbers below the bound when the program, the
indices of the term and the new length lie below it, one node per token, and its address lies below the bound. -/
theorem compileAcc_lt {B : ℕ} {P : List GroupWordNode} {w : AccTerm} (hP : ∀ g ∈ P, GwLT B g)
    (hw : ∀ t ∈ w.tokens, t.2 < B) (hl : P.length + w.tokens.length ≤ B) :
    (∀ g ∈ (compileAcc w P).1, GwLT B g) ∧ (compileAcc w P).2 < B ∧
      (compileAcc w P).1.length = P.length + w.tokens.length := by
  have h := foldl_accStep_tokens w [] P []
  rw [List.append_nil, List.foldl_nil] at h
  obtain ⟨b1, b2, b3, -⟩ := foldl_accStep_inv w.tokens (P, []) hP (by simp) hw hl
  rw [h] at b1 b2 b3
  exact ⟨b1, b2 _ List.mem_cons_self, b3⟩

/-- The constant of the prefix bound of the compilation of terms. -/
def accConstant : ℕ := 100

/-- **Every prefix state of the compilation is quadratic in the input**: a token adds one node and one address, their
numbers below the length of the program or read off the input. -/
theorem accStep_prefixBound :
    TM2ThreadedListFold.IntermediateStateSizeBound gSB accTokBits (fun x => accStep x.1 x.2)
      (monomialMajorant accConstant 2) := by
  intro s entries consumed remaining hsplit
  have hin : (TM2ThreadedListFold.inputEncoding gSB accTokBits).size (s, entries) =
      2 * gSB.size s + 1 + (listBitEncoding accTokBits).size entries := prodBitEncoding_size _ _ _
  generalize (TM2ThreadedListFold.inputEncoding gSB accTokBits).size (s, entries) = n at hin ⊢
  have run : TM2ThreadedListFold.stateAfter (fun x => accStep x.1 x.2) s consumed = consumed.foldl accStep s := rfl
  rw [run]
  obtain ⟨P, st⟩ := s
  have hs : gSB.size (P, st) = 2 * gWB.size P + 1 + LNB.size st := prodBitEncoding_size _ _ _
  have hP : ∀ g ∈ P, GwLT (2 ^ (n + 1)) g := fun g hg => gwLT_of_size (by
    have : gwBits.size g ≤ gWB.size P := elementSize_le_listBitEncodingSize gwBits hg
    omega)
  have hS : ∀ v ∈ st, v < 2 ^ (n + 1) := fun v hv => lt_two_pow_of_size (by
    have : natBitEncoding.size v ≤ LNB.size st := elementSize_le_listBitEncodingSize NB hv
    omega)
  have hT : ∀ t ∈ consumed, t.2 < 2 ^ (n + 1) := fun t ht => by
    have hmem : t ∈ entries := by rw [hsplit]; exact List.mem_append_left _ ht
    have h1 := elementSize_le_listBitEncodingSize accTokBits hmem
    have h2 : accTokBits.size t = 2 * natBitEncoding.size t.1 + 1 + natBitEncoding.size t.2 :=
      prodBitEncoding_size _ _ _
    exact lt_two_pow_of_size (by omega)
  have hlP : P.length ≤ gWB.size P := length_le_listBitEncodingSize gwBits P
  have hlS : st.length ≤ LNB.size st := length_le_listBitEncodingSize NB st
  have hlE := length_le_listBitEncodingSize accTokBits entries
  have hc : consumed.length ≤ entries.length := by rw [hsplit]; simp
  have hpow := two_mul_le_two_pow n
  obtain ⟨b1, b2, b3, b4⟩ := foldl_accStep_inv consumed (P, st) hP hS hT (by simp only; omega)
  generalize consumed.foldl accStep (P, st) = fin at b1 b2 b3 b4 ⊢
  obtain ⟨P', st'⟩ := fin
  simp only at b1 b2 b3 b4
  have e1 : gWB.size P' ≤ 2 * (P'.length * (3 * (n + 1) + 6 + 1) + 1) :=
    listBitEncoding_size_le _ _ _ fun g hg => gwBits_size_le (b1 g hg)
  have e2 : LNB.size st' ≤ 2 * (st'.length * ((n + 1) + 1) + 1) :=
    listBitEncoding_size_le _ _ _ fun v hv => size_le_of_lt_two_pow (b2 v hv)
  have e3 : gSB.size (P', st') = 2 * gWB.size P' + 1 + LNB.size st' := prodBitEncoding_size _ _ _
  have k1 : P'.length * (3 * (n + 1) + 6 + 1) ≤ (2 * n) * (3 * n + 10) := Nat.mul_le_mul (by omega) (by omega)
  have k2 : st'.length * ((n + 1) + 1) ≤ (2 * n) * (n + 2) := Nat.mul_le_mul (by omega) le_rfl
  have k3 : 2 * (2 * (2 * n * (3 * n + 10) + 1)) + 1 + 2 * (2 * n * (n + 2) + 1) ≤ accConstant * (n + 1) ^ 2 := by
    rw [accConstant]
    nlinarith
  rw [monomialMajorant_eval]
  omega

/-- **The compilation of a list of tokens after a program with a stack**, by one threaded fold. -/
def accFoldProgram : Program ((List GroupWordNode × List ℕ) × List (ℕ × ℕ)) (List GroupWordNode × List ℕ)
    (prodBitEncoding gSB (listBitEncoding accTokBits)) gSB :=
  threadedListFold gSB accTokBits accStepProgram accConstant 2 accStep_prefixBound

/-- Running the program `accFoldProgram` on `(s, ts)` returns `ts.foldl accStep s`. -/
@[simp] theorem accFoldProgram_run (s : List GroupWordNode × List ℕ) (ts : List (ℕ × ℕ)) :
    accFoldProgram.run (s, ts) = ts.foldl accStep s := rfl

/-- **A group term compiled after a program of group words** (`compileAcc`), input `(P, a)`: the new program and the
address of the term. -/
def compileAccProgram : Program (List GroupWordNode × AccTerm) (List GroupWordNode × ℕ)
    (prodBitEncoding gWB accTermBits) (prodBitEncoding gWB NB) :=
  let I := prodBitEncoding gWB accTermBits
  let init : Program _ (List GroupWordNode × List ℕ) I gSB :=
    (projectFirst gWB accTermBits).fanout (constant I LNB [])
  let toks : Program _ (List (ℕ × ℕ)) I (listBitEncoding accTokBits) := tokensProgram.comp (projectSecond _ _)
  let fin : Program _ (List GroupWordNode × List ℕ) I gSB := accFoldProgram.comp (init.fanout toks)
  ((projectFirst gWB LNB).comp fin).fanout (getDP (constant I NB 0) ((projectSecond gWB LNB).comp fin) 0)

/-- Running the program `compileAccProgram` on `(P, a)` returns `compileAcc a P`. -/
theorem compileAccProgram_run (P : List GroupWordNode) (a : AccTerm) :
    compileAccProgram.run (P, a) = compileAcc a P := by
  have h := foldl_accStep_tokens a [] P []
  rw [List.append_nil] at h
  simp only [compileAccProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    constant_run, tokensProgram_run, accFoldProgram_run, getDP_run, h, List.foldl_nil]
  rfl

end AccProg

end SymPlGH.Record.Direct

/-! ## Word nodes as decorated nodes -/

namespace SymPlGH.Algorithm.Bands

open SymPlGH.Record.Direct

/-- **A decorated node read as a word node**: the empty node, the identifier of a letter (the first entry of its
label), a concatenation, a reversal (the dual) and an application (the decoration). -/
def WNode.ofDeco : DecoNode → WNode
  | .empty => .nil
  | .letter p => .unit p.2.1
  | .cat a b => .cat a b
  | .dual a => .rev a
  | .deco f a => .app f a

/-- Converting a word node to a decorated node and back gives it back. -/
theorem WNode.ofDeco_toDeco (w : WNode) : WNode.ofDeco w.toDeco = w := by
  cases w <;> rfl

end SymPlGH.Algorithm.Bands

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Algorithm.Bands

/-- **The encoding of the nodes of a word program**: the encoding of their decorated nodes. -/
def wNodeBits : BitEncoding WNode :=
  SymPlGH.Evaluation.Odd.Record.EvenProg.BitEncoding.ofPartialInverse decoNodeBits WNode.toDeco
    (fun d => some (WNode.ofDeco d)) (fun w => by rw [WNode.ofDeco_toDeco])

/-- The encoding of a word program. -/
abbrev wProgBits : BitEncoding WProg := listBitEncoding wNodeBits

/-- A word node has the bits of its decorated node. -/
theorem wNodeBits_encode (w : WNode) : wNodeBits.encode w = decoNodeBits.encode w.toDeco := rfl

/-- **A word program has the bits of its decorated program.** -/
theorem wProgBits_encode (wp : WProg) : wProgBits.encode wp = decoProgramBits.encode (WProg.toDeco wp) :=
  (listBitEncoding_encode_map_of_encode_eq wNodeBits decoNodeBits WNode.toDeco (fun _ => rfl) wp).symm

/-- **A word program as its decorated program** (the same bits). -/
def wProgAsDecoProgram : Program WProg DecoProgram wProgBits decoProgramBits :=
  Structured.Program.ofEncodedWord decoProgramBits (encodeAsBits wProgBits) WProg.toDeco fun wp => by
    rw [encodeAsBits_run]
    exact wProgBits_encode wp

/-- Running the program `wProgAsDecoProgram` on `wp` returns `WProg.toDeco wp`. -/
@[simp] theorem wProgAsDecoProgram_run (wp : WProg) : wProgAsDecoProgram.run wp = WProg.toDeco wp := rfl

end SymPlGH.Record.Direct
