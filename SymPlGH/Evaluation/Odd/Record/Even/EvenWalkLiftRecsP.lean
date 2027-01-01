module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkLiftRecs
public import SymPlGH.Even.Direct.LabelledTextLiftsProgram
public import SymPlGH.Evaluation.Odd.Record.TokenSize

/-!
# The records of the subterms at the lifts as a program

Lemma 14.37 (the evaluation is a polynomial-time program), Lemma 14.37. The
records at the lifts of all tokens of a compressed expression are computed in polynomial time from its tokens, its word
program and the tuple of its variables:

* `tokenInPermProgram`: the permutation of the input word of the node of a token, read off the table of the
  permutations of the words of the word program (`tokenInPermOf_table`), as `tokenPermProgram` for the output word;
* `liftRecStepProgram`: one token of the pass of the records at the lifts; a record is an element of a finite type, so every
  combination of records is a program on a finite domain;
* `liftRecsFoldProgram`: the pass, by one fold whose every intermediate state has at most a constant number of bits per
  token more than its input (`liftRecs_prefixBound`);
* `liftRecsProgram`: the records of all tokens (`liftRecsProgram_run`);
* `liftInPP`, `liftOutPP`, `liftTopProgram`: the permutations of the words of the subterm at a token and its top label at a
  lift, read off the records held by an environment.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion CToken WordProgram ctokenBits finTypeBits finTypeBits_size_le
  liftBits liftPairBits liftTableBits tokenPermOf tokenPermProgram tokenPermProgram_run tokenPermOf_table
  wordPermTable wordPermTableProgram wordPermTableProgram_run portWordPerm_table dualPortPerm_table getD_ofFn_eq
  mulHProgram mulHProgram_run tokenLetter tokenPerm wordNodeBits)
open SymPlGH.Record.Direct.CompileProg (NB BB PB ifProgram ifProgram_run)

/-! ## The permutations of the input words of the tokens -/

section Table

variable {L : ExactFieldPresentation} {R R' : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters R' R.letters H) (X : CompressedExpansion R.signature)

/-- **The permutation of the input word of the node of a token**, read off the table of the word program: of the input
word of a coupon, of the letter of a reader, of the port word of a table or an identity, of the dual and the word at a
cap. -/
def tokenInPermOf (table : List (H × H)) (t : CToken) : H :=
  if t.1 = 0 then (List.ofFn fun k : Fin R.signature.coupons => wordPerm T.σ (R.signature.input k)).getD t.2.1 1
  else if t.1 = 1 then (List.ofFn T.σ).getD t.2.1 1
  else if t.1 = 2 ∨ t.1 = 3 then
    (if t.2.2.1.2 then (table.getD t.2.2.1.1 (1, 1)).2 else (table.getD t.2.2.1.1 (1, 1)).1)
  else if t.1 = 5 then
    (if t.2.2.1.2 then (table.getD t.2.2.1.1 (1, 1)).2 else (table.getD t.2.2.1.1 (1, 1)).1) *
      (if t.2.2.1.2 then (table.getD t.2.2.1.1 (1, 1)).1 else (table.getD t.2.2.1.1 (1, 1)).2)
  else 1

/-- **The permutation of the input word of a token read off the table is the permutation of the input word of its
node.** -/
theorem tokenInPermOf_table (ws : WordProgram) (t : CToken) :
    tokenInPermOf T (wordPermTable T X ws) t = tokenInPerm T X ws t := by
  unfold tokenInPermOf tokenInPerm
  rw [getD_ofFn_eq, getD_ofFn_eq]
  have hl : ∀ a : ℕ, ((tokenLetter (R := R) a).map T.σ).getD 1 = if h : a < R.letters then T.σ ⟨a, h⟩ else 1 := by
    intro a
    unfold tokenLetter
    split_ifs <;> rfl
  simp only [hl, portWordPerm_table, dualPortPerm_table]

variable [Fintype H]

/-- **The permutation of the input word of a token** read off the table of the word program, as a program. -/
def tokenInPermProgram :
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
  let isTag (t : ℕ) : Program _ Bool I BB := equal.comp (tag.fanout (constant I NB t))
  let get : Program _ (H × H) I (liftPairBits H) :=
    (selectFramedListGetD (liftPairBits H) (1, 1)).comp (((projectFirst NB BB).comp q1).fanout tab)
  let flag : Program _ Bool I BB := (projectSecond NB BB).comp q1
  let port : Program _ H I E := ifProgram flag ((projectSecond E E).comp get) ((projectFirst E E).comp get)
  let dualPort : Program _ H I E := ifProgram flag ((projectFirst E E).comp get) ((projectSecond E E).comp get)
  let coupon : Program _ H I E := (selectFramedListGetD E 1).comp (num.fanout (constant I
    (listBitEncoding E) (List.ofFn fun k : Fin R.signature.coupons => wordPerm T.σ (R.signature.input k))))
  let letter : Program _ H I E :=
    (selectFramedListGetD E 1).comp (num.fanout (constant I (listBitEncoding E) (List.ofFn T.σ)))
  ifProgram (isTag 0) coupon (ifProgram (isTag 1) letter (ifProgram (orBoolProgram.comp ((isTag 2).fanout (isTag 3))) port
    (ifProgram (isTag 5) (mulHProgram.comp (port.fanout dualPort)) (constant I E 1))))

/-- The program of the input lift of a token returns its lift read from the table. -/
theorem tokenInPermProgram_run (t : CToken) (table : List (H × H)) :
    (tokenInPermProgram T).run (t, table) = tokenInPermOf T table t := by
  obtain ⟨tag, num, ⟨i₁, b₁⟩, ⟨i₂, b₂⟩⟩ := t
  simp only [tokenInPermProgram, ifProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    equal_run, constant_run, selectFramedListGetD_run, mulHProgram_run, orBoolProgram_run, tokenInPermOf,
    List.getD_eq_getElem?_getD]
  by_cases h0 : tag = 0
  · subst h0; simp
  · by_cases h1 : tag = 1
    · subst h1; simp
    · by_cases h23 : tag = 2 ∨ tag = 3
      · rcases h23 with rfl | rfl <;> cases b₁ <;> simp
      · by_cases h5 : tag = 5
        · subst h5; cases b₁ <;> simp
        · simp [h0, h1, h23, h5]

/-- The encoding of a token with the permutations of its input and output words. -/
abbrev tokenPairBits (H : Type) [Fintype H] : BitEncoding (CToken × (H × H)) :=
  prodBitEncoding ctokenBits (liftPairBits H)

/-- A token with the permutations of the input and output words of its node, as a program. -/
def tokenPairProgram : Program (CToken × List (H × H)) (CToken × (H × H))
    (prodBitEncoding ctokenBits (liftTableBits H)) (tokenPairBits H) :=
  (projectFirst ctokenBits (liftTableBits H)).fanout ((tokenInPermProgram T).fanout (tokenPermProgram T))

/-- The program of a token with its lifts, at the table of the word program, returns the token with its input and
output lifts. -/
theorem tokenPairProgram_table (ws : WordProgram) (t : CToken) :
    (tokenPairProgram T).run (t, wordPermTable T X ws) = (t, (tokenInPerm T X ws t, tokenPerm T X ws t)) := by
  simp only [tokenPairProgram, Program.fanout_run, projectFirst_run, tokenInPermProgram_run, tokenPermProgram_run,
    tokenInPermOf_table, tokenPermOf_table]

end Table

/-! ## One token of the pass -/

section Step

variable {L : ExactFieldPresentation} {R : RecordDatum L} {H : Type} [Group H] [Fintype H] [DecidableEq H] {d : ℕ}
  (code : R.Perms ↪ Fin d) (act : H → R.Perms → R.Perms)

variable (R H) in
/-- The encoding of a record at the lifts, by its number. -/
abbrev lrecBits : BitEncoding (LRec H R.Perms) := finTypeBits (LRec H R.Perms)

variable (R H d) in
/-- The state of the pass: the tuple of the variables, the stack, the records of the tokens so far, the next
variable. -/
abbrev LPState := List (Fin d) × (List (LRec H R.Perms) × List (LRec H R.Perms) × ℕ)

variable (R H d) in
/-- The encoding of the state of the pass. -/
abbrev lpStateBits : BitEncoding (LPState R H d) :=
  prodBitEncoding (listBitEncoding (finBitEncoding d)) (prodBitEncoding (listBitEncoding (lrecBits R H))
    (prodBitEncoding (listBitEncoding (lrecBits R H)) NB))

/-- **One token of the pass of the records at the lifts** with the permutations of its words, at the tuple `y`. -/
def liftRecStepE (y : List (Fin d)) (st : List (LRec H R.Perms) × List (LRec H R.Perms) × ℕ)
    (e : CToken × (H × H)) : List (LRec H R.Perms) × List (LRec H R.Perms) × ℕ :=
  liftRecStep act (fun _ => e.2.1) (fun _ => e.2.2) (topY code y) st e.1

/-- **One token of the pass of the records at the lifts as a program**, input `((y, state), (token, permutations))`. -/
def liftRecStepProgram : Program (LPState R H d × (CToken × (H × H))) (LPState R H d)
    (prodBitEncoding (lpStateBits R H d) (tokenPairBits H)) (lpStateBits R H d) :=
  let E := liftBits H
  let RB := lrecBits R H
  let I := prodBitEncoding (lpStateBits R H d) (tokenPairBits H)
  let st : Program _ (LPState R H d) I (lpStateBits R H d) := projectFirst _ _
  let ys : Program _ (List (Fin d)) I (listBitEncoding (finBitEncoding d)) := (projectFirst _ _).comp st
  let stk : Program _ (List (LRec H R.Perms)) I (listBitEncoding RB) :=
    (projectFirst _ _).comp ((projectSecond _ _).comp st)
  let out : Program _ (List (LRec H R.Perms)) I (listBitEncoding RB) :=
    (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp st))
  let v : Program _ ℕ I NB := (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp st))
  let ent : Program _ (CToken × (H × H)) I (tokenPairBits H) := projectSecond _ _
  let tok : Program _ CToken I ctokenBits := (projectFirst _ _).comp ent
  let pin : Program _ H I E := (projectFirst E E).comp ((projectSecond _ _).comp ent)
  let pout : Program _ H I E := (projectSecond E E).comp ((projectSecond _ _).comp ent)
  let tag : Program _ ℕ I NB := (projectFirst NB (prodBitEncoding NB (prodBitEncoding PB PB))).comp tok
  let isTag (t : ℕ) : Program _ Bool I BB := equal.comp (tag.fanout (constant I NB t))
  let r (k : ℕ) : Program _ (LRec H R.Perms) I RB :=
    (selectFramedListGetD RB dfltLRec).comp ((constant I NB k).fanout stk)
  let letterR : Program _ (LRec H R.Perms) I RB :=
    (ofFiniteDomain (prodBitEncoding E RB) RB fun x => (x.1 * x.2.1, x.1 * x.2.2.1, x.2.2.2)).comp
      (pout.fanout (r 0))
  let compR : Program _ (LRec H R.Perms) I RB :=
    (ofFiniteDomain (prodBitEncoding RB RB) RB fun x =>
      (x.2.1, x.1.2.1, fun ρ => x.1.2.2 ρ * act (permTwist x.2.2.1 x.1.2.1 ρ) (x.2.2.2 ρ))).comp
      ((r 0).fanout (r 1))
  let tens_r : Program _ (LRec H R.Perms) I RB :=
    (ofFiniteDomain (prodBitEncoding RB RB) RB fun x =>
      (x.1.1 * x.2.1, x.1.2.1 * x.2.2.1,
        fun ρ => x.2.2.2 (permLift x.1.2.1 ρ) * act (permTwist x.2.1 x.2.2.1 (permLift x.1.2.1 ρ)) (x.1.2.2 ρ))).comp
      ((r 0).fanout (r 1))
  let label : Program _ R.Perms I permsBits :=
    (ofFiniteDomain (optionBitEncoding (finBitEncoding d)) permsBits
        fun o => (o.bind (Expr.decodePerm code)).getD 1).comp
      ((selectOptionalFramedList (finBitEncoding d)).comp (v.fanout ys))
  let leafR : Program _ (LRec H R.Perms) I RB :=
    (ofFiniteDomain (prodBitEncoding E (prodBitEncoding E (prodBitEncoding permsBits BB))) RB fun x =>
      (x.1, x.2.1, if x.2.2.2 then fun _ => x.2.2.1 else fun _ => 1)).comp
      (pin.fanout (pout.fanout (label.fanout (isTag 0))))
  let newR : Program _ (LRec H R.Perms) I RB :=
    ifProgram (isTag 7) letterR (ifProgram (isTag 8) compR (ifProgram (isTag 9) tens_r leafR))
  let dropK : Program _ ℕ I NB := ifProgram (isTag 7) (constant I NB 1)
    (ifProgram (orBoolProgram.comp ((isTag 8).fanout (isTag 9))) (constant I NB 2) (constant I NB 0))
  let varK : Program _ ℕ I NB := ifProgram (orBoolProgram.comp ((isTag 0).fanout
    (orBoolProgram.comp ((isTag 1).fanout (isTag 7))))) (constant I NB 1) (constant I NB 0)
  ys.fanout (((consFramedList RB).comp (newR.fanout ((dropVariableFramedList RB).comp (dropK.fanout stk)))).fanout
    (((appendFramedList RB).comp (out.fanout ((singletonFramedList RB).comp newR))).fanout (addP v varK)))

/-- One step of the program of the lifted records keeps the tuple and runs the step at it. -/
theorem liftRecStepProgram_run (y : List (Fin d)) (st : List (LRec H R.Perms) × List (LRec H R.Perms) × ℕ)
    (e : CToken × (H × H)) :
    (liftRecStepProgram code act).run ((y, st), e) = (y, liftRecStepE code act y st e) := by
  obtain ⟨stk, out, v⟩ := st
  obtain ⟨⟨tag, num, q1, q2⟩, pi, po⟩ := e
  simp only [liftRecStepProgram, ifProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    equal_run, constant_run, selectFramedListGetD_run, selectOptionalFramedList_run, orBoolProgram_run,
    consFramedList_run, dropVariableFramedList_run, appendFramedList_run, singletonFramedList_run, addP_run,
    liftRecStepE, liftRecStep, liftRecStack, liftNewRec, liftDrop, leafLRec, varCount, topY]
  by_cases h7 : tag = 7
  · subst h7; simp [ofFiniteDomain]
  · by_cases h8 : tag = 8
    · subst h8; simp [ofFiniteDomain]
    · by_cases h9 : tag = 9
      · subst h9; simp [ofFiniteDomain]
      · by_cases h0 : tag = 0
        · subst h0; simp [ofFiniteDomain]
        · by_cases h1 : tag = 1
          · subst h1; simp [ofFiniteDomain]
          · simp [ofFiniteDomain, h7, h8, h9, h0, h1]

end Step

/-! ## The pass as a fold -/

section Fold

variable {L : ExactFieldPresentation} {R : RecordDatum L} {H : Type} [Group H] [Fintype H] [DecidableEq H] {d : ℕ}
  (code : R.Perms ↪ Fin d) (act : H → R.Perms → R.Perms)

omit [Fintype H] [DecidableEq H] in
/-- One token adds at most one record to the stack, one record to the list and one variable. -/
theorem liftRecStepE_sizes (y : List (Fin d)) (st : List (LRec H R.Perms) × List (LRec H R.Perms) × ℕ)
    (e : CToken × (H × H)) :
    (liftRecStepE code act y st e).1.length ≤ st.1.length + 1 ∧
      (liftRecStepE code act y st e).2.1.length = st.2.1.length + 1 ∧
        (liftRecStepE code act y st e).2.2 ≤ st.2.2 + 1 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [liftRecStepE, liftRecStep, liftRecStack, List.length_cons, List.length_drop]
    omega
  · simp [liftRecStepE, liftRecStep]
  · simp only [liftRecStepE, liftRecStep, varCount]
    split_ifs <;> omega

omit [Fintype H] [DecidableEq H] in
/-- Folding the step of the lifted records over `n` entries grows the stack and the output by at most `n` records
each. -/
theorem liftRecStepE_foldl_sizes (y : List (Fin d)) : ∀ (es : List (CToken × (H × H)))
    (st : List (LRec H R.Perms) × List (LRec H R.Perms) × ℕ),
    (es.foldl (liftRecStepE code act y) st).1.length ≤ st.1.length + es.length ∧
      (es.foldl (liftRecStepE code act y) st).2.1.length = st.2.1.length + es.length ∧
        (es.foldl (liftRecStepE code act y) st).2.2 ≤ st.2.2 + es.length
  | [], st => by simp
  | e :: es, st => by
      rw [List.foldl_cons]
      obtain ⟨h1, h2, h3⟩ := liftRecStepE_sizes code act y st e
      obtain ⟨k1, k2, k3⟩ := liftRecStepE_foldl_sizes y es (liftRecStepE code act y st e)
      simp only [List.length_cons]
      omega

/-- Folding the step program of the lifted records keeps the tuple and folds the step. -/
theorem liftRecStepProgram_foldl (y : List (Fin d)) : ∀ (es : List (CToken × (H × H)))
    (st : List (LRec H R.Perms) × List (LRec H R.Perms) × ℕ),
    es.foldl (fun s e => (liftRecStepProgram code act).run (s, e)) (y, st) = (y, es.foldl (liftRecStepE code act y) st)
  | [], _ => rfl
  | e :: es, st => by
      rw [List.foldl_cons, List.foldl_cons, liftRecStepProgram_run, liftRecStepProgram_foldl y es]

variable (R H) in
/-- The uniform bound of the bits of a record at the lifts. -/
abbrev lrecBound : ℕ := finBitEncodingUniformBound (Fintype.card (LRec H R.Perms))

variable (R H) in
/-- The constant of the prefix bound of the pass. -/
def liftRecsConstant : ℕ := 16 * (lrecBound R H + 2)

/-- The intermediate states of the fold of the lifted records are bounded by a linear majorant. -/
theorem liftRecs_prefixBound :
    TM2ThreadedListFold.IntermediateStateSizeBound (lpStateBits R H d) (tokenPairBits H)
      (liftRecStepProgram code act).run (monomialMajorant (liftRecsConstant R H) 1) := by
  intro init entries consumed remaining hsplit
  obtain ⟨y, stk, out, v⟩ := init
  have run : TM2ThreadedListFold.stateAfter (liftRecStepProgram code act).run (y, (stk, out, v)) consumed =
      (y, consumed.foldl (liftRecStepE code act y) (stk, out, v)) := by
    simp only [TM2ThreadedListFold.stateAfter, liftRecStepProgram_foldl]
  rw [run]
  obtain ⟨h1, h2, h3⟩ := liftRecStepE_foldl_sizes code act y consumed (stk, out, v)
  generalize consumed.foldl (liftRecStepE code act y) (stk, out, v) = fin at h1 h2 h3 ⊢
  obtain ⟨stk', out', v'⟩ := fin
  simp only at h1 h2 h3
  have hB : ∀ r : LRec H R.Perms, (lrecBits R H).size r ≤ lrecBound R H := fun r => finTypeBits_size_le _ r
  have s1 := listBitEncoding_size_le (lrecBits R H) stk' (lrecBound R H) (fun r _ => hB r)
  have s2 := listBitEncoding_size_le (lrecBits R H) out' (lrecBound R H) (fun r _ => hB r)
  have l1 := length_le_listBitEncodingSize (lrecBits R H) stk
  have l2 := length_le_listBitEncodingSize (lrecBits R H) out
  have l3 := length_le_listBitEncodingSize (tokenPairBits H) entries
  have l4 : consumed.length ≤ entries.length := by rw [hsplit]; simp
  have sv : natBitEncoding.size v' ≤ natBitEncoding.size v + consumed.length :=
    (natBitEncoding_size_mono h3).trans (TokenTable.natSize_add_le v consumed.length)
  have e1 : (lpStateBits R H d).size (y, (stk', out', v')) = 2 * (listBitEncoding (finBitEncoding d)).size y + 1 +
      (2 * (listBitEncoding (lrecBits R H)).size stk' + 1 +
        (2 * (listBitEncoding (lrecBits R H)).size out' + 1 + natBitEncoding.size v')) := by
    simp only [lpStateBits, prodBitEncoding_size]
  have e0 : (TM2ThreadedListFold.inputEncoding (lpStateBits R H d) (tokenPairBits H)).size
      ((y, (stk, out, v)), entries) = 2 * (2 * (listBitEncoding (finBitEncoding d)).size y + 1 +
        (2 * (listBitEncoding (lrecBits R H)).size stk + 1 +
          (2 * (listBitEncoding (lrecBits R H)).size out + 1 + natBitEncoding.size v))) + 1 +
      (listBitEncoding (tokenPairBits H)).size entries := by
    simp only [TM2ThreadedListFold.inputEncoding, lpStateBits, prodBitEncoding_size]
  rw [e1, e0, monomialMajorant_eval, pow_one]
  unfold liftRecsConstant
  generalize lrecBound R H = B at *
  generalize (listBitEncoding (finBitEncoding d)).size y = sy at *
  generalize (listBitEncoding (lrecBits R H)).size stk = ss at *
  generalize (listBitEncoding (lrecBits R H)).size out = so at *
  generalize (listBitEncoding (tokenPairBits H)).size entries = se at *
  generalize (listBitEncoding (lrecBits R H)).size stk' = ss' at *
  generalize (listBitEncoding (lrecBits R H)).size out' = so' at *
  generalize natBitEncoding.size v = nv at *
  generalize natBitEncoding.size v' = nv' at *
  have k1 : stk'.length * (B + 1) ≤ (ss + se) * (B + 1) := Nat.mul_le_mul_right _ (by omega)
  have k2 : out'.length * (B + 1) ≤ (so + se) * (B + 1) := Nat.mul_le_mul_right _ (by omega)
  nlinarith

/-- **The pass of the records at the lifts**, by one fold over the tokens with their permutations. -/
def liftRecsFoldProgram : Program (LPState R H d × List (CToken × (H × H))) (LPState R H d)
    (TM2ThreadedListFold.inputEncoding (lpStateBits R H d) (tokenPairBits H)) (lpStateBits R H d) :=
  threadedListFold (lpStateBits R H d) (tokenPairBits H) (liftRecStepProgram code act) (liftRecsConstant R H) 1
    (liftRecs_prefixBound code act)

/-- The fold program of the lifted records keeps the tuple and folds the step over the entries. -/
theorem liftRecsFoldProgram_run (y : List (Fin d)) (st : List (LRec H R.Perms) × List (LRec H R.Perms) × ℕ)
    (es : List (CToken × (H × H))) :
    (liftRecsFoldProgram code act).run ((y, st), es) = (y, es.foldl (liftRecStepE code act y) st) := by
  simp only [liftRecsFoldProgram, threadedListFold_run, TM2ThreadedListFold.foldWords]
  exact liftRecStepProgram_foldl code act y es st

end Fold

/-! ## The records of all tokens -/

section Recs

variable {L : ExactFieldPresentation} {R R' R₀ : RecordDatum L} {H : Type} [Group H] [Fintype H] [DecidableEq H]
  (T : LiftedLetters R' R₀.letters H) (X : CompressedExpansion R₀.signature)
  (letterP : Program (ℕ × Bool) ℕ PB NB) (letter_run : ∀ x, letterP.run x = (X.letterOf x).val)
  {d : ℕ} (code : R.Perms ↪ Fin d) (act : H → R.Perms → R.Perms)

/-- **The records at the lifts of all tokens** of a compressed expression, from its tokens, its word program and the
tuple of its variables. -/
def liftRecsProgram : Program ((List CToken × WordProgram) × List (Fin d)) (List (LRec H R.Perms))
    (prodBitEncoding (prodBitEncoding (listBitEncoding ctokenBits) (listBitEncoding wordNodeBits))
      (listBitEncoding (finBitEncoding d))) (listBitEncoding (lrecBits R H)) :=
  let I := prodBitEncoding (prodBitEncoding (listBitEncoding ctokenBits) (listBitEncoding wordNodeBits))
    (listBitEncoding (finBitEncoding d))
  let toks : Program _ (List CToken) I (listBitEncoding ctokenBits) := (projectFirst _ _).comp (projectFirst _ _)
  let ws : Program _ WordProgram I (listBitEncoding wordNodeBits) := (projectSecond _ _).comp (projectFirst _ _)
  let ys : Program _ (List (Fin d)) I (listBitEncoding (finBitEncoding d)) := projectSecond _ _
  let table := (wordPermTableProgram T X letterP letter_run).comp ws
  let entries : Program _ (List (CToken × (H × H))) I (listBitEncoding (tokenPairBits H)) :=
    (mapFramedList (tokenPairProgram T)).comp ((attachRetainedToFramedList ctokenBits (liftTableBits H)).comp
      (toks.fanout table))
  let init : Program _ (LPState R H d) I (lpStateBits R H d) :=
    ys.fanout (constant I (prodBitEncoding (listBitEncoding (lrecBits R H))
      (prodBitEncoding (listBitEncoding (lrecBits R H)) NB)) ([], [], 0))
  (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp
    ((liftRecsFoldProgram code act).comp (init.fanout entries))))

/-- **The program lists the records at the lifts of all tokens of the compressed expression.** -/
theorem liftRecsProgram_run (c : CExpr R₀.signature) (ws : WordProgram) (y : List (Fin d)) :
    (liftRecsProgram T X letterP letter_run code act).run ((c.tokens, ws), y) = liftRecsOf T X ws code act y c 0 := by
  have ha : (c.tokens.map fun t => (tokenPairProgram T).run (t, wordPermTable T X ws)) =
      c.tokens.map fun t => (t, (tokenInPerm T X ws t, tokenPerm T X ws t)) :=
    List.map_congr_left fun t _ => tokenPairProgram_table T X ws t
  have hf : ∀ (toks : List CToken) (st : List (LRec H R.Perms) × List (LRec H R.Perms) × ℕ),
      (toks.map fun t => (t, (tokenInPerm T X ws t, tokenPerm T X ws t))).foldl (liftRecStepE code act y) st =
        toks.foldl (liftRecStep act (tokenInPerm T X ws) (tokenPerm T X ws) (topY code y)) st := by
    intro toks
    induction toks with
    | nil => intro st; rfl
    | cons t toks ih => intro st; rw [List.map_cons, List.foldl_cons, List.foldl_cons, ih]; rfl
  simp only [liftRecsProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, constant_run,
    wordPermTableProgram_run, attachRetainedToFramedList_run, mapFramedList_run, List.map_map, Function.comp_def, ha,
    liftRecsFoldProgram_run, hf]
  have h := lift_fold T X ws code act y c [] [] [] 0
  rw [List.append_nil] at h
  rw [h]
  simp

end Recs

/-! ## The data at a token read off the records -/

section Fields

variable {L : ExactFieldPresentation} {R : RecordDatum L} {H : Type} [Group H] [Fintype H] [DecidableEq H]
  {E : Type} {eE : BitEncoding E} (recsE : Program E (List (LRec H R.Perms)) eE (listBitEncoding (lrecBits R H)))

/-- The record at the lifts at a token, read off the records held by an environment. -/
def liftRecAtProgram : Program (E × ℕ) (LRec H R.Perms) (prodBitEncoding eE NB) (lrecBits R H) :=
  (selectFramedListGetD (lrecBits R H) dfltLRec).comp ((projectSecond eE NB).fanout (recsE.comp (projectFirst eE NB)))

/-- **The permutation of the input word of the subterm at a token**, read off the records, as a program. -/
def liftInPP : Program (E × ℕ) H (prodBitEncoding eE NB) (liftBits H) :=
  (ofFiniteDomain (lrecBits R H) (liftBits H) fun r => r.1).comp (liftRecAtProgram recsE)

/-- **The permutation of the output word of the subterm at a token**, read off the records, as a program. -/
def liftOutPP : Program (E × ℕ) H (prodBitEncoding eE NB) (liftBits H) :=
  (ofFiniteDomain (lrecBits R H) (liftBits H) fun r => r.2.1).comp (liftRecAtProgram recsE)

/-- **The top label of the subterm at a token at a right lift**, read off the records, as a program. -/
def liftTopProgram : Program (E × (ℕ × H)) R.Perms (prodBitEncoding eE (prodBitEncoding NB (liftBits H))) permsBits :=
  (ofFiniteDomain (prodBitEncoding (lrecBits R H) (liftBits H)) permsBits fun x => x.1.2.2 x.2).comp
    (((liftRecAtProgram recsE).comp ((projectFirst _ _).fanout ((projectFirst _ _).comp (projectSecond _ _)))).fanout
      ((projectSecond _ _).comp (projectSecond _ _)))

/-- The program of the input lift at a token returns the input lift of the record at the token. -/
theorem liftInPP_run (env : E) (p : ℕ) : (liftInPP recsE).run (env, p) = (liftRecAt (recsE.run env) p).1 := by
  simp [liftInPP, liftRecAtProgram, liftRecAt, ofFiniteDomain, List.getD_eq_getElem?_getD, dfltLRec]

/-- The program of the output lift at a token returns the output lift of the record at the token. -/
theorem liftOutPP_run (env : E) (p : ℕ) : (liftOutPP recsE).run (env, p) = (liftRecAt (recsE.run env) p).2.1 := by
  simp [liftOutPP, liftRecAtProgram, liftRecAt, ofFiniteDomain, List.getD_eq_getElem?_getD, dfltLRec]

/-- The program of the lifted top label at a token returns the top label of the record at the token. -/
theorem liftTopProgram_run (env : E) (p : ℕ) (ρ : H) :
    (liftTopProgram recsE).run (env, (p, ρ)) = (liftRecAt (recsE.run env) p).2.2 ρ := by
  simp [liftTopProgram, liftRecAtProgram, liftRecAt, ofFiniteDomain, List.getD_eq_getElem?_getD, dfltLRec]

end Fields

end SymPlGH.Evaluation.Odd.Record.EvenProg
