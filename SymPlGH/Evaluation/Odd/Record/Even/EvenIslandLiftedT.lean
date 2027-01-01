module

public import SymPlGH.Even.Direct.Typed.TypedCoreTokens
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkLiftRecsP
public import SymPlGH.Even.Direct.Core.CoreListOps

/-!
# The typed tokens of an island core as a program

Lemma 14.37. The typed node of an island core at a right lift has the
tokens of the core, each typed at its own lift (`tokens_typedCExpr`). The lifts are read by one pass over the tokens in
reverse (`liftPassStep`): a stack holds the lifts of the subterms still to be read, starting with the right lift of the
core; every token takes the lift on top; a composite leaves it to both arms, a tensor product to its second arm and,
below, to its first arm the lift after the output of the second arm, read off the permutation at the token before it
(the root of the second arm); a letter of a selection is read at its own left lift, which it leaves to the letter
before it. With the permutations of the output words of the subterms at their roots, the pass gives the lifts of the
tokens (`foldl_liftPassStep`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CToken tokLifts letterLifts letterLifts_append_single getD_ofFn_eq)

/-! ## The lifts of the tokens by a pass in reverse -/

section Pass

variable {L : ExactFieldPresentation} {R₀ R : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters R R₀.letters H) (outPT : ℕ → H)

/-- **One token of the pass in reverse**: the token takes the lift on top of the stack; a composite leaves it to both
arms, a tensor product to its second arm and, below, to its first arm the lift after the output of the second arm,
read off the permutation `e.2` at the token before it; a letter is read at its own left lift, which it leaves to the
letter before it; the lift of the token is put in front of the lifts read. -/
def liftPassStep (σs : List H) (st : List H × List H) (e : CToken × H) : List H × List H :=
  if e.1.1 = 8 then (st.1.getD 0 1 :: st.1.getD 0 1 :: st.1.drop 1, st.1.getD 0 1 :: st.2)
  else if e.1.1 = 9 then (st.1.getD 0 1 :: e.2⁻¹ * st.1.getD 0 1 :: st.1.drop 1, st.1.getD 0 1 :: st.2)
  else if e.1.1 = 7 then
    ((σs.getD e.1.2.1 1)⁻¹ * st.1.getD 0 1 :: st.1.drop 1, (σs.getD e.1.2.1 1)⁻¹ * st.1.getD 0 1 :: st.2)
  else (st.1.drop 1, st.1.getD 0 1 :: st.2)

end Pass

/-! ## The pass as a program -/

section PassProgram

open SymPlGH.Record.Direct (ctokenBits cportBits liftBits liftBitBound liftBits_size_le)
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run enumProgram enumProgram_run revProgram revProgram_run)

variable {L : ExactFieldPresentation} {R₀ R : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters R R₀.letters H)

variable {I : Type} {eI : BitEncoding I}
variable (H) in
/-- The encoding of the state of the pass: the stack of the lifts and the lifts read. -/
abbrev lpassBits : BitEncoding (List H × List H) :=
  prodBitEncoding (listBitEncoding (liftBits H)) (listBitEncoding (liftBits H))

variable (H) in
/-- The encoding of an entry of the pass: a token and the permutation at the token before it. -/
abbrev lentryBits : BitEncoding (CToken × H) := prodBitEncoding ctokenBits (liftBits H)
/-- **One token of the pass in reverse as a program.** -/
def liftPassStepP : Program ((List H × List H) × (CToken × H)) (List H × List H)
    (prodBitEncoding (lpassBits H) (lentryBits H)) (lpassBits H) :=
  let E := liftBits H
  let I := prodBitEncoding (lpassBits H) (lentryBits H)
  let stk : Program _ (List H) I (listBitEncoding E) :=
    (projectFirst (listBitEncoding E) (listBitEncoding E)).comp (projectFirst _ _)
  let acc : Program _ (List H) I (listBitEncoding E) :=
    (projectSecond (listBitEncoding E) (listBitEncoding E)).comp (projectFirst _ _)
  let tok : Program _ CToken I ctokenBits := (projectFirst ctokenBits E).comp (projectSecond _ _)
  let hO : Program _ H I E := (projectSecond ctokenBits E).comp (projectSecond _ _)
  let tag : Program _ ℕ I NB := (projectFirst NB (prodBitEncoding NB (prodBitEncoding cportBits cportBits))).comp tok
  let num : Program _ ℕ I NB := (projectFirst NB (prodBitEncoding cportBits cportBits)).comp
    ((projectSecond NB (prodBitEncoding NB (prodBitEncoding cportBits cportBits))).comp tok)
  let top : Program _ H I E := getDP (constant I NB 0) stk 1
  let rest : Program _ (List H) I (listBitEncoding E) :=
    (dropVariableFramedList E).comp ((constant I NB 1).fanout stk)
  let invMul (x y : Program _ H I E) : Program _ H I E :=
    (ofFiniteDomain (prodBitEncoding E E) E fun p : H × H => p.1⁻¹ * p.2).comp (x.fanout y)
  let lt : Program _ H I E := invMul (getDP num (constant I (listBitEncoding E) (List.ofFn T.σ)) 1) top
  ifProgram (isNatProgram tag 8) ((consP top (consP top rest)).fanout (consP top acc))
    (ifProgram (isNatProgram tag 9) ((consP top (consP (invMul hO top) rest)).fanout (consP top acc))
      (ifProgram (isNatProgram tag 7) ((consP lt rest).fanout (consP lt acc)) (rest.fanout (consP top acc))))
/-- The lift pass step program computes one step. -/
theorem liftPassStepP_run (st : List H × List H) (e : CToken × H) :
    (liftPassStepP T).run (st, e) = liftPassStep (List.ofFn T.σ) st e := by
  obtain ⟨stk, acc⟩ := st
  obtain ⟨⟨tag, num, q1, q2⟩, h⟩ := e
  simp only [liftPassStepP, ifProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    isNatProgram_run, getDP_run, constant_run, dropVariableFramedList_run, consP_run, ofFiniteDomain_run, liftPassStep]
  by_cases h8 : tag = 8
  · subst h8
    simp
  · by_cases h9 : tag = 9
    · subst h9
      simp
    · by_cases h7 : tag = 7
      · subst h7
        simp
      · simp [h8, h9, h7]

omit [Fintype H] in
/-- One token adds at most two lifts to the stack and one to the lifts read. -/
theorem liftPassStep_sizes (σs : List H) (st : List H × List H) (e : CToken × H) :
    (liftPassStep σs st e).1.length ≤ st.1.length + 2 ∧ (liftPassStep σs st e).2.length = st.2.length + 1 := by
  unfold liftPassStep
  split_ifs <;> simp <;> omega

omit [Fintype H] in
/-- The sizes of the stacks along the lift pass fold. -/
theorem liftPassStep_foldl_sizes (σs : List H) : ∀ (es : List (CToken × H)) (st : List H × List H),
    (es.foldl (liftPassStep σs) st).1.length ≤ st.1.length + 2 * es.length ∧
      (es.foldl (liftPassStep σs) st).2.length = st.2.length + es.length
  | [], st => by simp
  | e :: es, st => by
      rw [List.foldl_cons]
      obtain ⟨h1, h2⟩ := liftPassStep_sizes σs st e
      obtain ⟨k1, k2⟩ := liftPassStep_foldl_sizes σs es (liftPassStep σs st e)
      simp only [List.length_cons]
      omega

/-- Folding the lift pass step program computes the lift pass. -/
theorem liftPassStepP_foldl : ∀ (es : List (CToken × H)) (st : List H × List H),
    es.foldl (fun s e => (liftPassStepP T).run (s, e)) st = es.foldl (liftPassStep (List.ofFn T.σ)) st
  | [], _ => rfl
  | e :: es, st => by
      rw [List.foldl_cons, List.foldl_cons, liftPassStepP_run, liftPassStepP_foldl es]


variable (H) in
/-- The constant of the prefix bound of the pass. -/
def liftPassConstant : ℕ := 16 * (liftBitBound H + 2)

/-- The intermediate states of the lift pass are bounded. -/
theorem liftPass_prefixBound :
    TM2ThreadedListFold.IntermediateStateSizeBound (lpassBits H) (lentryBits H) (liftPassStepP T).run
      (monomialMajorant (liftPassConstant H) 1) := by
  intro init entries consumed remaining hsplit
  obtain ⟨stk, acc⟩ := init
  have run : TM2ThreadedListFold.stateAfter (liftPassStepP T).run (stk, acc) consumed =
      consumed.foldl (liftPassStep (List.ofFn T.σ)) (stk, acc) := by
    simp only [TM2ThreadedListFold.stateAfter, liftPassStepP_foldl]
  rw [run]
  obtain ⟨h1, h2⟩ := liftPassStep_foldl_sizes (List.ofFn T.σ) consumed (stk, acc)
  generalize consumed.foldl (liftPassStep (List.ofFn T.σ)) (stk, acc) = fin at h1 h2 ⊢
  obtain ⟨stk', acc'⟩ := fin
  simp only at h1 h2
  have hB : ∀ r : H, (liftBits H).size r ≤ liftBitBound H := fun r => liftBits_size_le r
  have s1 := listBitEncoding_size_le (liftBits H) stk' (liftBitBound H) (fun r _ => hB r)
  have s2 := listBitEncoding_size_le (liftBits H) acc' (liftBitBound H) (fun r _ => hB r)
  have l1 := length_le_listBitEncodingSize (liftBits H) stk
  have l2 := length_le_listBitEncodingSize (liftBits H) acc
  have l3 := length_le_listBitEncodingSize (lentryBits H) entries
  have l4 : consumed.length ≤ entries.length := by rw [hsplit]; simp
  have e1 : (lpassBits H).size (stk', acc') =
      2 * (listBitEncoding (liftBits H)).size stk' + 1 + (listBitEncoding (liftBits H)).size acc' := by
    simp only [lpassBits, prodBitEncoding_size]
  have e0 : (TM2ThreadedListFold.inputEncoding (lpassBits H) (lentryBits H)).size ((stk, acc), entries) =
      2 * (2 * (listBitEncoding (liftBits H)).size stk + 1 + (listBitEncoding (liftBits H)).size acc) + 1 +
        (listBitEncoding (lentryBits H)).size entries := by
    simp only [TM2ThreadedListFold.inputEncoding, lpassBits, prodBitEncoding_size]
  rw [e1, e0, monomialMajorant_eval, pow_one]
  unfold liftPassConstant
  generalize liftBitBound H = B at *
  generalize (listBitEncoding (liftBits H)).size stk = ss at *
  generalize (listBitEncoding (liftBits H)).size acc = sa at *
  generalize (listBitEncoding (lentryBits H)).size entries = se at *
  generalize (listBitEncoding (liftBits H)).size stk' = ss' at *
  generalize (listBitEncoding (liftBits H)).size acc' = sa' at *
  have k1 : stk'.length * (B + 1) ≤ (ss + 2 * se) * (B + 1) := Nat.mul_le_mul_right _ (by omega)
  have k2 : acc'.length * (B + 1) ≤ (sa + se) * (B + 1) := Nat.mul_le_mul_right _ (by omega)
  nlinarith


/-- **The pass in reverse**, by one fold over the entries. -/
def liftPassFoldP : Program ((List H × List H) × List (CToken × H)) (List H × List H)
    (TM2ThreadedListFold.inputEncoding (lpassBits H) (lentryBits H)) (lpassBits H) :=
  threadedListFold (lpassBits H) (lentryBits H) (liftPassStepP T) (liftPassConstant H) 1 (liftPass_prefixBound T)

/-- **The lifts of the tokens of a slice as a program**: the tokens numbered from their first position `qP`, each with
the permutation `outAtP` at the position before it, read in reverse by the pass from the right lift `ρP`. -/
def liftsP (qP : Program I ℕ eI NB) (ρP : Program I H eI (liftBits H))
    (toksP : Program I (List CToken) eI (listBitEncoding ctokenBits))
    (outAtP : Program (ℕ × I) H (prodBitEncoding NB eI) (liftBits H)) :
    Program I (List H) eI (listBitEncoding (liftBits H)) :=
  let body : Program ((ℕ × CToken) × I) (CToken × H) (prodBitEncoding (prodBitEncoding NB ctokenBits) eI)
      (lentryBits H) :=
    ((projectSecond NB ctokenBits).comp (projectFirst _ _)).fanout
      (outAtP.comp ((subP (addP (qP.comp (projectSecond _ _)) ((projectFirst NB ctokenBits).comp (projectFirst _ _)))
        (constant _ NB 1)).fanout (projectSecond _ _)))
  (projectSecond _ _).comp ((liftPassFoldP T).comp
    (((singleProgram ρP).fanout (constant eI (listBitEncoding (liftBits H)) [])).fanout (revProgram (mapWithProgram (enumProgram toksP) body))))


end PassProgram

/-! ## The typed tokens from the table of the word program -/

section Typing

open SymPlGH.Record.Direct (typedTok typedPort typedAddr portWordAt CompressedExpansion WordProgram wordPermTable
  wordPermTable_getD wordPermPair)

variable {L : ExactFieldPresentation} {R₀ R : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters R R₀.letters H)
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (I : T.CouponImage mat)

open SymPlGH.Record.Direct (ctokenBits cportBits liftBits liftPairBits liftTableBits)
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natMulProgram natMulProgram_run mapWithProgram mapWithProgram_run zipP zipP_run)

variable {Y : Type} {eY : BitEncoding Y}

end Typing

/-! ## The typed selected words -/

section Sel

open SymPlGH.Record.Direct (liftBits liftBitBound liftBits_size_le)

/-- The uniform bound of the bits of a selected letter of a datum. -/
abbrev slotBitBound {L : ExactFieldPresentation} (R : RecordDatum L) : ℕ :=
  ∑ b : (Σ a : Fin R.letters, Fin (R.readerCount a)), (slotBits (R := R)).size b

/-- The constant of the prefix bound of the typed selected word. -/
def selConstant {L : ExactFieldPresentation} (R : RecordDatum L) (H : Type) [Fintype H] : ℕ :=
  4 * (liftBitBound H + slotBitBound R + 2)

variable {L : ExactFieldPresentation} {R₀ R : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters R R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)

/-- The encoding of a selected letter of the untyped alphabet. -/
abbrev tslotBits : BitEncoding (Σ a : Fin R₀.letters, Fin (readers a)) :=
  finiteTypeBitEncoding (Σ a : Fin R₀.letters, Fin (readers a))

/-- **One letter of the typed selected word**: the typed letter at the lift with its reader in front, and the lift
after the letter. -/
def selStep (st : H × SelWord R) (x : Σ a : Fin R₀.letters, Fin (readers a)) : H × SelWord R :=
  (T.σ x.1 * st.1, ⟨T.lo st.1 x.1, finCongr (hreaders st.1 x.1).symm x.2⟩ :: st.2)

omit [Fintype H] in
/-- Folding the selection step reverses and selects. -/
theorem foldl_selStep : ∀ (tw : TSel readers) (l : H) (rev : SelWord R),
    (tw.foldl (selStep T readers hreaders) (l, rev)).2 = (T.selWord readers hreaders tw l).reverse ++ rev
  | [], _, _ => rfl
  | ⟨a, i⟩ :: tw, l, rev => by
      rw [List.foldl_cons, selStep, foldl_selStep tw]
      simp [LiftedLetters.selWord]

omit [Fintype H] in
/-- Folding the selection step over `tw` lengthens the selected word by `|tw|`. -/
theorem length_foldl_selStep : ∀ (tw : TSel readers) (st : H × SelWord R),
    (tw.foldl (selStep T readers hreaders) st).2.length = st.2.length + tw.length
  | [], _ => rfl
  | x :: tw, st => by
      rw [List.foldl_cons, length_foldl_selStep tw]
      simp [selStep]
      omega

/-- **One letter of the typed selected word as a program.** -/
def selStepProgram : Program ((H × SelWord R) × (Σ a : Fin R₀.letters, Fin (readers a))) (H × SelWord R)
    (prodBitEncoding (prodBitEncoding (liftBits H) (listBitEncoding (slotBits (R := R)))) (tslotBits readers))
    (prodBitEncoding (liftBits H) (listBitEncoding (slotBits (R := R)))) :=
  let E := liftBits H
  let SW := listBitEncoding (slotBits (R := R))
  let TS := tslotBits readers
  let X := prodBitEncoding (prodBitEncoding E SW) TS
  let lProgram : Program _ H X E := (projectFirst E SW).comp (projectFirst _ _)
  let wP : Program _ (SelWord R) X SW := (projectSecond E SW).comp (projectFirst _ _)
  let xP : Program _ (Σ a : Fin R₀.letters, Fin (readers a)) X TS := projectSecond _ _
  ((ofFiniteDomain (prodBitEncoding E TS) E fun p : H × (Σ a : Fin R₀.letters, Fin (readers a)) =>
      T.σ p.2.1 * p.1).comp (lProgram.fanout xP)).fanout
    (consP ((ofFiniteDomain (prodBitEncoding E TS) (slotBits (R := R))
      fun p : H × (Σ a : Fin R₀.letters, Fin (readers a)) =>
        (⟨T.lo p.1 p.2.1, finCongr (hreaders p.1 p.2.1).symm p.2.2⟩ : Σ b : Fin R.letters, Fin (R.readerCount b))).comp
      (lProgram.fanout xP)) wP)

/-- The selection step program computes one step. -/
theorem selStepProgram_run (st : H × SelWord R) (x : Σ a : Fin R₀.letters, Fin (readers a)) :
    (selStepProgram T readers hreaders).run (st, x) = selStep T readers hreaders st x := by
  simp [selStepProgram, selStep]

/-- Folding the selection step program computes the fold. -/
theorem selStepProgram_foldl : ∀ (tw : TSel readers) (st : H × SelWord R),
    tw.foldl (fun s x => (selStepProgram T readers hreaders).run (s, x)) st = tw.foldl (selStep T readers hreaders) st
  | [], _ => rfl
  | x :: tw, st => by
      rw [List.foldl_cons, List.foldl_cons, selStepProgram_run, selStepProgram_foldl tw]

/-- The intermediate states of the selection fold are bounded. -/
theorem sel_prefixBound :
    TM2ThreadedListFold.IntermediateStateSizeBound
      (prodBitEncoding (liftBits H) (listBitEncoding (slotBits (R := R)))) (tslotBits readers)
      (selStepProgram T readers hreaders).run (monomialMajorant (selConstant R H) 1) := by
  intro init entries consumed remaining hsplit
  obtain ⟨l, w⟩ := init
  have run : TM2ThreadedListFold.stateAfter (selStepProgram T readers hreaders).run (l, w) consumed =
      consumed.foldl (selStep T readers hreaders) (l, w) := by
    simp only [TM2ThreadedListFold.stateAfter, selStepProgram_foldl]
  rw [run]
  have h2 := length_foldl_selStep T readers hreaders consumed (l, w)
  generalize consumed.foldl (selStep T readers hreaders) (l, w) = fin at h2 ⊢
  obtain ⟨l', w'⟩ := fin
  simp only at h2
  have hB : ∀ r : (Σ a : Fin R.letters, Fin (R.readerCount a)), (slotBits (R := R)).size r ≤
      slotBitBound R := fun r => finiteTypeBitEncoding_size_le_uniform _ r
  have s1 := listBitEncoding_size_le (slotBits (R := R)) w' (slotBitBound R) (fun r _ => hB r)
  have sl := liftBits_size_le l'
  have l1 := length_le_listBitEncodingSize (slotBits (R := R)) w
  have l3 := length_le_listBitEncodingSize (tslotBits readers) entries
  have l4 : consumed.length ≤ entries.length := by rw [hsplit]; simp
  have e1 : (prodBitEncoding (liftBits H) (listBitEncoding (slotBits (R := R)))).size (l', w') =
      2 * (liftBits H).size l' + 1 + (listBitEncoding (slotBits (R := R))).size w' := by
    simp only [prodBitEncoding_size]
  have e0 : (TM2ThreadedListFold.inputEncoding (prodBitEncoding (liftBits H) (listBitEncoding (slotBits (R := R))))
      (tslotBits readers)).size ((l, w), entries) =
      2 * (2 * (liftBits H).size l + 1 + (listBitEncoding (slotBits (R := R))).size w) + 1 +
        (listBitEncoding (tslotBits readers)).size entries := by
    simp only [TM2ThreadedListFold.inputEncoding, prodBitEncoding_size]
  rw [e1, e0, monomialMajorant_eval, pow_one]
  unfold selConstant
  generalize liftBitBound H = B at *
  generalize slotBitBound R = S at *
  generalize (liftBits H).size l = sl0 at *
  generalize (liftBits H).size l' = sl1 at *
  generalize (listBitEncoding (slotBits (R := R))).size w = sw at *
  generalize (listBitEncoding (tslotBits readers)).size entries = se at *
  generalize (listBitEncoding (slotBits (R := R))).size w' = sw' at *
  have k1 : w'.length * (S + 1) ≤ (sw + se) * (S + 1) := Nat.mul_le_mul_right _ (by omega)
  nlinarith

/-- **The typed selected word as a fold** over the selected letters. -/
def selFoldProgram : Program ((H × SelWord R) × List (Σ a : Fin R₀.letters, Fin (readers a))) (H × SelWord R)
    (TM2ThreadedListFold.inputEncoding (prodBitEncoding (liftBits H) (listBitEncoding (slotBits (R := R))))
      (tslotBits readers)) (prodBitEncoding (liftBits H) (listBitEncoding (slotBits (R := R)))) :=
  threadedListFold _ _ (selStepProgram T readers hreaders) (selConstant R H) 1 (sel_prefixBound T readers hreaders)

/-- **The selected word of the typed datum of a selected word at a left lift as a program.** -/
def typedSelProgram : Program (H × TSel readers) (SelWord R)
    (prodBitEncoding (liftBits H) (listBitEncoding (tslotBits readers))) (listBitEncoding (slotBits (R := R))) :=
  (reverseFramedList (slotBits (R := R))).comp ((projectSecond (liftBits H) (listBitEncoding (slotBits (R := R)))).comp
    ((selFoldProgram T readers hreaders).comp
      ((((projectFirst (liftBits H) (listBitEncoding (tslotBits readers))).fanout
        (constant _ (listBitEncoding (slotBits (R := R))) []))).fanout (projectSecond _ _))))

/-- The typed selection program computes the selected word. -/
theorem typedSelProgram_run (l : H) (tw : TSel readers) :
    (typedSelProgram T readers hreaders).run (l, tw) = T.selWord readers hreaders tw l := by
  simp only [typedSelProgram, selFoldProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    constant_run, threadedListFold_run, TM2ThreadedListFold.foldWords, selStepProgram_foldl, reverseFramedList_run]
  rw [foldl_selStep, List.append_nil, List.reverse_reverse]

end Sel

end SymPlGH.Evaluation.Odd.Record.EvenProg
