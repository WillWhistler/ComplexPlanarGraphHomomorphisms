module

public import SymPlGH.Even.Direct.Route.RouteDomainProgram
public import SymPlGH.Even.Direct.Lifted.LiftedElimReads

/-!
# The right lifts of the variables of the text as a program

Section 14, read in the labelled frame of Lemma 13.25 (a composite keeps the right
type; in a tensor product the first arm is read at the right type moved past the output word of the second arm).

The right lift at which a variable of a compressed expression is read from the right lift `ρ` of the expression
(`varLiftsL`) is `r * ρ`, where `r` is the product of the inverse permutations of the output words of the second arms
of the tensor products around the variable (`CExpr.rightLifts`, `varLiftsL_eq_rightLifts`). The list is read off the
tokens of the expression by one pass of a stack (`rightLiftStep`, `foldl_rightLiftStep_tokens`), so it is computed by a
program from the tokens and the word program (`rightLiftsProgram`, `rightLiftsProgram_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct.CompileProg (NB BB PB ifProgram ifProgram_run)
open PlanarCounting.Statement (ExactFieldPresentation)

section Lifts

variable {L : ExactFieldPresentation} {R R' : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters R' R.letters H) (X : CompressedExpansion R.signature) (ws : WordProgram)

/-- **The right lifts of the variables of a compressed expression** from the right lift `1`: every variable of a
node at `1`; the variables of the first arm of a tensor product moved past the output word of the second arm. -/
def CExpr.rightLifts : CExpr R.signature → List H
  | .occ _ => [1]
  | .read _ => [1]
  | .select ls => ls.map fun _ => 1
  | .comp f g => CExpr.rightLifts f ++ CExpr.rightLifts g
  | .tensor f g => (CExpr.rightLifts f).map (· * (wordPerm T.σ (outLettersC X ws g))⁻¹) ++ CExpr.rightLifts g
  | _ => []

/-- **One token of the stack reading of the right lifts**: a node pushes the permutation of its output word with the
right lifts `1` of its variables; a letter of a selection extends the selection on top; a composite joins the lifts of
its two arms, and a tensor product moves the lifts of its first arm past the output of its second. -/
def rightLiftStep (st : List (H × List H)) (tp : CToken × H) : List (H × List H) :=
  if tp.1.1 = 8 then ((st[0]?.getD (1, [])).1, (st[1]?.getD (1, [])).2 ++ (st[0]?.getD (1, [])).2) :: st.drop 2
  else if tp.1.1 = 9 then
    ((st[0]?.getD (1, [])).1 * (st[1]?.getD (1, [])).1,
      (st[1]?.getD (1, [])).2.map (· * (st[0]?.getD (1, [])).1⁻¹) ++ (st[0]?.getD (1, [])).2) :: st.drop 2
  else if tp.1.1 = 7 then (tp.2 * (st[0]?.getD (1, [])).1, (st[0]?.getD (1, [])).2 ++ [1]) :: st.drop 1
  else if tp.1.1 = 0 then (tp.2, [1]) :: st
  else if tp.1.1 = 1 then (tp.2, [1]) :: st
  else if tp.1.1 = 6 then (1, []) :: st
  else (tp.2, []) :: st

/-- The letters of a selection extend the selection on top of the stack. -/
theorem foldl_rightLiftStep_letters (rest : List (CToken × H)) (st : List (H × List H)) :
    ∀ (ls' ls : List (Fin R.letters)),
      ((ls'.map fun a => (CExpr.letterTok a, tokenPerm T X ws (CExpr.letterTok a))) ++ rest).foldl rightLiftStep
          ((wordPerm T.σ ls, ls.map fun _ => (1 : H)) :: st) =
        rest.foldl rightLiftStep ((wordPerm T.σ (ls ++ ls'), (ls ++ ls').map fun _ => (1 : H)) :: st)
  | [], ls => by simp
  | b :: ls', ls => by
      rw [List.map_cons, List.cons_append, List.foldl_cons]
      have hb : tokenPerm T X ws (CExpr.letterTok b) = T.σ b := by
        simp [tokenPerm, tokenLetter, b.isLt]
      have hstep : rightLiftStep ((wordPerm T.σ ls, ls.map fun _ => (1 : H)) :: st)
          (CExpr.letterTok b, tokenPerm T X ws (CExpr.letterTok b)) =
          (wordPerm T.σ (ls ++ [b]), (ls ++ [b]).map fun _ => (1 : H)) :: st := by
        rw [hb, wordPerm_append]
        simp [rightLiftStep]
      rw [hstep, foldl_rightLiftStep_letters rest st ls' (ls ++ [b])]
      simp

/-- **The stack reading of the tokens of a compressed expression pushes the permutation of its output letters with
the right lifts of its variables.** -/
theorem foldl_rightLiftStep_tokens : ∀ (c : CExpr R.signature) (rest : List (CToken × H)) (st : List (H × List H)),
    ((c.tokens.map fun t => (t, tokenPerm T X ws t)) ++ rest).foldl rightLiftStep st =
      rest.foldl rightLiftStep ((wordPerm T.σ (outLettersC X ws c), CExpr.rightLifts T X ws c) :: st)
  | .occ k, rest, st => by
      simp [CExpr.tokens, rightLiftStep, tokenPerm, k.isLt, outLettersC, CExpr.rightLifts]
  | .read a, rest, st => by
      simp [CExpr.tokens, rightLiftStep, tokenPerm, tokenLetter, a.isLt, outLettersC, CExpr.rightLifts]
  | .table l s t, rest, st => by
      simp [CExpr.tokens, rightLiftStep, tokenPerm, outLettersC, CExpr.rightLifts, portWordPerm]
  | .identity w, rest, st => by
      simp [CExpr.tokens, rightLiftStep, tokenPerm, outLettersC, CExpr.rightLifts, portWordPerm]
  | .cup w, rest, st => by
      simp [CExpr.tokens, rightLiftStep, tokenPerm, outLettersC, CExpr.rightLifts, portWordPerm, dualPortPerm,
        wordPerm_append]
  | .cap w, rest, st => by
      simp [CExpr.tokens, rightLiftStep, tokenPerm, outLettersC, CExpr.rightLifts]
  | .select ls, rest, st => by
      simp only [CExpr.tokens, List.map_cons, List.cons_append, List.foldl_cons]
      have h6 : rightLiftStep st ((6, 0, (0, false), (0, false)), tokenPerm T X ws (6, 0, (0, false), (0, false))) =
          (wordPerm T.σ ([] : List (Fin R.letters)), ([] : List (Fin R.letters)).map fun _ => (1 : H)) :: st := by
        simp [rightLiftStep]
      rw [h6, List.map_map]
      have := foldl_rightLiftStep_letters T X ws rest st ls []
      simpa [Function.comp_def, outLettersC, CExpr.rightLifts] using this
  | .comp f g, rest, st => by
      simp only [CExpr.tokens, List.map_append, List.append_assoc]
      rw [foldl_rightLiftStep_tokens f, foldl_rightLiftStep_tokens g]
      simp [rightLiftStep, outLettersC, CExpr.rightLifts]
  | .tensor f g, rest, st => by
      simp only [CExpr.tokens, List.map_append, List.append_assoc]
      rw [foldl_rightLiftStep_tokens f, foldl_rightLiftStep_tokens g]
      simp [rightLiftStep, outLettersC, CExpr.rightLifts, wordPerm_append]

end Lifts

section Programs

variable {L : ExactFieldPresentation} {R R' : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters R' R.letters H) (X : CompressedExpansion R.signature)
  (letterP : Program (ℕ × Bool) ℕ PB NB) (letter_run : ∀ x, letterP.run x = (X.letterOf x).val)

/-- The encoding of the right lifts of the variables of a node. -/
abbrev rightListBits (H : Type) [Fintype H] : BitEncoding (List H) := listBitEncoding (liftBits H)

/-- The encoding of an entry of the stack: the permutation of the output word and the right lifts. -/
abbrev rightEntryBits (H : Type) [Fintype H] : BitEncoding (H × List H) :=
  prodBitEncoding (liftBits H) (rightListBits H)

/-- The encoding of the stack of the right lifts. -/
abbrev rightStackBits (H : Type) [Fintype H] : BitEncoding (List (H × List H)) := listBitEncoding (rightEntryBits H)

/-- **One token of the stack reading of the right lifts** as a program, input `(stack, (token, permutation))`. -/
def rightLiftStepProgram : Program (List (H × List H) × (CToken × H)) (List (H × List H))
    (prodBitEncoding (rightStackBits H) (tokenLiftBits H)) (rightStackBits H) :=
  let E := liftBits H
  let O := rightListBits H
  let SB := rightStackBits H
  let I := prodBitEncoding SB (tokenLiftBits H)
  let st : Program _ (List (H × List H)) I SB := projectFirst _ _
  let tp : Program _ (CToken × H) I (tokenLiftBits H) := projectSecond SB (tokenLiftBits H)
  let tok : Program _ CToken I ctokenBits := (projectFirst ctokenBits E).comp tp
  let π : Program _ H I E := (projectSecond ctokenBits E).comp tp
  let rest := prodBitEncoding NB (prodBitEncoding PB PB)
  let tag : Program _ ℕ I NB := (projectFirst NB rest).comp tok
  let isTag (t : ℕ) : Program _ Bool I BB := equal.comp (tag.fanout (constant I NB t))
  let entryAt (k : ℕ) : Program _ (H × List H) I (rightEntryBits H) :=
    (selectFramedListGetD (rightEntryBits H) (1, [])).comp ((constant I NB k).fanout st)
  let e1 (k : ℕ) : Program _ H I E := (projectFirst E O).comp (entryAt k)
  let e2 (k : ℕ) : Program _ (List H) I O := (projectSecond E O).comp (entryAt k)
  let drop (k : ℕ) : Program _ (List (H × List H)) I SB :=
    (dropVariableFramedList (rightEntryBits H)).comp ((constant I NB k).fanout st)
  let mapR (l : Program _ (List H) I O) (h : Program _ H I E) : Program _ (List H) I O :=
    (mapFramedList mulHProgram).comp ((attachRetainedToFramedList E E).comp (l.fanout h))
  let app (l l' : Program _ (List H) I O) : Program _ (List H) I O := (appendFramedList E).comp (l.fanout l')
  let push (h : Program _ H I E) (l : Program _ (List H) I O) (s : Program _ (List (H × List H)) I SB) :
      Program _ (List (H × List H)) I SB :=
    (consFramedList (rightEntryBits H)).comp ((h.fanout l).fanout s)
  let one : Program _ H I E := constant I E 1
  let one1 : Program _ (List H) I O := constant I O [1]
  let nil : Program _ (List H) I O := constant I O []
  let compR := push (e1 0) (app (e2 1) (e2 0)) (drop 2)
  let tens_r := push (mulHProgram.comp ((e1 0).fanout (e1 1))) (app (mapR (e2 1) (invHProgram.comp (e1 0))) (e2 0))
    (drop 2)
  let letterR := push (mulHProgram.comp (π.fanout (e1 0))) (app (e2 0) one1) (drop 1)
  ifProgram (isTag 8) compR (ifProgram (isTag 9) tens_r (ifProgram (isTag 7) letterR (ifProgram (isTag 0) (push π one1 st)
    (ifProgram (isTag 1) (push π one1 st) (ifProgram (isTag 6) (push one nil st) (push π nil st))))))

/-- Running the program `rightLiftStepProgram (H := H)` on `(st, tp)` returns `rightLiftStep st tp`. -/
theorem rightLiftStepProgram_run (st : List (H × List H)) (tp : CToken × H) :
    (rightLiftStepProgram (H := H)).run (st, tp) = rightLiftStep st tp := by
  obtain ⟨⟨tag, num, q1, q2⟩, π⟩ := tp
  simp only [rightLiftStepProgram, ifProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, equal_run, constant_run, selectFramedListGetD_run, dropVariableFramedList_run,
    mapFramedList_run, attachRetainedToFramedList_run, appendFramedList_run, consFramedList_run,
    mulHProgram_run, invHProgram_run, List.map_map, rightLiftStep]
  by_cases h8 : tag = 8
  · subst h8; simp
  · by_cases h9 : tag = 9
    · subst h9
      simp [Function.comp_def]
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

/-- The number of entries and right lifts of a stack. -/
def rightStackCount (st : List (H × List H)) : ℕ := st.length + (st.map fun e => e.2.length).sum

omit [Group H] [Fintype H] in
/-- The stack count of a stack headed by `e` adds one and the length of `e`. -/
theorem rightStackCount_cons (e : H × List H) (st : List (H × List H)) :
    rightStackCount (e :: st) = 1 + e.2.length + rightStackCount st := by
  simp [rightStackCount]
  omega

omit [Fintype H] in
/-- **One token adds at most two entries or right lifts to the stack.** -/
theorem rightStackCount_rightLiftStep (st : List (H × List H)) (tp : CToken × H) :
    rightStackCount (rightLiftStep st tp) ≤ rightStackCount st + 2 := by
  unfold rightLiftStep
  split_ifs
  · rcases st with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · simp [rightStackCount]
    · simp [rightStackCount]
    · simp [rightStackCount]; omega
  · rcases st with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · simp [rightStackCount]
    · simp [rightStackCount]
    · simp [rightStackCount]; omega
  · rcases st with _ | ⟨a, rest⟩
    · simp [rightStackCount]
    · simp [rightStackCount]; omega
  · simp only [rightStackCount_cons, List.length_cons, List.length_nil]; omega
  · simp only [rightStackCount_cons, List.length_cons, List.length_nil]; omega
  · simp only [rightStackCount_cons, List.length_nil]; omega
  · simp only [rightStackCount_cons, List.length_nil]; omega

omit [Fintype H] in
/-- Folding the right lift step increases the stack count by at most two per token. -/
theorem rightStackCount_foldl (st : List (H × List H)) :
    ∀ consumed : List (CToken × H),
      rightStackCount (consumed.foldl rightLiftStep st) ≤ rightStackCount st + 2 * consumed.length
  | [] => by simp
  | tp :: consumed => by
      rw [List.foldl_cons]
      have h1 := rightStackCount_foldl (rightLiftStep st tp) consumed
      have h2 := rightStackCount_rightLiftStep st tp
      simp only [List.length_cons]
      omega

omit [Group H] [Fintype H] in
/-- Summing `A + B * length` over the entries of a stack gives `A` times the number of entries plus
    `B` times the summed entry lengths. -/
theorem rightStackCount_sum (A B : ℕ) : ∀ st : List (H × List H),
    (st.map fun e => A + B * e.2.length).sum = A * st.length + B * (st.map fun e => e.2.length).sum
  | [] => by simp
  | a :: st => by
      simp only [List.map_cons, List.sum_cons, List.length_cons, rightStackCount_sum A B st]
      ring

/-- The constant of the bits of an entry of the stack per entry and right lift. -/
abbrev rightStackConstant (H : Type) [Fintype H] : ℕ := 2 * liftBitBound H + 4 + 2 * (liftBitBound H + 1)

omit [Group H] in
/-- **A stack has at most a constant number of bits per entry and right lift.** -/
theorem rightStackBits_size_le (st : List (H × List H)) :
    (rightStackBits H).size st ≤ 2 * (rightStackConstant H * rightStackCount st + 1) := by
  have hf : ∀ e : H × List H, (rightEntryBits H).size e ≤
      2 * liftBitBound H + 3 + 2 * (liftBitBound H + 1) * e.2.length := by
    intro e
    have e1 : (rightEntryBits H).size e = 2 * (liftBits H).size e.1 + 1 + (rightListBits H).size e.2 :=
      prodBitEncoding_size _ _ _
    have h1 := liftBits_size_le e.1
    have h2 := listBitEncoding_size_le (liftBits H) e.2 (liftBitBound H) (fun x _ => liftBits_size_le x)
    have h3 : (rightListBits H).size e.2 = (listBitEncoding (liftBits H)).size e.2 := rfl
    nlinarith
  have h : (rightStackBits H).size st ≤ 2 * ((st.map fun e => 2 * liftBitBound H + 3 +
      2 * (liftBitBound H + 1) * e.2.length).sum + st.length + 1) :=
    CompileProg.listSize_le_sum (rightEntryBits H)
      (fun e => 2 * liftBitBound H + 3 + 2 * (liftBitBound H + 1) * e.2.length) hf st
  rw [rightStackCount_sum] at h
  have hc : rightStackCount st = st.length + (st.map fun e => e.2.length).sum := rfl
  rw [hc]
  unfold rightStackConstant
  generalize liftBitBound H = B at h ⊢
  generalize st.length = n at h ⊢
  generalize (st.map fun e => e.2.length).sum = m at h ⊢
  have k1 : (2 * B + 3) * n + n ≤ (2 * B + 4 + 2 * (B + 1)) * n := by nlinarith
  have k2 : 2 * (B + 1) * m ≤ (2 * B + 4 + 2 * (B + 1)) * m := by nlinarith
  have k3 : (2 * B + 4 + 2 * (B + 1)) * (n + m) = (2 * B + 4 + 2 * (B + 1)) * n + (2 * B + 4 + 2 * (B + 1)) * m :=
    by ring
  omega

omit [Group H] in
/-- The stack count is at most the bit size of the stack. -/
theorem rightStackCount_le_size (st : List (H × List H)) : rightStackCount st ≤ (rightStackBits H).size st := by
  have h : (st.map fun e => e.2.length).sum + st.length ≤ (rightStackBits H).size st :=
    CompileProg.sum_le_listSize (rightEntryBits H) (fun e => e.2.length) (by
    intro e
    have e1 : (rightEntryBits H).size e = 2 * (liftBits H).size e.1 + 1 + (rightListBits H).size e.2 :=
      prodBitEncoding_size _ _ _
    have h2 : e.2.length ≤ (rightListBits H).size e.2 := length_le_listBitEncodingSize (liftBits H) e.2
    omega) st
  unfold rightStackCount
  omega

/-- The constant of the prefix bound of the stack reading of the right lifts. -/
def rightConstant (H : Type) [Fintype H] : ℕ := 4 * rightStackConstant H + 2

/-- The intermediate states of the right lift fold are bounded by a monomial in the input size. -/
theorem rightFold_prefixBound :
    TM2ThreadedListFold.IntermediateStateSizeBound (rightStackBits H) (tokenLiftBits H)
      (rightLiftStepProgram (H := H)).run (monomialMajorant (rightConstant H) 1) := by
  intro st entries consumed remaining hsplit
  have hin : (TM2ThreadedListFold.inputEncoding (rightStackBits H) (tokenLiftBits H)).size (st, entries) =
      2 * (rightStackBits H).size st + 1 + (listBitEncoding (tokenLiftBits H)).size entries :=
    prodBitEncoding_size _ _ _
  generalize (TM2ThreadedListFold.inputEncoding (rightStackBits H) (tokenLiftBits H)).size (st, entries) = n
    at hin ⊢
  have run : TM2ThreadedListFold.stateAfter (rightLiftStepProgram (H := H)).run st consumed =
      consumed.foldl rightLiftStep st := by
    simp only [TM2ThreadedListFold.stateAfter, rightLiftStepProgram_run]
  rw [run]
  have h1 := rightStackBits_size_le (consumed.foldl rightLiftStep st)
  have h2 := rightStackCount_foldl st consumed
  have h3 := rightStackCount_le_size st
  have l2 : entries.length ≤ (listBitEncoding (tokenLiftBits H)).size entries :=
    length_le_listBitEncodingSize (tokenLiftBits H) entries
  have l3 : consumed.length ≤ entries.length := by rw [hsplit]; simp
  have hc : rightStackCount (consumed.foldl rightLiftStep st) ≤ 2 * n := by omega
  have k : rightStackConstant H * rightStackCount (consumed.foldl rightLiftStep st) ≤
      rightStackConstant H * (2 * n) := Nat.mul_le_mul (le_refl _) hc
  rw [monomialMajorant_eval, pow_one]
  unfold rightConstant
  nlinarith

/-- **The stack reading of the right lifts of the tokens**, by one pass. -/
def rightFoldProgram : Program (List (H × List H) × List (CToken × H)) (List (H × List H))
    (TM2ThreadedListFold.inputEncoding (rightStackBits H) (tokenLiftBits H)) (rightStackBits H) :=
  threadedListFold (rightStackBits H) (tokenLiftBits H) (rightLiftStepProgram (H := H)) (rightConstant H) 1
    rightFold_prefixBound

/-- Running the program `rightFoldProgram (H := H)` on `(st, es)` returns `es.foldl rightLiftStep
st`. -/
theorem rightFoldProgram_run (st : List (H × List H)) (es : List (CToken × H)) :
    (rightFoldProgram (H := H)).run (st, es) = es.foldl rightLiftStep st := by
  simp only [rightFoldProgram, threadedListFold_run, TM2ThreadedListFold.foldWords]
  simp only [rightLiftStepProgram_run]

/-- **The right lifts of the variables of the text**, from the tokens of the compressed expression and its word
program: the right lifts on top of the stack after one pass over the tokens. -/
def rightLiftsProgram : Program (List CToken × WordProgram) (List H)
    (prodBitEncoding (listBitEncoding ctokenBits) (listBitEncoding wordNodeBits)) (rightListBits H) :=
  let I := prodBitEncoding (listBitEncoding ctokenBits) (listBitEncoding wordNodeBits)
  let toks : Program _ (List CToken) I (listBitEncoding ctokenBits) := projectFirst _ _
  let ws : Program _ WordProgram I (listBitEncoding wordNodeBits) := projectSecond _ _
  let table := (wordPermTableProgram T X letterP letter_run).comp ws
  let annotated : Program _ (List (CToken × H)) I (listBitEncoding (tokenLiftBits H)) :=
    (mapFramedList (tokenEntryProgram T)).comp ((attachRetainedToFramedList ctokenBits (liftTableBits H)).comp
      (toks.fanout table))
  let stack := (rightFoldProgram (H := H)).comp ((constant I (rightStackBits H) []).fanout annotated)
  let top := (selectFramedListGetD (rightEntryBits H) (1, [])).comp ((constant I NB 0).fanout stack)
  (projectSecond (liftBits H) (rightListBits H)).comp top

/-- **The program lists the right lifts of the variables.** -/
theorem rightLiftsProgram_run (c : CExpr R.signature) (ws : WordProgram) :
    (rightLiftsProgram T X letterP letter_run).run (c.tokens, ws) = CExpr.rightLifts T X ws c := by
  have ha : (c.tokens.map fun t => (tokenEntryProgram T).run (t, wordPermTable T X ws)) =
      c.tokens.map fun t => (t, tokenPerm T X ws t) := by
    refine List.map_congr_left fun t _ => ?_
    simp only [tokenEntryProgram, Program.fanout_run, projectFirst_run, tokenPermProgram_run, tokenPermOf_table]
  have h := foldl_rightLiftStep_tokens T X ws c [] []
  rw [List.append_nil] at h
  simp only [rightLiftsProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    constant_run, wordPermTableProgram_run, attachRetainedToFramedList_run, mapFramedList_run, List.map_map,
    Function.comp_def, ha, rightFoldProgram_run, selectFramedListGetD_run]
  rw [h]
  rfl

end Programs

end SymPlGH.Record.Direct
