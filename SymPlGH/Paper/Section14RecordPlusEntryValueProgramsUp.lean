module

public import SymPlGH.Paper.Section14RecordPlusEntryValueProgramsRegions
public import SymPlGH.Even.Direct.LabelledTextLiftsProgram

/-!
# The data of the nodes of an expression from its tokens, bottom up (Section 14.10, Lemma 14.47; Lemma 14.37)

Every node `c` of an expression whose variables start at `v` has its **summary** (`smOf`): the permutations of its
input and output words and its top label as a function of the right lift (the lift group is finite, so the summary
lies in a finite type). The summary of a composite and of a tensor product is a function of the summaries of its arms
(`smOf_comp`, `smOf_tensor`), that of a leaf is read off its token, the table of the permutations of the words and the
text tuple (`leafSm`).

One pass over the postfix tokens with a stack of summaries (`buStep`) lists, token by token, a record: the token, the
number of its leaf, and at a composite or a tensor product the summaries of its two arms with the number of composites
of the first (`brecs`, `foldl_buStep`). The counters are kept below the number `n` of tokens, so every step of the pass
grows its state by a bounded amount.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.NativeOwner (WordNode)

section Up

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H] [DecidableEq H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram) {d : ℕ}
  (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms)

variable (RT H) in
/-- **A summary of a node**: the permutations of its input and output words and its top label at every right lift. -/
abbrev Sm := (H × H) × (H → RT.Perms)

variable (RT H) in
/-- The summary of no node. -/
def smDflt : Sm RT H := ((1, 1), fun _ => 1)

/-- **The summary of a node** whose variables start at `v`. -/
def smOf (y : List (Fin d)) (v : ℕ) (c : CExpr R₀.signature) : Sm RT H :=
  ((inPC T X ws c, outPC T X ws c), fun ρ => topCL code act (inPC T X ws) (outPC T X ws) c ((y.drop v).take (nVars c)) ρ)

/-- The summary of a composite from those of its arms. -/
def smCombC (f g : Sm RT H) : Sm RT H :=
  ((f.1.1, g.1.2), fun ρ => g.2 ρ * act (permTwist f.1.2 g.1.2 ρ) (f.2 ρ))

/-- The summary of a tensor product from those of its arms. -/
def smCombT (f g : Sm RT H) : Sm RT H :=
  ((g.1.1 * f.1.1, g.1.2 * f.1.2), fun ρ => f.2 (permLift g.1.2 ρ) * act (permTwist f.1.1 f.1.2 (permLift g.1.2 ρ)) (g.2 ρ))

/-- The summary of a selection after one more letter, of permutation `a`. -/
def updL (a : H) (s : Sm RT H) : Sm RT H := ((a * s.1.1, a * s.1.2), s.2)

theorem nVars_comp {n : ℕ} {S : CouponSignature n} (f g : CExpr S) : nVars (.comp f g) = nVars f + nVars g := by
  simp [nVars, CExpr.varKinds]

theorem nVars_tensor {n : ℕ} {S : CouponSignature n} (f g : CExpr S) : nVars (.tensor f g) = nVars f + nVars g := by
  simp [nVars, CExpr.varKinds]

theorem slice_take (y : List (Fin d)) (v a b : ℕ) : ((y.drop v).take (a + b)).take a = (y.drop v).take a := by
  rw [List.take_take]; congr 1; omega

theorem slice_drop (y : List (Fin d)) (v a b : ℕ) :
    ((y.drop v).take (a + b)).drop a = (y.drop (v + a)).take b := by
  rw [List.drop_take, List.drop_drop]; congr 1; omega

theorem smOf_comp (y : List (Fin d)) (v : ℕ) (f g : CExpr R₀.signature) :
    smOf T X ws code act y v (.comp f g) = smCombC act (smOf T X ws code act y v f) (smOf T X ws code act y (v + nVars f) g) := by
  simp only [smOf, smCombC, nVars_comp, topCL, slice_take, slice_drop]
  rfl

theorem smOf_tensor (y : List (Fin d)) (v : ℕ) (f g : CExpr R₀.signature) :
    smOf T X ws code act y v (.tensor f g) =
      smCombT act (smOf T X ws code act y v f) (smOf T X ws code act y (v + nVars f) g) := by
  simp only [smOf, smCombT, nVars_tensor, topCL, slice_take, slice_drop]
  simp only [inPC, outPC, inLettersC, outLettersC, wordPerm_append]

theorem smOf_select_nil (y : List (Fin d)) (v : ℕ) : smOf T X ws code act y v (.select []) = smDflt RT H := by
  simp [smOf, smDflt, inPC, outPC, inLettersC, outLettersC, topCL]

theorem smOf_select_snoc (y : List (Fin d)) (v : ℕ) (ls : List (Fin R₀.letters)) (a : Fin R₀.letters) :
    smOf T X ws code act y v (.select (ls ++ [a])) = updL (T.σ a) (smOf T X ws code act y v (.select ls)) := by
  simp [smOf, updL, inPC, outPC, inLettersC, outLettersC, topCL, wordPerm_append]

/-! ## The summaries of the leaves -/

/-- The permutation of a port read off the table of the permutations of the words. -/
def tokPair (tab : List (H × H)) (q : ℕ × Bool) : H :=
  if q.2 then (tab.getD q.1 (1, 1)).2 else (tab.getD q.1 (1, 1)).1

/-- The permutation of the input of a coupon, from its number. -/
def cInPerm (k : ℕ) : H := (List.ofFn fun k : Fin R₀.signature.coupons => wordPerm T.σ (R₀.signature.input k)).getD k 1

/-- The permutation of the output of a coupon, from its number. -/
def cOutPerm (k : ℕ) : H := (List.ofFn fun k : Fin R₀.signature.coupons => wordPerm T.σ (R₀.signature.output k)).getD k 1

/-- The permutation of a letter, from its number. -/
def lPerm (a : ℕ) : H := (List.ofFn T.σ).getD a 1

/-- **The summary of a leaf from its token**, the table of the permutations of the words and the variable `v` of its
first reader. -/
def leafSm (y : List (Fin d)) (tab : List (H × H)) (v : ℕ) (t : CToken) : Sm RT H :=
  if t.1 = 0 then ((cInPerm T t.2.1, cOutPerm T t.2.1), fun _ => ((y[v]?).bind (Expr.decodePerm code)).getD 1)
  else if t.1 = 1 then ((lPerm T t.2.1, lPerm T t.2.1), fun _ => 1)
  else if t.1 = 2 then ((tokPair tab t.2.2.1, tokPair tab t.2.2.2), fun _ => 1)
  else if t.1 = 3 then ((tokPair tab t.2.2.1, tokPair tab t.2.2.1), fun _ => 1)
  else if t.1 = 4 then ((1, tokPair tab (t.2.2.1.1, !t.2.2.1.2) * tokPair tab t.2.2.1), fun _ => 1)
  else if t.1 = 5 then ((tokPair tab t.2.2.1 * tokPair tab (t.2.2.1.1, !t.2.2.1.2), 1), fun _ => 1)
  else smDflt RT H

theorem tokPair_table (q : ℕ × Bool) :
    tokPair (wordPermTable T X ws) q = wordPerm T.σ ((portWordAt ws q).map X.letterOf) := by
  unfold tokPair
  rw [wordPermTable_getD]
  obtain ⟨i, b⟩ := q
  cases b <;> simp [wordPermPair, portWordAt]

theorem tokPair_table_flip (q : ℕ × Bool) :
    tokPair (wordPermTable T X ws) (q.1, !q.2) = wordPerm T.σ ((WordNode.dualWord (portWordAt ws q)).map X.letterOf) := by
  unfold tokPair
  rw [wordPermTable_getD]
  obtain ⟨i, b⟩ := q
  cases b <;> simp [wordPermPair, portWordAt, dualWord_dualWord]

theorem portWordAt_flipU (q : ℕ × Bool) : portWordAt ws (q.1, !q.2) = WordNode.dualWord (portWordAt ws q) := by
  obtain ⟨i, b⟩ := q
  cases b <;> simp [portWordAt, dualWord_dualWord]

theorem getD_ofFn_fin {α : Type} {m : ℕ} (g : Fin m → α) (dflt : α) (k : Fin m) : (List.ofFn g).getD k.val dflt = g k := by
  rw [List.getD_eq_getElem _ _ (by simp)]; simp

/-- **The summary of a leaf is read off its token.** -/
theorem leafSm_tokens (y : List (Fin d)) (v : ℕ) : ∀ (c : CExpr R₀.signature), (∀ f g, c ≠ .comp f g) →
    (∀ f g, c ≠ .tensor f g) → (∀ ls, c ≠ .select ls) →
    leafSm T code (y := y) (wordPermTable T X ws) v (c.tokens.headD (0, 0, (0, false), (0, false))) =
      smOf T X ws code act y v c
  | .occ k, _, _, _ => by
      have hy : ((y.drop v).take 1).head? = y[v]? := by
        rw [List.head?_take]; simp
      simp only [CExpr.tokens, List.headD_cons, leafSm, ite_true, smOf, inPC, outPC, inLettersC, outLettersC,
        cInPerm, cOutPerm, getD_ofFn_fin, topCL, nVars, CExpr.varKinds, List.length_singleton, hy]
  | .read a, _, _, _ => by
      simp [CExpr.tokens, leafSm, smOf, inPC, outPC, inLettersC, outLettersC, lPerm, getD_ofFn_fin, topCL]
  | .table _ s t, _, _, _ => by
      simp [CExpr.tokens, leafSm, smOf, inPC, outPC, inLettersC, outLettersC, topCL, tokPair_table]
  | .identity w, _, _, _ => by
      simp [CExpr.tokens, leafSm, smOf, inPC, outPC, inLettersC, outLettersC, topCL, tokPair_table]
  | .cup w, _, _, _ => by
      simp [CExpr.tokens, leafSm, smOf, inPC, outPC, inLettersC, outLettersC, topCL, tokPair_table,
        wordPerm_append, portWordAt_flipU]
  | .cap w, _, _, _ => by
      simp [CExpr.tokens, leafSm, smOf, inPC, outPC, inLettersC, outLettersC, topCL, tokPair_table,
        wordPerm_append, portWordAt_flipU]
  | .select ls, _, _, h => absurd rfl (h ls)
  | .comp f g, h, _, _ => absurd rfl (h f g)
  | .tensor f g, _, h, _ => absurd rfl (h f g)

/-! ## The pass over the tokens -/

variable (RT H) in
/-- A record of a token: the token, the number of its leaf, and the summaries of the arms of a binary node with the
number of composites of its first arm. -/
abbrev RecT := CToken × ℕ × ((Sm RT H × Sm RT H) × ℕ)

variable (RT H) in
/-- The record of no binary node. -/
def recDflt : (Sm RT H × Sm RT H) × ℕ := ((smDflt RT H, smDflt RT H), 0)

variable (RT H) in
/-- The state of the pass: the stack of summaries with their numbers of composites, the variable and the leaf so far,
and the records so far. -/
abbrev BU := List (Sm RT H × ℕ) × (ℕ × (ℕ × List (RecT RT H)))

/-- The number of variables of a leaf token (a letter of a selection counts one). -/
def tokVars (t : CToken) : ℕ := if t.1 = 0 ∨ t.1 = 1 ∨ t.1 = 7 then 1 else 0

/-- **One step of the pass**, at a token with the text tuple, the table of the permutations of the words and the
number `n` of tokens. -/
def buStep (s : BU RT H) (x : CToken × (List (Fin d) × (List (H × H) × ℕ))) : BU RT H :=
  let t := x.1
  let n := x.2.2.2
  let st := s.1
  let v := s.2.1
  let o := s.2.2.1
  let recs := s.2.2.2
  if t.1 = 7 then
    ((updL (lPerm T t.2.1) (st.getD 0 (smDflt RT H, 0)).1, (st.getD 0 (smDflt RT H, 0)).2) :: st.drop 1,
      (min (v + 1) n, (o, recs ++ [(t, 0, recDflt RT H)])))
  else if t.1 = 8 then
    ((smCombC act (st.getD 1 (smDflt RT H, 0)).1 (st.getD 0 (smDflt RT H, 0)).1,
        min ((st.getD 1 (smDflt RT H, 0)).2 + (st.getD 0 (smDflt RT H, 0)).2 + 1) n) :: st.drop 2,
      (v, (o, recs ++ [(t, 0, (((st.getD 1 (smDflt RT H, 0)).1, (st.getD 0 (smDflt RT H, 0)).1),
        min (st.getD 1 (smDflt RT H, 0)).2 n))])))
  else if t.1 = 9 then
    ((smCombT act (st.getD 1 (smDflt RT H, 0)).1 (st.getD 0 (smDflt RT H, 0)).1,
        min ((st.getD 1 (smDflt RT H, 0)).2 + (st.getD 0 (smDflt RT H, 0)).2) n) :: st.drop 2,
      (v, (o, recs ++ [(t, 0, (((st.getD 1 (smDflt RT H, 0)).1, (st.getD 0 (smDflt RT H, 0)).1),
        min (st.getD 1 (smDflt RT H, 0)).2 n))])))
  else
    ((leafSm T code x.2.1 x.2.2.1 v t, 0) :: st,
      (min (v + tokVars t) n, (min (o + 1) n, recs ++ [(t, min o n, recDflt RT H)])))

/-- **The records of the tokens of a node** whose variables start at `v` and whose leaves start at `o`. -/
def brecs (y : List (Fin d)) : ℕ → ℕ → CExpr R₀.signature → List (RecT RT H)
  | v, o, .comp f g => brecs y v o f ++ brecs y (v + nVars f) (o + leafCount f) g ++
      [(compTok, 0, ((smOf T X ws code act y v f, smOf T X ws code act y (v + nVars f) g), nComps f))]
  | v, o, .tensor f g => brecs y v o f ++ brecs y (v + nVars f) (o + leafCount f) g ++
      [(tensTok, 0, ((smOf T X ws code act y v f, smOf T X ws code act y (v + nVars f) g), nComps f))]
  | _, o, .select ls => ((6, 0, (0, false), (0, false)), o, recDflt RT H) ::
      ls.map fun a => (CExpr.letterTok a, 0, recDflt RT H)
  | _, o, c => [(c.tokens.headD (0, 0, (0, false), (0, false)), o, recDflt RT H)]

theorem leafCount_pos {n : ℕ} {S : CouponSignature n} : ∀ c : CExpr S, 1 ≤ leafCount c
  | .comp f g => by have := leafCount_pos f; simp [leafCount]; omega
  | .tensor f g => by have := leafCount_pos f; simp [leafCount]; omega
  | .occ _ | .read _ | .select _ | .table _ _ _ | .identity _ | .cup _ | .cap _ => by simp [leafCount]

theorem minL {a n : ℕ} (h : a ≤ n) : min a n = a := Nat.min_eq_left h

theorem foldl_buStep_letters (y : List (Fin d)) (n v o : ℕ) (rest : List CToken)
    (st : List (Sm RT H × ℕ)) : ∀ (ls pre : List (Fin R₀.letters)) (recs : List (RecT RT H)),
    v + (pre ++ ls).length ≤ n →
    (ls.map CExpr.letterTok ++ rest).foldl (fun s t => buStep T code act s (t, (y, (wordPermTable T X ws, n))))
      ((smOf T X ws code act y v (.select pre), 0) :: st, (v + pre.length, (o, recs))) =
    rest.foldl (fun s t => buStep T code act s (t, (y, (wordPermTable T X ws, n))))
      ((smOf T X ws code act y v (.select (pre ++ ls)), 0) :: st, (v + (pre ++ ls).length,
        (o, recs ++ ls.map fun a => (CExpr.letterTok a, 0, recDflt RT H))))
  | [], pre, recs, _ => by simp
  | a :: ls, pre, recs, h => by
      simp only [List.map_cons, List.cons_append, List.foldl_cons]
      have hl : (pre ++ a :: ls).length = pre.length + 1 + ls.length := by simp; omega
      have hstep : buStep T code act ((smOf T X ws code act y v (.select pre), 0) :: st, (v + pre.length, (o, recs)))
          (CExpr.letterTok a, (y, (wordPermTable T X ws, n))) =
          ((smOf T X ws code act y v (.select (pre ++ [a])), 0) :: st, (v + (pre ++ [a]).length,
            (o, recs ++ [(CExpr.letterTok a, 0, recDflt RT H)]))) := by
        simp only [buStep, CExpr.letterTok, ite_true, List.getD_cons_zero, List.drop_one, List.tail_cons,
          smOf_select_snoc, lPerm, getD_ofFn_fin]
        rw [minL (show v + pre.length + 1 ≤ n by omega)]
        simp [Nat.add_assoc]
      rw [hstep, List.append_cons pre a ls,
        foldl_buStep_letters y n v o rest st ls (pre ++ [a]) _ (by rw [← List.append_cons]; exact h)]
      simp only [List.append_assoc, List.singleton_append]

/-- **The pass over the tokens of a node** pushes its summary and lists its records. -/
theorem foldl_buStep (y : List (Fin d)) (n : ℕ) : ∀ (c : CExpr R₀.signature) (v o : ℕ) (st : List (Sm RT H × ℕ))
    (recs : List (RecT RT H)) (rest : List CToken),
    v + nVars c ≤ n → o + leafCount c ≤ n → nComps c ≤ n →
    (c.tokens ++ rest).foldl (fun s t => buStep T code act s (t, (y, (wordPermTable T X ws, n)))) (st, (v, (o, recs))) =
      rest.foldl (fun s t => buStep T code act s (t, (y, (wordPermTable T X ws, n))))
        ((smOf T X ws code act y v c, nComps c) :: st,
          (v + nVars c, (o + leafCount c, recs ++ brecs T X ws code act y v o c)))
  | .comp f g, v, o, st, recs, rest, hv, ho, hc => by
      have hf := leafCount_pos f
      have hg := leafCount_pos g
      simp only [nVars_comp, leafCount, nComps] at hv ho hc
      simp only [CExpr.tokens, List.append_assoc]
      rw [foldl_buStep y n f v o st recs _ (by omega) (by omega) (by omega),
        foldl_buStep y n g (v + nVars f) (o + leafCount f) _ _ _ (by omega) (by omega) (by omega)]
      simp only [List.singleton_append, List.foldl_cons]
      congr 1
      simp only [buStep, compTok, show (8 : ℕ) ≠ 7 by decide, ite_false, ite_true, List.getD_cons_zero,
        List.getD_cons_succ, List.drop_succ_cons, List.drop_zero, brecs, smOf_comp, nVars_comp, leafCount, nComps,
        List.append_assoc, show min (nComps f + nComps g + 1) n = nComps f + nComps g + 1 by omega,
        show min (nComps f + (nComps g + 1)) n = nComps f + (nComps g + 1) by omega,
        show min (nComps f) n = nComps f by omega, Nat.add_assoc]
  | .tensor f g, v, o, st, recs, rest, hv, ho, hc => by
      have hf := leafCount_pos f
      have hg := leafCount_pos g
      simp only [nVars_tensor, leafCount, nComps] at hv ho hc
      simp only [CExpr.tokens, List.append_assoc]
      rw [foldl_buStep y n f v o st recs _ (by omega) (by omega) (by omega),
        foldl_buStep y n g (v + nVars f) (o + leafCount f) _ _ _ (by omega) (by omega) (by omega)]
      simp only [List.singleton_append, List.foldl_cons]
      congr 1
      simp only [buStep, tensTok, show (9 : ℕ) ≠ 7 by decide, show (9 : ℕ) ≠ 8 by decide, ite_false, ite_true,
        List.getD_cons_zero, List.getD_cons_succ, List.drop_succ_cons, List.drop_zero, brecs, smOf_tensor,
        nVars_tensor, leafCount, nComps, List.append_assoc, show min (nComps f + nComps g) n = nComps f + nComps g by omega,
        show min (nComps f) n = nComps f by omega, Nat.add_assoc]
  | .select ls, v, o, st, recs, rest, hv, ho, hc => by
      simp only [CExpr.tokens, List.cons_append, List.foldl_cons]
      have hl : nVars (.select ls : CExpr R₀.signature) = ls.length := by simp [nVars, CExpr.varKinds]
      rw [hl] at hv
      have h0 : buStep T code act (st, (v, (o, recs))) ((6, 0, (0, false), (0, false)), (y, (wordPermTable T X ws, n))) =
          ((smOf T X ws code act y v (.select []), 0) :: st, (v + ([] : List (Fin R₀.letters)).length,
            (o + 1, recs ++ [((6, 0, (0, false), (0, false)), o, recDflt RT H)]))) := by
        simp only [buStep, leafSm, smOf_select_nil, tokVars]
        simp only [show (6 : ℕ) ≠ 7 by decide, show (6 : ℕ) ≠ 8 by decide, show (6 : ℕ) ≠ 9 by decide,
          show (6 : ℕ) ≠ 0 by decide, show (6 : ℕ) ≠ 1 by decide, show (6 : ℕ) ≠ 2 by decide,
          show (6 : ℕ) ≠ 3 by decide, show (6 : ℕ) ≠ 4 by decide, show (6 : ℕ) ≠ 5 by decide, ite_false, or_self,
          List.length_nil, Nat.add_zero, leafCount] at ho ⊢
        rw [minL (show v ≤ n by omega), minL (show o + 1 ≤ n by omega), minL (show o ≤ n by omega)]
      rw [h0, foldl_buStep_letters T X ws code act y n v (o + 1) rest st ls [] _ (by simp; omega)]
      simp only [List.nil_append, List.length_nil, Nat.add_zero, hl, leafCount, nComps, brecs, List.append_assoc,
        List.singleton_append]
  | .occ k, v, o, st, recs, rest, hv, ho, hc => by
      simp only [CExpr.tokens, List.singleton_append, List.foldl_cons]
      congr 1
      have hl := leafSm_tokens T X ws code act y v (.occ k) (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)
        (fun _ h => nomatch h)
      simp only [CExpr.tokens, List.headD_cons] at hl
      simp only [leafCount] at ho
      simp only [buStep, show (0 : ℕ) ≠ 7 by decide, show (0 : ℕ) ≠ 8 by decide, show (0 : ℕ) ≠ 9 by decide,
        ite_false, hl, tokVars, true_or, ite_true, nComps, brecs, CExpr.tokens, List.headD_cons, leafCount]
      have hv' : nVars (.occ k : CExpr R₀.signature) = 1 := rfl
      rw [hv'] at hv ⊢
      try simp only [Nat.add_zero]
      first
        | rw [minL (show v + 1 ≤ n by omega), minL (show o + 1 ≤ n by omega), minL (show o ≤ n by omega)]
        | rw [minL (show v ≤ n by omega), minL (show o + 1 ≤ n by omega), minL (show o ≤ n by omega)]
  | .read a, v, o, st, recs, rest, hv, ho, hc => by
      simp only [CExpr.tokens, List.singleton_append, List.foldl_cons]
      congr 1
      have hl := leafSm_tokens T X ws code act y v (.read a) (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)
        (fun _ h => nomatch h)
      simp only [CExpr.tokens, List.headD_cons] at hl
      simp only [leafCount] at ho
      simp only [buStep, show (1 : ℕ) ≠ 7 by decide, show (1 : ℕ) ≠ 8 by decide, show (1 : ℕ) ≠ 9 by decide,
        ite_false, hl, tokVars, true_or, or_true, ite_true, nComps, brecs, CExpr.tokens, List.headD_cons, leafCount]
      have hv' : nVars (.read a : CExpr R₀.signature) = 1 := rfl
      rw [hv'] at hv ⊢
      try simp only [Nat.add_zero]
      first
        | rw [minL (show v + 1 ≤ n by omega), minL (show o + 1 ≤ n by omega), minL (show o ≤ n by omega)]
        | rw [minL (show v ≤ n by omega), minL (show o + 1 ≤ n by omega), minL (show o ≤ n by omega)]
  | .table l s t, v, o, st, recs, rest, hv, ho, hc => by
      simp only [CExpr.tokens, List.singleton_append, List.foldl_cons]
      congr 1
      have hl := leafSm_tokens T X ws code act y v (.table l s t) (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)
        (fun _ h => nomatch h)
      simp only [CExpr.tokens, List.headD_cons] at hl
      simp only [leafCount] at ho
      simp only [buStep, show (2 : ℕ) ≠ 7 by decide, show (2 : ℕ) ≠ 8 by decide, show (2 : ℕ) ≠ 9 by decide,
        ite_false, hl, tokVars, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, or_self, nComps, brecs,
        CExpr.tokens, List.headD_cons, leafCount]
      have hv' : nVars (.table l s t : CExpr R₀.signature) = 0 := rfl
      rw [hv'] at hv ⊢
      try simp only [Nat.add_zero]
      first
        | rw [minL (show v + 1 ≤ n by omega), minL (show o + 1 ≤ n by omega), minL (show o ≤ n by omega)]
        | rw [minL (show v ≤ n by omega), minL (show o + 1 ≤ n by omega), minL (show o ≤ n by omega)]
  | .identity w, v, o, st, recs, rest, hv, ho, hc => by
      simp only [CExpr.tokens, List.singleton_append, List.foldl_cons]
      congr 1
      have hl := leafSm_tokens T X ws code act y v (.identity w) (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)
        (fun _ h => nomatch h)
      simp only [CExpr.tokens, List.headD_cons] at hl
      simp only [leafCount] at ho
      simp only [buStep, show (3 : ℕ) ≠ 7 by decide, show (3 : ℕ) ≠ 8 by decide, show (3 : ℕ) ≠ 9 by decide,
        ite_false, hl, tokVars, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, or_self, nComps, brecs,
        CExpr.tokens, List.headD_cons, leafCount]
      have hv' : nVars (.identity w : CExpr R₀.signature) = 0 := rfl
      rw [hv'] at hv ⊢
      try simp only [Nat.add_zero]
      first
        | rw [minL (show v + 1 ≤ n by omega), minL (show o + 1 ≤ n by omega), minL (show o ≤ n by omega)]
        | rw [minL (show v ≤ n by omega), minL (show o + 1 ≤ n by omega), minL (show o ≤ n by omega)]
  | .cup w, v, o, st, recs, rest, hv, ho, hc => by
      simp only [CExpr.tokens, List.singleton_append, List.foldl_cons]
      congr 1
      have hl := leafSm_tokens T X ws code act y v (.cup w) (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)
        (fun _ h => nomatch h)
      simp only [CExpr.tokens, List.headD_cons] at hl
      simp only [leafCount] at ho
      simp only [buStep, show (4 : ℕ) ≠ 7 by decide, show (4 : ℕ) ≠ 8 by decide, show (4 : ℕ) ≠ 9 by decide,
        ite_false, hl, tokVars, show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 1 by decide, or_self, nComps, brecs,
        CExpr.tokens, List.headD_cons, leafCount]
      have hv' : nVars (.cup w : CExpr R₀.signature) = 0 := rfl
      rw [hv'] at hv ⊢
      try simp only [Nat.add_zero]
      first
        | rw [minL (show v + 1 ≤ n by omega), minL (show o + 1 ≤ n by omega), minL (show o ≤ n by omega)]
        | rw [minL (show v ≤ n by omega), minL (show o + 1 ≤ n by omega), minL (show o ≤ n by omega)]
  | .cap w, v, o, st, recs, rest, hv, ho, hc => by
      simp only [CExpr.tokens, List.singleton_append, List.foldl_cons]
      congr 1
      have hl := leafSm_tokens T X ws code act y v (.cap w) (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)
        (fun _ h => nomatch h)
      simp only [CExpr.tokens, List.headD_cons] at hl
      simp only [leafCount] at ho
      simp only [buStep, show (5 : ℕ) ≠ 7 by decide, show (5 : ℕ) ≠ 8 by decide, show (5 : ℕ) ≠ 9 by decide,
        ite_false, hl, tokVars, show (5 : ℕ) ≠ 0 by decide, show (5 : ℕ) ≠ 1 by decide, or_self, nComps, brecs,
        CExpr.tokens, List.headD_cons, leafCount]
      have hv' : nVars (.cap w : CExpr R₀.signature) = 0 := rfl
      rw [hv'] at hv ⊢
      try simp only [Nat.add_zero]
      first
        | rw [minL (show v + 1 ≤ n by omega), minL (show o + 1 ≤ n by omega), minL (show o ≤ n by omega)]
        | rw [minL (show v ≤ n by omega), minL (show o + 1 ≤ n by omega), minL (show o ≤ n by omega)]

end Up

end SymPlGH.Paper.Section14Record
