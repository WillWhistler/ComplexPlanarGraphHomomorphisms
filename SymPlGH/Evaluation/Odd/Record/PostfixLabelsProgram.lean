module

public import SymPlGH.Evaluation.Odd.Record.PostfixLabels
public import SymPlGH.Evaluation.Odd.Record.KindTokens
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.FramedListFirstIndex
public import SymPlGH.Complexity.Structured.FramedListSplitLengths
public import SymPlGH.Complexity.Structured.FramedListPrefixRange
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.FramedListAttachRetained
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.FramedListAnyBool

/-!
# The labels of an expression token by token, as a program

See Section 15.

`postLabelsProgram`: from the postfix token word and the label word of an expression, the labels of
every token in postfix order (`postLabelsProgram_run`). The stack reading of the prefix order grows by
a number of bits linear in each token (`prefixStep_size`), so every intermediate stack is linear in
the input (`prefixStep_prefixBound`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Complexity SymPlGH.Complexity.Structured

namespace PostfixProgram

local notation "NB" => natBitEncoding
local notation "NL" => listBitEncoding natBitEncoding
local notation "NLL" => listBitEncoding (listBitEncoding natBitEncoding)
local notation "TKB" => prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)
local notation "TL" => listBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))
local notation "EB" => prodBitEncoding natBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))

/-- **One token of the stack reading of the prefix order** as a program. -/
def prefixStepProgram : Program (List (List ℕ) × (ℕ × ExprToken)) (List (List ℕ)) (prodBitEncoding NLL EB) NLL := by
  let I := prodBitEncoding NLL EB
  let st : Program (List (List ℕ) × (ℕ × ExprToken)) (List (List ℕ)) I NLL := projectFirst NLL EB
  let i : Program (List (List ℕ) × (ℕ × ExprToken)) ℕ I NB := (projectFirst NB TKB).comp (projectSecond NLL EB)
  let tag : Program (List (List ℕ) × (ℕ × ExprToken)) ℕ I NB :=
    (projectFirst NB NL).comp ((projectSecond NB TKB).comp (projectSecond NLL EB))
  let B := (selectFramedListGetD NL []).comp ((constant I NB 0).fanout st)
  let A := (selectFramedListGetD NL []).comp ((constant I NB 1).fanout st)
  let joined := (consFramedList NB).comp (i.fanout ((appendFramedList NB).comp (A.fanout B)))
  let opRes := (consFramedList NL).comp (joined.fanout ((dropVariableFramedList NL).comp ((constant I NB 2).fanout st)))
  let leafRes := (consFramedList NL).comp (((singletonFramedList NB).comp i).fanout st)
  let isTag := fun c : ℕ => equal.comp (tag.fanout (constant I NB c))
  let isOp := orBoolProgram.comp ((isTag 3).fanout (isTag 4))
  exact ((selectByBool NLL).comp (isOp.fanout (opRes.fanout leafRes))).transport
    (fun p => prefixStep p.1 p.2) (by
      rintro ⟨stv, iv, tagv, plv⟩
      simp (config := { zetaDelta := true }) only [Program.comp_run, Program.fanout_run,
        projectFirst_run, projectSecond_run, selectFramedListGetD_run, constant_run,
        consFramedList_run, appendFramedList_run, dropVariableFramedList_run,
        singletonFramedList_run, equal_run, orBoolProgram_run, selectByBool_run]
      unfold prefixStep
      by_cases h3 : tagv = 3
      · subst h3; simp
      · by_cases h4 : tagv = 4
        · subst h4; simp
        · simp [h3, h4])

/-- Running `prefixStepProgram` performs one prefix step. -/
@[simp] theorem prefixStepProgram_run (p : List (List ℕ) × (ℕ × ExprToken)) :
    prefixStepProgram.run p = prefixStep p.1 p.2 := rfl

/-- The token count of a list encoding is additive under concatenation, up to the delimiter. -/
alias tokenCount_append := SymPlGH.Evaluation.Odd.Record.tokenCount_append'

/-- **One token adds bits linear in its index.** -/
theorem prefixStep_size (st : List (List ℕ)) (it : ℕ × ExprToken) :
    BitEncoding.size NLL (prefixStep st it) ≤ BitEncoding.size NLL st + 4 * BitEncoding.size NB it.1 + 16 := by
  rw [listBitEncoding_size, listBitEncoding_size]
  unfold prefixStep
  split_ifs with hop
  · rcases st with _ | ⟨B, _ | ⟨A, rest⟩⟩
    · simp only [List.getElem?_nil, Option.getD_none, List.append_nil, List.drop_nil,
        listEncodingTokenCount, listBitEncoding_size]
      omega
    · have hj := tokenCount_append NB [] B
      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil,
        Option.getD_some, Option.getD_none, List.drop_succ_cons, List.drop_nil,
        listEncodingTokenCount, listBitEncoding_size] at hj ⊢
      omega
    · have hj := tokenCount_append NB A B
      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
        List.drop_succ_cons, List.drop_zero, listEncodingTokenCount, listBitEncoding_size] at hj ⊢
      omega
  · simp only [listEncodingTokenCount, listBitEncoding_size]
    omega

/-- The encoded size of the prefix stack after folding is bounded by the start size plus four times
the consumed size. -/
theorem prefixStep_foldl_size (st : List (List ℕ)) : ∀ consumed : List (ℕ × ExprToken),
    BitEncoding.size NLL (consumed.foldl prefixStep st) ≤ BitEncoding.size NLL st + 4 * (listBitEncoding EB).size consumed
  | [] => by simp
  | it :: consumed => by
    simp only [List.foldl_cons]
    have h1 := prefixStep_foldl_size (prefixStep st it) consumed
    have h2 := prefixStep_size st it
    have h3 : (listBitEncoding EB).size (it :: consumed) =
        (listBitEncoding EB).size consumed + 2 * (BitEncoding.size EB it + 1) := by
      rw [listBitEncoding_size, listBitEncoding_size]
      simp only [listEncodingTokenCount]
      ring
    have h4 : BitEncoding.size EB it = 2 * BitEncoding.size NB it.1 + 1 + BitEncoding.size TKB it.2 := prodBitEncoding_size _ _ _
    omega

/-- **Every intermediate stack is linear in the input.** -/
theorem prefixStep_prefixBound :
    SymPlGH.Complexity.TM2ThreadedListFold.IntermediateStateSizeBound NLL EB
      prefixStepProgram.run (monomialMajorant 5 1) := by
  intro st entries consumed remaining hsplit
  subst hsplit
  change BitEncoding.size NLL (consumed.foldl prefixStep st) ≤ _
  have h := prefixStep_foldl_size st consumed
  have hr : 2 ≤ (listBitEncoding EB).size remaining := by
    rw [listBitEncoding_size]
    cases remaining <;> simp [listEncodingTokenCount]
    omega
  have hin : (SymPlGH.Complexity.TM2ThreadedListFold.inputEncoding NLL EB).size (st, consumed ++ remaining) =
      2 * BitEncoding.size NLL st + 1 + (listBitEncoding EB).size (consumed ++ remaining) := prodBitEncoding_size _ _ _
  have hc : (listBitEncoding EB).size consumed ≤ (listBitEncoding EB).size (consumed ++ remaining) := by
    have := listBitEncoding_size_append EB consumed remaining
    omega
  rw [monomialMajorant_eval, hin]
  simp only [pow_one]
  omega

/-- The postfix indices of the nodes in prefix order, from the token word. -/
def prefixOrderProgram : Program (List ExprToken) (List ℕ) TL NL :=
  (selectFramedListGetD NL []).comp ((constant TL NB 0).fanout
    ((threadedListFold NLL EB prefixStepProgram 5 1 prefixStep_prefixBound).comp
      ((constant TL NLL []).fanout (enumerateFramedList TKB))))

/-- Running `prefixOrderProgram` folds the prefix step over the indexed tokens. -/
theorem prefixOrderProgram_run (w : List ExprToken) :
    prefixOrderProgram.run w = ((w.mapIdx fun j t => (j, t)).foldl prefixStep [])[0]?.getD [] := by
  change ((threadedListFold _ _ prefixStepProgram 5 1 prefixStep_prefixBound).run
    ([], (enumerateFramedList TKB).run w))[0]?.getD [] = _
  rw [enumerateFramedList_run]
  rfl

/-- Running `prefixOrderProgram` on the tokens of an expression gives its prefix indices. -/
theorem prefixOrderProgram_tokens {n : ℕ} {S : CouponSignature n} {u v : List (Fin n)}
    (e : Expr S u v) : prefixOrderProgram.run e.tokens = e.prefixIdx 0 := by
  rw [prefixOrderProgram_run]
  have h := Expr.foldl_prefixStep e 0 []
  simp only [Nat.zero_add] at h
  rw [h]
  rfl

/-- The label count of the token at a postfix index. -/
def countAt : Program (ℕ × List ExprToken) ℕ (prodBitEncoding NB TL) NB := by
  let I := prodBitEncoding NB TL
  let tok : Program (ℕ × List ExprToken) ExprToken I TKB := selectFramedListGetD TKB (0, [])
  let isRead := equal.comp (((projectFirst NB NL).comp tok).fanout (constant I NB 2))
  exact (selectByBool NB).comp (isRead.fanout ((constant I NB 2).fanout (constant I NB 1)))

/-- Running `countAt` gives the label count of the token at `i`. -/
theorem countAt_run (i : ℕ) (w : List ExprToken) :
    countAt.run (i, w) = Expr.labelCount (w.getD i (0, [])) := by
  simp (config := { zetaDelta := true }) only [countAt, Program.comp_run, Program.fanout_run,
    projectFirst_run, selectFramedListGetD_run, constant_run, equal_run,
    selectByBool_run, Expr.labelCount, List.getD_eq_getElem?_getD]
  by_cases h : (w[i]?.getD (0, [])).1 = 2 <;> simp [h]

/-- `(i, (P, PL)) ↦ PL[P.idxOf i]`. -/
def gatherAt : Program (ℕ × (List ℕ × List (List ℕ))) (List ℕ) (prodBitEncoding NB (prodBitEncoding NL NLL)) NL :=
  (selectFramedListGetD NL []).comp (((firstIndexFramedList NB).comp ((projectFirst NB _).fanout
    ((projectFirst NL NLL).comp (projectSecond NB _)))).fanout ((projectSecond NL NLL).comp (projectSecond NB _)))

/-- Running `gatherAt` reads the label list at the position of `i`. -/
theorem gatherAt_run (i : ℕ) (P : List ℕ) (PL : List (List ℕ)) :
    gatherAt.run (i, (P, PL)) = PL.getD (P.idxOf i) [] := by
  simp [gatherAt, selectFramedListGetD_run, List.getD_eq_getElem?_getD]

/-- **The labels of every token in postfix order**, from the token word and the label word. -/
def postLabelsProgram : Program (List ExprToken × List ℕ) (List (List ℕ)) (prodBitEncoding TL NL) NLL := by
  let I := prodBitEncoding TL NL
  let w : Program (List ExprToken × List ℕ) (List ExprToken) I TL := projectFirst TL NL
  let labs : Program (List ExprToken × List ℕ) (List ℕ) I NL := projectSecond TL NL
  let P := prefixOrderProgram.comp w
  let counts := (mapFramedList countAt).comp ((attachRetainedToFramedList NB TL).comp (P.fanout w))
  let PL := (splitLengthsFramedList NB).comp (counts.fanout labs)
  let idx := (framedPrefixRange TKB).comp ((lengthFramedList TKB).comp w |>.fanout w)
  exact (mapFramedList gatherAt).comp ((attachRetainedToFramedList NB (prodBitEncoding NL NLL)).comp
    (idx.fanout (P.fanout PL)))

/-- Running `postLabelsProgram` on the tokens and the encoded labels computes the post-order labels.
-/
theorem postLabelsProgram_run {n : ℕ} {S : CouponSignature n} {G : Type} {readers : Fin n → ℕ} {d : ℕ}
    (code : G ↪ Fin d) (hr : ∀ a, readers a ≤ d) {u v : List (Fin n)} (e : Expr S u v)
    (ℓ : Expr.Labels G readers e) :
    postLabelsProgram.run (e.tokens, (Expr.encode code hr e ℓ).map Fin.val) = Expr.postLabels code hr e ℓ := by
  simp (config := { zetaDelta := true }) only [postLabelsProgram, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run,
    prefixOrderProgram_tokens, attachRetainedToFramedList_run, mapFramedList_run, List.map_map,
    splitLengthsFramedList_run, framedPrefixRange_run, lengthFramedList_run, min_self]
  have hc : List.map (countAt.run ∘ fun entry => (entry, e.tokens)) (e.prefixIdx 0) =
      (e.prefixIdx 0).map fun i => Expr.labelCount (e.tokens.getD i (0, [])) :=
    List.map_congr_left fun i _ => countAt_run i e.tokens
  rw [hc, Expr.prefixLabels_eq_split, Expr.postLabels_eq_gather code hr e ℓ]
  exact List.map_congr_left fun i _ => gatherAt_run i _ _

end PostfixProgram

end SymPlGH.Evaluation.Odd.Record
