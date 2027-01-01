module

public import SymPlGH.Evaluation.Odd.Record.Tokens
public import SymPlGH.Evaluation.Odd.Record.Flatten
public import SymPlGH.Encoding.FinListUniformSize
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.Constant
public import SymPlGH.Complexity.Structured.Finite
public import SymPlGH.Complexity.Structured.ThreadedListFold
public import SymPlGH.Complexity.Structured.FramedListSplitAt
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.FramedListSingleton
public import SymPlGH.Complexity.Structured.FramedListCons
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.FramedListOptionalLookup

/-!
# The kinds of the labels of an expression from its token word

Lemmas 15.18, 15.19, 15.23 and 15.24, Section 12 for a record read
on blocks of labels: the kind of every variable of the record of an expression (a slot
permutation or a reader slot of a letter) is computed in polynomial time from the printed
expression.

* `Expr.kindIdx`: the kinds of the labels of an expression in the order of their codes
  (`Expr.encode`, preorder): `0` for a slot permutation, `a.succ` for a reader slot of the letter
  `a`; `Expr.kindAt` reads it at a position.
* `kindStep`: one token of a stack reading of the postfix token word (`Expr.tokens`); a leaf token
  pushes its kinds, a composition or tensor token pops two kind lists `B`, `A` and pushes
  `0 :: (A ++ B)` (`foldl_kindStep_tokens`).
* `kindTokensProgram`: the polynomial-time program of this reading, with
  `kindTokensProgram_tokens : (kindTokensProgram n).run e.tokens = Expr.kindIdx e`. The stack grows
  by a constant number of bits per token (`kindStep_size`), so every intermediate stack is linear
  in the input (`kindStep_prefixBound`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Complexity SymPlGH.Complexity.Structured

variable {n : ℕ} {S : CouponSignature n}

namespace Expr

/-- The indices of the kinds of the labels of an expression, in the order of their codes: `0` for
a slot permutation, `a.succ` for a reader slot of the letter `a`. -/
def kindIdx : ∀ {u v : List (Fin n)}, Expr S u v → List (Fin (n + 1))
  | _, _, coupon _ => [0]
  | _, _, id _ => [0]
  | _, _, read a => [0, a.succ]
  | _, _, comp f g => 0 :: (kindIdx f ++ kindIdx g)
  | _, _, tensor f g => 0 :: (kindIdx f ++ kindIdx g)

/-- The list of label kinds of an expression has one entry per label. -/
theorem length_kindIdx : ∀ {u v : List (Fin n)} (e : Expr S u v), (kindIdx e).length = arity e
  | _, _, coupon _ => rfl
  | _, _, id _ => rfl
  | _, _, read _ => rfl
  | _, _, comp f g => by
    simp only [kindIdx, arity, List.length_cons, List.length_append, length_kindIdx f, length_kindIdx g]
    omega
  | _, _, tensor f g => by
    simp only [kindIdx, arity, List.length_cons, List.length_append, length_kindIdx f, length_kindIdx g]
    omega

/-- The kind index of the label at a position. -/
def kindAt {u v : List (Fin n)} (e : Expr S u v) (j : Fin (arity e)) : Fin (n + 1) :=
  (kindIdx e).get (Fin.cast (length_kindIdx e).symm j)

/-- The kinds read label by label form the list of label kinds. -/
theorem ofFn_kindAt {u v : List (Fin n)} (e : Expr S u v) : List.ofFn (kindAt e) = kindIdx e := by
  apply List.ext_getElem
  · simp [length_kindIdx]
  · intro i h1 h2
    simp [kindAt]

end Expr

/-- The kind index of a reader of the letter numbered `a`: `a.succ` when `a` is a letter. -/
def tokenReaderKind (n : ℕ) (a : ℕ) : Fin (n + 1) :=
  ((List.ofFn (Fin.succ : Fin n → Fin (n + 1)))[(List.range n).idxOf a]?).getD 0

/-- The kind of the reader token of letter `a` is `a.succ`. -/
theorem tokenReaderKind_val (a : Fin n) : tokenReaderKind n a.val = a.succ := by
  have h : (List.range n).idxOf a.val = a.val := by
    have := (List.nodup_range (n := n)).idxOf_getElem a.val (by simp)
    simpa using this
  simp [tokenReaderKind, h]

/-- **One token of the stack reading of kinds.** -/
def kindStep (n : ℕ) (p : List (List (Fin (n + 1))) × ExprToken) : List (List (Fin (n + 1))) :=
  if p.2.1 = 3 ∨ p.2.1 = 4 then
    (0 :: ((p.1[1]?.getD []) ++ (p.1[0]?.getD []))) :: p.1.drop 2
  else if p.2.1 = 2 then [0, tokenReaderKind n (p.2.2[0]?.getD 0)] :: p.1
  else [0] :: p.1

/-- **The stack reading of a token word**: the kinds of an expression are pushed. -/
theorem foldl_kindStep_tokens {u v : List (Fin n)} (e : Expr S u v) (rest : List ExprToken)
    (st : List (List (Fin (n + 1)))) :
    (e.tokens ++ rest).foldl (fun s t => kindStep n (s, t)) st =
      rest.foldl (fun s t => kindStep n (s, t)) (Expr.kindIdx e :: st) := by
  induction e generalizing rest st with
  | coupon k => simp [Expr.tokens, kindStep, Expr.kindIdx]
  | id w => simp [Expr.tokens, kindStep, Expr.kindIdx]
  | read a => simp [Expr.tokens, kindStep, Expr.kindIdx, tokenReaderKind_val]
  | comp f g ihf ihg =>
    simp only [Expr.tokens, List.append_assoc, ihf, ihg, List.singleton_append, List.foldl_cons]
    simp [kindStep, Expr.kindIdx]
  | tensor f g ihf ihg =>
    simp only [Expr.tokens, List.append_assoc, ihf, ihg, List.singleton_append, List.foldl_cons]
    simp [kindStep, Expr.kindIdx]

abbrev KindTokens.NB := natBitEncoding
open KindTokens
abbrev KindTokens.BB := boolBitEncoding
abbrev KindTokens.LNB := listBitEncoding natBitEncoding
abbrev TKB := prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)

/-- The encoding of a kind index. -/
abbrev kindBits (n : ℕ) := finBitEncoding (n + 1)

/-- The encoding of a list of kind indices. -/
abbrev kindListBits (n : ℕ) := listBitEncoding (kindBits n)

/-- The encoding of a stack of kind lists. -/
abbrev kindStackBits (n : ℕ) := listBitEncoding (kindListBits n)

/-- The reader kind as a program. -/
def tokenReaderKindProgram (n : ℕ) : Program ℕ (Fin (n + 1)) NB (kindBits n) :=
  ((ofFiniteDomain (optionBitEncoding (kindBits n)) (kindBits n) fun o => o.getD 0).comp
    ((firstOptionalValueForKey NB (kindBits n)).comp
      ((Program.identity NB).fanout ((constant NB LNB (List.range n)).fanout
        (constant NB (kindListBits n) (List.ofFn (Fin.succ : Fin n → Fin (n + 1)))))))).transport
    (tokenReaderKind n) (fun a => by
      simp only [Program.comp_run, Program.fanout_run, constant_run, ofFiniteDomain_run,
        firstOptionalValueForKey_run]
      rfl)

/-- The reader kind program computes the kind of a reader token. -/
@[simp] theorem tokenReaderKindProgram_run (a : ℕ) :
    (tokenReaderKindProgram n).run a = tokenReaderKind n a := rfl

/-- **One token of the stack reading** as a program. -/
def kindStepProgram (n : ℕ) :
    Program (List (List (Fin (n + 1))) × ExprToken) (List (List (Fin (n + 1))))
      (prodBitEncoding (kindStackBits n) TKB) (kindStackBits n) := by
  let I := prodBitEncoding (kindStackBits n) TKB
  let st := projectFirst (kindStackBits n) TKB
  let tok := projectSecond (kindStackBits n) TKB
  let tag := (projectFirst NB LNB).comp tok
  let pl := (projectSecond NB LNB).comp tok
  let B := (selectFramedListGetD (kindListBits n) []).comp ((constant I NB 0).fanout st)
  let A := (selectFramedListGetD (kindListBits n) []).comp ((constant I NB 1).fanout st)
  let joined := (consFramedList (kindBits n)).comp ((constant I (kindBits n) 0).fanout
    ((appendFramedList (kindBits n)).comp (A.fanout B)))
  let opRes := (consFramedList (kindListBits n)).comp (joined.fanout
    ((dropVariableFramedList (kindListBits n)).comp ((constant I NB 2).fanout st)))
  let a := (selectFramedListGetD NB 0).comp ((constant I NB 0).fanout pl)
  let rk := (tokenReaderKindProgram n).comp a
  let readList := (consFramedList (kindBits n)).comp ((constant I (kindBits n) 0).fanout
    ((singletonFramedList (kindBits n)).comp rk))
  let readRes := (consFramedList (kindListBits n)).comp (readList.fanout st)
  let leafRes := (consFramedList (kindListBits n)).comp
    ((constant I (kindListBits n) [0]).fanout st)
  let isTag := fun i : ℕ => equal.comp (tag.fanout (constant I NB i))
  let isOp := (ofFiniteDomain (prodBitEncoding BB BB) BB fun t => t.1 || t.2).comp
    ((isTag 3).fanout (isTag 4))
  let sel := selectByBool (kindStackBits n)
  exact (sel.comp (isOp.fanout (opRes.fanout (sel.comp ((isTag 2).fanout
    (readRes.fanout leafRes)))))).transport (kindStep n) (by
      rintro ⟨stv, tagv, plv⟩
      simp (config := { zetaDelta := true }) only [Program.comp_run, Program.fanout_run,
        projectFirst_run, projectSecond_run, selectFramedListGetD_run, constant_run,
        consFramedList_run, appendFramedList_run, dropVariableFramedList_run,
        singletonFramedList_run, tokenReaderKindProgram_run, equal_run, ofFiniteDomain_run,
        selectByBool_run]
      unfold kindStep
      by_cases h3 : tagv = 3
      · subst h3; simp
      · by_cases h4 : tagv = 4
        · subst h4; simp
        · by_cases h2 : tagv = 2
          · subst h2; simp
          · simp [h2, h3, h4])

/-- The kind step program computes one step of the kind stack. -/
@[simp] theorem kindStepProgram_run (p : List (List (Fin (n + 1))) × ExprToken) :
    (kindStepProgram n).run p = kindStep n p := rfl

/-! ## Size of the stack -/

/-- The bit bound of a kind index. -/
def kindSizeBound (n : ℕ) : ℕ := finBitEncodingUniformBound (n + 1)

/-- The encoding size of a kind list is twice its token count. -/
theorem kindListBits_size (l : List (Fin (n + 1))) :
    (kindListBits n).size l = 2 * listEncodingTokenCount (kindBits n) l :=
  listBitEncoding_size _ _

/-- The token count of a concatenation, plus one, is the sum of the token counts. -/
theorem tokenCount_append' {α : Type} (e : BitEncoding α) : ∀ (l l' : List α),
    listEncodingTokenCount e (l ++ l') + 1 = listEncodingTokenCount e l +
      listEncodingTokenCount e l'
  | [], l' => by simp [listEncodingTokenCount]; ring
  | a :: l, l' => by
    simp only [List.cons_append, listEncodingTokenCount]
    have := tokenCount_append' e l l'
    omega

/-- The growth of the stack per token. -/
def kindGrowth (n : ℕ) : ℕ := 8 * kindSizeBound n + 16

/-- **One token adds a bounded number of bits to the stack.** -/
theorem kindStep_size (st : List (List (Fin (n + 1)))) (t : ExprToken) :
    (kindStackBits n).size (kindStep n (st, t)) ≤ (kindStackBits n).size st + kindGrowth n := by
  have hc : ∀ x : Fin (n + 1), (kindBits n).size x ≤ kindSizeBound n :=
    fun x => finBitEncoding_size_le_uniformBound (n + 1) x
  have h0 := hc 0
  rw [listBitEncoding_size, listBitEncoding_size]
  unfold kindStep
  split_ifs with hop h2
  · rcases st with _ | ⟨B, _ | ⟨A, rest⟩⟩
    · simp only [List.getElem?_nil, Option.getD_none, List.append_nil, List.drop_nil,
        listEncodingTokenCount, kindListBits_size, kindGrowth]
      omega
    · have hj := tokenCount_append' (kindBits n) [] B
      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil,
        Option.getD_some, Option.getD_none, List.drop_succ_cons, List.drop_nil,
        listEncodingTokenCount, kindListBits_size, kindGrowth] at hj ⊢
      omega
    · have hj := tokenCount_append' (kindBits n) A B
      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
        List.drop_succ_cons, List.drop_zero, listEncodingTokenCount, kindListBits_size,
        kindGrowth] at hj ⊢
      omega
  · have h1 := hc (tokenReaderKind n (t.2[0]?.getD 0))
    simp only [listEncodingTokenCount, kindListBits_size, kindGrowth]
    omega
  · simp only [listEncodingTokenCount, kindListBits_size, kindGrowth]
    omega

/-- Folding the kind step over consumed tokens grows the encoding size of the stack by at most a fixed amount per
token. -/
theorem kindStep_foldl_size (st : List (List (Fin (n + 1)))) : ∀ consumed : List ExprToken,
    (kindStackBits n).size (consumed.foldl (fun s t => kindStep n (s, t)) st) ≤
      (kindStackBits n).size st + kindGrowth n * consumed.length
  | [] => by simp
  | t :: consumed => by
    simp only [List.foldl_cons, List.length_cons]
    have h1 := kindStep_foldl_size (kindStep n (st, t)) consumed
    have h2 := kindStep_size st t
    nlinarith

/-- **Every intermediate stack is linear in the input.** -/
theorem kindStep_prefixBound :
    SymPlGH.Complexity.TM2ThreadedListFold.IntermediateStateSizeBound (kindStackBits n) TKB
      (kindStepProgram n).run (monomialMajorant (kindGrowth n + 1) 1) := by
  intro st entries consumed remaining hsplit
  change (kindStackBits n).size (consumed.foldl (fun s t => kindStep n (s, t)) st) ≤ _
  have h := kindStep_foldl_size st consumed
  have hin : (SymPlGH.Complexity.TM2ThreadedListFold.inputEncoding (kindStackBits n) TKB).size
      (st, entries) = 2 * (kindStackBits n).size st + 1 + (listBitEncoding TKB).size entries :=
    prodBitEncoding_size _ _ _
  have hlen : consumed.length ≤ (listBitEncoding TKB).size entries := by
    have := length_le_listBitEncodingSize TKB entries
    have hl : consumed.length ≤ entries.length := by rw [hsplit]; simp
    omega
  rw [monomialMajorant_eval, hin]
  simp only [pow_one]
  nlinarith

/-- **The kinds of a token word**: the stack reading, then the top of the stack. -/
def kindTokensProgram (n : ℕ) : Program (List ExprToken) (List (Fin (n + 1))) tokensBits (kindListBits n) :=
  (selectFramedListGetD (kindListBits n) []).comp
    ((constant tokensBits NB 0).fanout
      ((threadedListFold (kindStackBits n) TKB (kindStepProgram n) (kindGrowth n + 1) 1
        kindStep_prefixBound).comp
        ((constant tokensBits (kindStackBits n) []).fanout (Program.identity tokensBits))))

/-- The kind tokens program folds the kind step over the token word and returns the top of the stack. -/
theorem kindTokensProgram_run (w : List ExprToken) :
    (kindTokensProgram n).run w = ((w.foldl (fun s t => kindStep n (s, t)) []))[0]?.getD [] := rfl

/-- **The kinds program reads the kinds of an expression from its token word.** -/
theorem kindTokensProgram_tokens {u v : List (Fin n)} (e : Expr S u v) :
    (kindTokensProgram n).run e.tokens = Expr.kindIdx e := by
  rw [kindTokensProgram_run]
  have h := foldl_kindStep_tokens e [] []
  rw [List.append_nil] at h
  rw [h]
  rfl

end SymPlGH.Evaluation.Odd.Record
