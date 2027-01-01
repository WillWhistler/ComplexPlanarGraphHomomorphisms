module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkSpecL
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkRecs
public import SymPlGH.Even.Direct.LabelledTextLifts

/-!
# The records of the subterms at the lifts, by one pass over the postfix tokens

Lemma 14.37, in the labelled frame of Lemmas 13.25, 13.27, 14.24 and 14.37. The walk at the lifts
reads, at the token of the root of every subterm, the
permutations of the input and output words of the subterm and its top labels at every right lift. One pass over the
tokens with a stack of records computes them (`liftRecStep`): a leaf token pushes its record, a letter of a reader layer
multiplies the permutations on top by its own, and a composite or a tensor product combines the two records on top as
the top labels combine (`topCL`). The records of all tokens are `liftRecsOf` (`lift_fold`), so the record at the root
of every subterm is the record of the subterm (`liftRecAt_root`). With the data of the walk at the twists over the same
text this gives the data of the walk at the lifts (`walkLayoutL_of_recs`); the permutations of the words of a subterm
are those of the words of its expansion (`inLettersC_spec`, `outLettersC_spec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion CToken OExpr WordProgram inLettersC outLettersC tokenPerm
  portWordPerm dualPortPerm tokenLetter)

/-! ## The pass -/

section Pass

variable {H G : Type} [Group H] [Mul G] [One G] (act : H → G → G) (tokIn tokOut : CToken → H) (topYL : ℕ → G)

/-- A record at the lifts: the permutations of the input and output words and the top labels at the right lifts. -/
abbrev LRec (H G : Type) := H × H × (H → G)

/-- The record at the lifts read off an empty place of the stack. -/
def dfltLRec : LRec H G := (1, 1, fun _ => 1)

/-- The record at the lifts of a leaf token, with the index of its first variable. -/
def leafLRec (t : CToken) (v : ℕ) : LRec H G :=
  (tokIn t, tokOut t, if t.1 = 0 then fun _ => topYL v else fun _ => 1)

/-- **The record at the lifts on top of the stack after a token**: a letter of a reader layer multiplies the
permutations on top; a composite and a tensor product combine the two records on top as their words and top labels
combine; a leaf token gives its own record. -/
def liftNewRec (stk : List (LRec H G)) (t : CToken) (v : ℕ) : LRec H G :=
  let r0 := stk[0]?.getD dfltLRec
  let r1 := stk[1]?.getD dfltLRec
  if t.1 = 7 then (tokOut t * r0.1, tokOut t * r0.2.1, r0.2.2)
  else if t.1 = 8 then (r1.1, r0.2.1, fun ρ => r0.2.2 ρ * act (permTwist r1.2.1 r0.2.1 ρ) (r1.2.2 ρ))
  else if t.1 = 9 then
    (r0.1 * r1.1, r0.2.1 * r1.2.1,
      fun ρ => r1.2.2 (permLift r0.2.1 ρ) * act (permTwist r1.1 r1.2.1 (permLift r0.2.1 ρ)) (r0.2.2 ρ))
  else leafLRec tokIn tokOut topYL t v

/-- The number of records a token takes off the stack. -/
def liftDrop (t : CToken) : ℕ := if t.1 = 7 then 1 else if t.1 = 8 ∨ t.1 = 9 then 2 else 0

/-- **The stack of records at the lifts after a token.** -/
def liftRecStack (stk : List (LRec H G)) (t : CToken) (v : ℕ) : List (LRec H G) :=
  liftNewRec act tokIn tokOut topYL stk t v :: stk.drop (liftDrop t)

/-- **One step of the pass of the records at the lifts**: the new stack, the record of the token appended to the list,
and the next variable. -/
def liftRecStep (st : List (LRec H G) × List (LRec H G) × ℕ) (t : CToken) : List (LRec H G) × List (LRec H G) × ℕ :=
  (liftRecStack act tokIn tokOut topYL st.1 t st.2.2, st.2.1 ++ [liftNewRec act tokIn tokOut topYL st.1 t st.2.2],
    st.2.2 + varCount t)

end Pass

/-! ## The top labels read the first variables only -/

section TopL

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n} {H : Type} [Group H]
  {d : ℕ} (code : R.Perms ↪ Fin d) (act : H → R.Perms → R.Perms) (inProgram outP : CExpr S → H)

/-- The lifted top label of a node depends only on the first `m` entries of the tuple when the node has at most `m`
variables. -/
theorem topCL_take : ∀ (c : CExpr S) (y : List (Fin d)) (m : ℕ) (ρ : H), nVars c ≤ m →
    topCL code act inProgram outP c (y.take m) ρ = topCL code act inProgram outP c y ρ
  | .occ k, y, m, ρ, hm => by
      have hm' : 1 ≤ m := by simpa [nVars, CExpr.varKinds] using hm
      cases y with
      | nil => simp [topCL]
      | cons a y =>
          obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
          simp [topCL]
  | .read _, _, _, _, _ => rfl
  | .table _ _ _, _, _, _, _ => rfl
  | .identity _, _, _, _, _ => rfl
  | .cup _, _, _, _, _ => rfl
  | .cap _, _, _, _, _ => rfl
  | .select _, _, _, _, _ => rfl
  | .comp f g, y, m, ρ, hm => by
      rw [nVars_comp] at hm
      simp only [topCL]
      rw [List.take_take, Nat.min_eq_left (by omega : nVars f ≤ m), topCL_take f y (nVars f) ρ le_rfl,
        List.drop_take, topCL_take g (y.drop (nVars f)) (m - nVars f) ρ (by omega)]
  | .tensor f g, y, m, ρ, hm => by
      rw [nVars_tensor] at hm
      simp only [topCL]
      rw [List.take_take, Nat.min_eq_left (by omega : nVars f ≤ m), topCL_take f y (nVars f) _ le_rfl,
        List.drop_take, topCL_take g (y.drop (nVars f)) (m - nVars f) ρ (by omega)]

end TopL

/-! ## The records of the subterms at the lifts -/

section Recs

variable {L : ExactFieldPresentation} {R R' R₀ : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters R' R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  {d : ℕ} (code : R.Perms ↪ Fin d) (act : H → R.Perms → R.Perms) (y : List (Fin d))

/-- **The permutation of the input word of a token**: of the input word of its node, of its letter at a reader. -/
def tokenInPerm (t : CToken) : H :=
  if t.1 = 0 then (if h : t.2.1 < R₀.signature.coupons then wordPerm T.σ (R₀.signature.input ⟨t.2.1, h⟩) else 1)
  else if t.1 = 1 then ((tokenLetter (R := R₀) t.2.1).map T.σ).getD 1
  else if t.1 = 2 ∨ t.1 = 3 then portWordPerm T X ws t.2.2.1
  else if t.1 = 5 then portWordPerm T X ws t.2.2.1 * dualPortPerm T X ws t.2.2.1
  else 1

/-- The permutation of the input word of a subterm. -/
def inPC (s : CExpr R₀.signature) : H := wordPerm T.σ (inLettersC X ws s)

/-- The permutation of the output word of a subterm. -/
def outPC (s : CExpr R₀.signature) : H := wordPerm T.σ (outLettersC X ws s)

/-- **The record at the lifts of a subterm** whose variables start at `v`: the permutations of its input and output
words and its top labels at the right lifts. -/
def liftRecOf (s : CExpr R₀.signature) (v : ℕ) : LRec H R.Perms :=
  (inPC T X ws s, outPC T X ws s, fun ρ => topCL code act (inPC T X ws) (outPC T X ws) s (y.drop v) ρ)

/-- The record at the lifts of a part of a reader layer. -/
def selLRec (w : List (Fin R₀.letters)) : LRec H R.Perms := (wordPerm T.σ w, wordPerm T.σ w, fun _ => 1)

/-- The records at the lifts after the letters `ls` of a reader layer read after `w`. -/
def selLRecs : List (Fin R₀.letters) → List (Fin R₀.letters) → List (LRec H R.Perms)
  | _, [] => []
  | w, b :: ls => selLRec (R := R) T (w ++ [b]) :: selLRecs (w ++ [b]) ls

/-- **The records at the lifts of all tokens of a subterm** whose variables start at `v`. -/
def liftRecsOf : CExpr R₀.signature → ℕ → List (LRec H R.Perms)
  | .select ls, _ => selLRec (R := R) T [] :: selLRecs (R := R) T [] ls
  | .comp f g, v => liftRecsOf f v ++ liftRecsOf g (v + nVars f) ++ [liftRecOf T X ws code act y (.comp f g) v]
  | .tensor f g, v => liftRecsOf f v ++ liftRecsOf g (v + nVars f) ++ [liftRecOf T X ws code act y (.tensor f g) v]
  | s, v => [liftRecOf T X ws code act y s v]

/-- The lifted records of a reader layer are one per letter. -/
theorem length_selLRecs : ∀ (w ls : List (Fin R₀.letters)), (selLRecs (R := R) T w ls).length = ls.length
  | _, [] => rfl
  | w, b :: ls => by simp [selLRecs, length_selLRecs (w ++ [b]) ls]

/-- The record after the lifted records of the letters `ls` of a layer is the record of the whole word `w ++ ls`. -/
theorem selLRecs_last : ∀ (w ls : List (Fin R₀.letters)),
    (selLRec (R := R) T w :: selLRecs (R := R) T w ls)[ls.length]? = some (selLRec (R := R) T (w ++ ls))
  | w, [] => by simp
  | w, b :: ls => by
      rw [selLRecs, List.length_cons, List.getElem?_cons_succ, selLRecs_last (w ++ [b]) ls]
      simp

/-- The lifted records of a node are one per token. -/
theorem length_liftRecsOf : ∀ (s : CExpr R₀.signature) (v : ℕ),
    (liftRecsOf T X ws code act y s v).length = s.tokens.length
  | .select ls, _ => by simp [liftRecsOf, CExpr.tokens, length_selLRecs]
  | .comp f g, v => by
      simp only [liftRecsOf, List.length_append, length_liftRecsOf f, length_liftRecsOf g, tokens_length_comp,
        List.length_singleton]
  | .tensor f g, v => by
      simp only [liftRecsOf, List.length_append, length_liftRecsOf f, length_liftRecsOf g, tokens_length_tensor,
        List.length_singleton]
  | .occ _, _ => by simp [liftRecsOf, CExpr.tokens]
  | .read _, _ => by simp [liftRecsOf, CExpr.tokens]
  | .table _ _ _, _ => by simp [liftRecsOf, CExpr.tokens]
  | .identity _, _ => by simp [liftRecsOf, CExpr.tokens]
  | .cup _, _ => by simp [liftRecsOf, CExpr.tokens]
  | .cap _, _ => by simp [liftRecsOf, CExpr.tokens]

/-- The record at the lifts of a subterm is the last of its records. -/
theorem liftRecsOf_last : ∀ (s : CExpr R₀.signature) (v : ℕ),
    (liftRecsOf T X ws code act y s v)[s.tokens.length - 1]? = some (liftRecOf T X ws code act y s v)
  | .select ls, v => by
      simp only [liftRecsOf, CExpr.tokens, List.length_cons, List.length_map, Nat.add_sub_cancel]
      rw [selLRecs_last]
      simp [liftRecOf, selLRec, inPC, outPC, inLettersC, outLettersC, topCL]
  | .comp f g, v => by
      rw [liftRecsOf, List.getElem?_append_right (by simp [length_liftRecsOf, tokens_length_comp])]
      simp [length_liftRecsOf, tokens_length_comp]
  | .tensor f g, v => by
      rw [liftRecsOf, List.getElem?_append_right (by simp [length_liftRecsOf, tokens_length_tensor])]
      simp [length_liftRecsOf, tokens_length_tensor]
  | .occ _, _ => by simp [liftRecsOf, CExpr.tokens]
  | .read _, _ => by simp [liftRecsOf, CExpr.tokens]
  | .table _ _ _, _ => by simp [liftRecsOf, CExpr.tokens]
  | .identity _, _ => by simp [liftRecsOf, CExpr.tokens]
  | .cup _, _ => by simp [liftRecsOf, CExpr.tokens]
  | .cap _, _ => by simp [liftRecsOf, CExpr.tokens]

/-- The step of the pass at the route. -/
local notation "LS" => liftRecStep act (tokenInPerm T X ws) (tokenPerm T X ws) (topY code y)

/-- Folding the pass at the lifts over the letter tokens of `ls` extends the word of the top record by `ls`. -/
theorem lift_letters (rest : List CToken) (stk out : List (LRec H R.Perms)) (v : ℕ) :
    ∀ (ls w : List (Fin R₀.letters)),
      ((ls.map CExpr.letterTok) ++ rest).foldl LS (selLRec (R := R) T w :: stk, out, v) =
        rest.foldl LS (selLRec (R := R) T (w ++ ls) :: stk, out ++ selLRecs (R := R) T w ls, v + ls.length)
  | [], w => by simp [selLRecs]
  | b :: ls, w => by
      rw [List.map_cons, List.cons_append, List.foldl_cons]
      have hb : tokenPerm T X ws (CExpr.letterTok b) = T.σ b := by
        simp [tokenPerm, tokenLetter, b.isLt]
      have e : LS (selLRec (R := R) T w :: stk, out, v) (CExpr.letterTok b) =
          (selLRec (R := R) T (w ++ [b]) :: stk, out ++ [selLRec (R := R) T (w ++ [b])], v + 1) := by
        simp only [liftRecStep, liftRecStack, liftNewRec, liftDrop, hb]
        simp [selLRec, varCount, wordPerm_append]
      rw [e, lift_letters rest stk _ (v + 1) ls (w ++ [b])]
      simp [selLRecs, Nat.add_assoc, Nat.add_comm 1]

/-- **The pass of the records at the lifts over the tokens of a subterm** pushes the record of the subterm and
appends the records of all its tokens. -/
theorem lift_fold : ∀ (s : CExpr R₀.signature) (rest : List CToken) (stk out : List (LRec H R.Perms)) (v : ℕ),
    (s.tokens ++ rest).foldl LS (stk, out, v) =
      rest.foldl LS (liftRecOf T X ws code act y s v :: stk, out ++ liftRecsOf T X ws code act y s v, v + nVars s)
  | .occ k, rest, stk, out, v => by
      simp [CExpr.tokens, liftRecStep, liftRecStack, liftNewRec, liftDrop, leafLRec, varCount, liftRecOf, liftRecsOf,
        nVars, CExpr.varKinds, inPC, outPC, inLettersC, outLettersC, tokenInPerm,
        tokenPerm, k.isLt, topCL, topY]
  | .read a, rest, stk, out, v => by
      simp [CExpr.tokens, liftRecStep, liftRecStack, liftNewRec, liftDrop, leafLRec, varCount, liftRecOf, liftRecsOf,
        nVars, CExpr.varKinds, inPC, outPC, inLettersC, outLettersC, tokenInPerm,
        tokenPerm, tokenLetter, a.isLt, topCL]
  | .table l s t, rest, stk, out, v => by
      simp [CExpr.tokens, liftRecStep, liftRecStack, liftNewRec, liftDrop, leafLRec, varCount, liftRecOf, liftRecsOf,
        nVars, CExpr.varKinds, inPC, outPC, inLettersC, outLettersC, tokenInPerm,
        tokenPerm, portWordPerm, topCL]
  | .identity w, rest, stk, out, v => by
      simp [CExpr.tokens, liftRecStep, liftRecStack, liftNewRec, liftDrop, leafLRec, varCount, liftRecOf, liftRecsOf,
        nVars, CExpr.varKinds, inPC, outPC, inLettersC, outLettersC, tokenInPerm,
        tokenPerm, portWordPerm, topCL]
  | .cup w, rest, stk, out, v => by
      simp [CExpr.tokens, liftRecStep, liftRecStack, liftNewRec, liftDrop, leafLRec, varCount, liftRecOf, liftRecsOf,
        nVars, CExpr.varKinds, inPC, outPC, inLettersC, outLettersC, tokenInPerm,
        tokenPerm, portWordPerm, dualPortPerm,
        wordPerm_append, topCL]
  | .cap w, rest, stk, out, v => by
      simp [CExpr.tokens, liftRecStep, liftRecStack, liftNewRec, liftDrop, leafLRec, varCount, liftRecOf, liftRecsOf,
        nVars, CExpr.varKinds, inPC, outPC, inLettersC, outLettersC, tokenInPerm,
        tokenPerm, portWordPerm, dualPortPerm,
        wordPerm_append, topCL]
  | .select ls, rest, stk, out, v => by
      rw [CExpr.tokens, List.cons_append, List.foldl_cons]
      have e : LS (stk, out, v) (6, 0, (0, false), (0, false)) =
          (selLRec (R := R) T [] :: stk, out ++ [selLRec (R := R) T []], v) := by
        simp [liftRecStep, liftRecStack, liftNewRec, liftDrop, leafLRec, varCount, selLRec, tokenInPerm, tokenPerm]
      rw [e, lift_letters T X ws code act y rest stk _ v ls []]
      have e3 : liftRecOf T X ws code act y (.select ls) v = selLRec (R := R) T ls := by
        simp [liftRecOf, selLRec, inPC, outPC, inLettersC, outLettersC, topCL]
      rw [e3, show nVars (CExpr.select ls : CExpr R₀.signature) = ls.length by simp [nVars, CExpr.varKinds]]
      simp [liftRecsOf]
  | .comp f g, rest, stk, out, v => by
      rw [CExpr.tokens, List.append_assoc, List.append_assoc, lift_fold f, lift_fold g]
      have hf : ∀ ρ, topCL code act (inPC T X ws) (outPC T X ws) f ((y.drop v).take (nVars f)) ρ =
          topCL code act (inPC T X ws) (outPC T X ws) f (y.drop v) ρ :=
        fun ρ => topCL_take code act _ _ f (y.drop v) (nVars f) ρ le_rfl
      simp [liftRecStep, liftRecStack, liftNewRec, liftDrop, varCount, liftRecOf, liftRecsOf, nVars_comp, inPC, outPC,
        inLettersC, outLettersC, topCL, List.drop_drop, hf, Nat.add_assoc]
  | .tensor f g, rest, stk, out, v => by
      rw [CExpr.tokens, List.append_assoc, List.append_assoc, lift_fold f, lift_fold g]
      have hf : ∀ ρ, topCL code act (inPC T X ws) (outPC T X ws) f ((y.drop v).take (nVars f)) ρ =
          topCL code act (inPC T X ws) (outPC T X ws) f (y.drop v) ρ :=
        fun ρ => topCL_take code act _ _ f (y.drop v) (nVars f) ρ le_rfl
      simp [liftRecStep, liftRecStack, liftNewRec, liftDrop, varCount, liftRecOf, liftRecsOf, nVars_tensor, inPC, outPC,
        inLettersC, outLettersC, topCL, List.drop_drop, hf, wordPerm_append, Nat.add_assoc]

end Recs

/-! ## The data at the roots of the subterms -/

section Root

variable {L : ExactFieldPresentation} {R R' R₀ : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters R' R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  {d : ℕ} (code : R.Perms ↪ Fin d) (act : H → R.Perms → R.Perms) (y : List (Fin d)) (c : CExpr R₀.signature)

/-- The record at the lifts at a position. -/
def liftRecAt (recs : List (LRec H R.Perms)) (p : ℕ) : LRec H R.Perms := recs.getD p (1, 1, fun _ => 1)

/-- The lifted records of a subexpression form a contiguous segment of the lifted records of the whole expression,
starting at its first token. -/
theorem liftRecs_decomp : ∀ {s : CExpr R₀.signature} {q v : ℕ}, SubAt c 0 0 s q v →
    ∃ pre post, liftRecsOf T X ws code act y c 0 = pre ++ liftRecsOf T X ws code act y s v ++ post ∧
      pre.length = q := by
  intro s q v hs
  induction hs with
  | refl => exact ⟨[], [], by simp, rfl⟩
  | @compL f g q' v' _ ih =>
      obtain ⟨pre, post, e, hl⟩ := ih
      exact ⟨pre, liftRecsOf T X ws code act y g (v' + nVars f) ++ [liftRecOf T X ws code act y (.comp f g) v'] ++
        post, by rw [e]; simp [liftRecsOf], hl⟩
  | @compR f g q' v' _ ih =>
      obtain ⟨pre, post, e, hl⟩ := ih
      exact ⟨pre ++ liftRecsOf T X ws code act y f v', [liftRecOf T X ws code act y (.comp f g) v'] ++ post,
        by rw [e]; simp [liftRecsOf], by simp [hl, length_liftRecsOf]⟩
  | @tens_l f g q' v' _ ih =>
      obtain ⟨pre, post, e, hl⟩ := ih
      exact ⟨pre, liftRecsOf T X ws code act y g (v' + nVars f) ++
        [liftRecOf T X ws code act y (.tensor f g) v'] ++ post, by rw [e]; simp [liftRecsOf], hl⟩
  | @tens_r f g q' v' _ ih =>
      obtain ⟨pre, post, e, hl⟩ := ih
      exact ⟨pre ++ liftRecsOf T X ws code act y f v', [liftRecOf T X ws code act y (.tensor f g) v'] ++ post,
        by rw [e]; simp [liftRecsOf], by simp [hl, length_liftRecsOf]⟩

/-- **The record at the lifts at the root of a subterm is the record of the subterm.** -/
theorem liftRecAt_root {s : CExpr R₀.signature} {q v : ℕ} (hs : SubAt c 0 0 s q v) :
    liftRecAt (liftRecsOf T X ws code act y c 0) (rootAt q s) = liftRecOf T X ws code act y s v := by
  obtain ⟨pre, post, e, hl⟩ := liftRecs_decomp T X ws code act y c hs
  have hpos := tokens_length_pos s
  have hln := length_liftRecsOf T X ws code act y s v
  unfold liftRecAt rootAt
  rw [e, List.getD_eq_getElem?_getD, List.append_assoc, List.getElem?_append_right (by omega),
    List.getElem?_append_left (by omega), show q + s.tokens.length - 1 - pre.length = s.tokens.length - 1 by omega,
    liftRecsOf_last]
  rfl

end Root

/-! ## The data of the walk at the lifts -/

section Layout

variable {L : ExactFieldPresentation} {R R₀ : RecordDatum L} {H : Type} [Group H] {d : ℕ}
  (code : R.Perms ↪ Fin d) (act : H → R.Perms → R.Perms) (inProgram outP : CExpr R₀.signature → H) (ws : WordProgram)
  (carries : Fin R₀.signature.coupons → Bool) (isIslandC : CExpr R₀.signature → Bool) (y : List (Fin d))
  (tag : ℕ → ℕ) (start nV iL : ℕ → ℕ) (inPT outPT : ℕ → H) (topT : ℕ → H → R.Perms) (island occR : ℕ → Bool)
  (c : CExpr R₀.signature)

/-- **The data of the walk at the lifts from the data of the walk at the twists** over the same text: the tags, the
first tokens of the second arms, the numbers of variables, the input lengths, the island and occurrence tests are
those of `WalkLayout`, with the permutations of the words of the subterms at their roots, the top labels of the
second arms of the tensor products at every lift, and the permutations of the input words of the composites and the
tensor products from those of their arms. -/
theorem walkLayoutL_of_layout {d₀ : ℕ} {code₀ : R₀.Perms ↪ Fin d₀} {y₀ : List (Fin d₀)} {topR : ℕ → R₀.Perms}
    (lay : WalkLayout code₀ ws carries isIslandC y₀ tag start nV iL topR island occR c)
    (hin : ∀ s q v, SubAt c 0 0 s q v → inPT (rootAt q s) = inProgram s)
    (hout : ∀ s q v, SubAt c 0 0 s q v → outPT (rootAt q s) = outP s)
    (htop : ∀ f g q v, SubAt c 0 0 (.tensor f g) q v → ∀ ρ,
      topT (rootAt q (.tensor f g) - 1) ρ = topCL code act inProgram outP g (yseg y (v + nVars f) g) ρ)
    (hcomp : ∀ f g q v, SubAt c 0 0 (.comp f g) q v → inProgram (.comp f g) = inProgram f)
    (htens : ∀ f g q v, SubAt c 0 0 (.tensor f g) q v → inProgram (.tensor f g) = inProgram g * inProgram f) :
    WalkLayoutL code act inProgram outP ws carries isIslandC y tag start nV iL inPT outPT topT island occR c where
  tag_comp := lay.tag_comp
  tag_tensor := lay.tag_tensor
  tag_leaf s q v hs hl := lay.tag_leaf s q v hs (by cases s <;> simp_all [IsLeafC, LeafO])
  start_comp := lay.start_comp
  start_tensor := lay.start_tensor
  nV_comp := lay.nV_comp
  nV_tensor := lay.nV_tensor
  iL_tensor := lay.iL_tensor
  island_comp := lay.island_comp
  occ_comp := lay.occ_comp
  inP_root := hin
  outP_root := hout
  top_tensor := htop
  inP_comp := hcomp
  inP_tensor := htens

end Layout

section RecsLayout

variable {L : ExactFieldPresentation} {R R' R₀ : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters R' R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  {d : ℕ} (code : R.Perms ↪ Fin d) (act : H → R.Perms → R.Perms) (y : List (Fin d))
  (carries : Fin R₀.signature.coupons → Bool) (isIslandC : CExpr R₀.signature → Bool)
  (tag : ℕ → ℕ) (start nV iL : ℕ → ℕ) (island occR : ℕ → Bool) (c : CExpr R₀.signature)

/-- **The records at the lifts give the data of the walk at the lifts** (Lemma 14.37): with the
data of the walk at the twists over the same text, the permutations of the words of the subterms and the top labels of
the second arms of the tensor products are read off the records at the lifts at the roots. -/
theorem walkLayoutL_of_recs {d₀ : ℕ} {code₀ : R₀.Perms ↪ Fin d₀} {y₀ : List (Fin d₀)} {topR : ℕ → R₀.Perms}
    (lay : WalkLayout code₀ ws carries isIslandC y₀ tag start nV iL topR island occR c) :
    WalkLayoutL code act (inPC T X ws) (outPC T X ws) ws carries isIslandC y tag start nV iL
      (fun p => (liftRecAt (liftRecsOf T X ws code act y c 0) p).1)
      (fun p => (liftRecAt (liftRecsOf T X ws code act y c 0) p).2.1)
      (fun p ρ => (liftRecAt (liftRecsOf T X ws code act y c 0) p).2.2 ρ) island occR c :=
  walkLayoutL_of_layout code act (inPC T X ws) (outPC T X ws) ws carries isIslandC y tag start nV iL _ _ _ island
    occR c lay
    (fun s q v hs => by rw [liftRecAt_root T X ws code act y c hs]; rfl)
    (fun s q v hs => by rw [liftRecAt_root T X ws code act y c hs]; rfl)
    (fun f g q v hs ρ => by
      rw [← rootAt_tensor_g, liftRecAt_root T X ws code act y c (SubAt.tens_r hs)]
      exact (topCL_take code act _ _ g (y.drop (v + nVars f)) (nVars g) ρ le_rfl).symm)
    (fun f g q v _ => rfl)
    (fun f g q v _ => by simp only [inPC, inLettersC, wordPerm_append])

end RecsLayout

/-! ## The words of the expansions -/

section Spec

variable {L : ExactFieldPresentation} {R : RecordDatum L} (X : CompressedExpansion R.signature) (ws : WordProgram)

/-- **The input letters of an expansion are the input letters of the compressed expression.** -/
theorem inLettersC_spec : ∀ (c : CExpr R.signature) {E : Σ u v, OExpr R.signature u v} {ps : List ℕ},
    CExpr.expandVars X ws c = some (E, ps) → E.1 = inLettersC X ws c
  | .occ k, E, ps, h => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
  | .read a, E, ps, h => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
  | .table l s t, E, ps, h => by
      simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨e, _, rfl, rfl⟩ := h
      rfl
  | .identity w, E, ps, h => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
  | .cup w, E, ps, h => by
      simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨e, _, rfl, rfl⟩ := h
      rfl
  | .cap w, E, ps, h => by
      simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨e, _, rfl, rfl⟩ := h
      rfl
  | .select ls, E, ps, h => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
  | .comp f g, E, ps, h => by
      simp only [CExpr.expandVars] at h
      split at h
      · rename_i u v0 e pf v w e' pg hf hg
        split_ifs at h with hv
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hu := inLettersC_spec f hf
        exact hu
      · exact absurd h (by simp)
  | .tensor f g, E, ps, h => by
      simp only [CExpr.expandVars] at h
      split at h
      · rename_i u v e pf u' v' e' pg hf hg
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        change u ++ u' = inLettersC X ws f ++ inLettersC X ws g
        rw [← inLettersC_spec f hf, ← inLettersC_spec g hg]
      · exact absurd h (by simp)

end Spec

end SymPlGH.Evaluation.Odd.Record.EvenProg
