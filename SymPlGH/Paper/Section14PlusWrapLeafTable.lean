module

public import SymPlGH.Paper.Section14PlusWrapPosition
public import SymPlGH.Paper.Section14RecordPlusDecoProgramLinFold
public import SymPlGH.Even.Direct.Core.CoreGatherLink
public import SymPlGH.Even.Direct.Core.CoreListOps
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProgramBasics

/-!
# The leaves of a compressed expression and the first leaf of a subexpression, on its tokens (Lemma 14.36)

The keys of the wraps of a node of `D⁺` are read at the leaf where the expansion of the node stands; the leaf of a
child is the first leaf of a subexpression of the expansion (`compressedBase`). Both are read off the postfix tokens
of the expansion:

* the number of leaves is the number of the tokens that are neither a letter of a selection, nor a composition, nor a
  tensor product (`leafCount_eq_leafToks`);
* read backwards, the tokens of a composition are its token, the tokens of its second arm backwards, then those of its
  first arm backwards; the tokens of one subexpression are found by counting the subexpressions still to be read
  (`rTreeLen_tokens`), and a step into the second arm adds the leaves of the first (`rBase_tokens`).

Both are programs (`leafToksP`, `rBaseP`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Evaluation.Odd.Record
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (TB ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (takeP takeP_run dropP dropP_run lengthProgram lengthProgram_run revProgram
  revProgram_run filterWithProgram filterWithProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run addP addP_run subP subP_run orBP orBP_run isNatProgram
  isNatProgram_run notP notP_run)

/-! ## The leaves on the tokens -/

/-- **A leaf token**: neither a letter of a selection, nor a composition, nor a tensor product. -/
def ctokLeaf (t : CToken) : Bool := !(t.1 == 7 || t.1 == 8 || t.1 == 9)

/-- The number of the leaf tokens of a list of tokens. -/
def leafToks (ts : List CToken) : ℕ := (ts.filter ctokLeaf).length

theorem leafToks_append (a b : List CToken) : leafToks (a ++ b) = leafToks a + leafToks b := by
  simp [leafToks, List.filter_append]

theorem leafToks_reverse (a : List CToken) : leafToks a.reverse = leafToks a := by
  simp [leafToks, List.filter_reverse]

theorem leafToks_le_length (a : List CToken) : leafToks a ≤ a.length := List.length_filter_le _ _

variable {n : ℕ} {S : CouponSignature n}

/-- **The leaves of a compressed expression are its leaf tokens.** -/
theorem leafCount_eq_leafToks (c : CExpr S) : leafCount c = leafToks c.tokens := by
  induction c with
  | comp f g ihf ihg => simp [leafCount, CExpr.tokens, ihf, ihg, leafToks, ctokLeaf]
  | tensor f g ihf ihg => simp [leafCount, CExpr.tokens, ihf, ihg, leafToks, ctokLeaf]
  | select ls =>
      have : (ls.map CExpr.letterTok).filter ctokLeaf = [] := by
        simp [List.filter_eq_nil_iff, ctokLeaf, CExpr.letterTok]
      simp [leafCount, CExpr.tokens, leafToks, this, ctokLeaf]
  | _ => simp [leafCount, CExpr.tokens, leafToks, ctokLeaf]

/-! ## One subexpression off the reversed tokens -/

/-- The number of the subexpressions that follow a token in the reversed tokens: one after a letter of a selection,
two after a composition or a tensor product. -/
def rArity (i : ℕ) : ℕ := if i = 7 then 1 else if i = 8 ∨ i = 9 then 2 else 0

/-- Count the subexpressions still to be read and the tokens read; stop after the last. -/
def rTreeStep (s : ℕ × ℕ) (t : CToken) : ℕ × ℕ :=
  if s.1 = 0 then s else (s.1 - 1 + rArity t.1, s.2 + 1)

/-- The number of the tokens of the first subexpression of a list of reversed tokens. -/
def rTreeLen (ts : List CToken) : ℕ := (ts.foldl rTreeStep (1, 0)).2

/-- A list of tokens that reads exactly one subexpression. -/
def RPrefix (xs : List CToken) : Prop :=
  ∀ a b : ℕ, xs.foldl rTreeStep (a + 1, b) = (a, b + xs.length)

theorem rPrefix_leaf (t : CToken) (h : rArity t.1 = 0) : RPrefix [t] := by
  intro a b
  simp [rTreeStep, h]

theorem rPrefix_unary (t : CToken) (h : rArity t.1 = 1) {xs : List CToken} (hx : RPrefix xs) :
    RPrefix (t :: xs) := by
  intro a b
  rw [List.foldl_cons, rTreeStep]
  simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, h, List.length_cons]
  rw [hx a (b + 1)]
  congr 1
  omega

theorem rPrefix_binary (t : CToken) (h : rArity t.1 = 2) {xs ys : List CToken} (hx : RPrefix xs)
    (hy : RPrefix ys) : RPrefix (t :: (xs ++ ys)) := by
  intro a b
  rw [List.foldl_cons, rTreeStep]
  simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, h, List.foldl_append, List.length_cons,
    List.length_append]
  rw [hx (a + 1), hy]
  congr 1
  omega

theorem rTree_rest (ts : List CToken) (b : ℕ) : ts.foldl rTreeStep (0, b) = (0, b) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simpa [rTreeStep] using ih

theorem rPrefix_letters (t : CToken) (ht : rArity t.1 = 0) :
    ∀ L : List CToken, (∀ x ∈ L, x.1 = 7) → RPrefix (L ++ [t])
  | [], _ => rPrefix_leaf t ht
  | x :: L, h => by
      rw [List.cons_append]
      exact rPrefix_unary x (by simp [rArity, h x List.mem_cons_self])
        (rPrefix_letters t ht L fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- **The reversed tokens of a compressed expression read exactly one subexpression.** -/
theorem rPrefix_tokens (c : CExpr S) : RPrefix c.tokens.reverse := by
  induction c with
  | comp f g ihf ihg =>
      simp only [CExpr.tokens, List.reverse_append, List.reverse_singleton, List.singleton_append]
      exact rPrefix_binary _ (by simp [rArity]) ihg ihf
  | tensor f g ihf ihg =>
      simp only [CExpr.tokens, List.reverse_append, List.reverse_singleton, List.singleton_append]
      exact rPrefix_binary _ (by simp [rArity]) ihg ihf
  | select ls =>
      simp only [CExpr.tokens, List.reverse_cons]
      exact rPrefix_letters _ (by simp [rArity]) _ (by simp [CExpr.letterTok])
  | _ => exact rPrefix_leaf _ (by simp [rArity])

/-- **The first subexpression of the reversed tokens** of an expression followed by more tokens is the expression. -/
theorem rTreeLen_tokens (c : CExpr S) (rest : List CToken) :
    rTreeLen (c.tokens.reverse ++ rest) = c.tokens.reverse.length := by
  unfold rTreeLen
  rw [List.foldl_append, rPrefix_tokens c 0 0, rTree_rest]
  simp

/-! ## The first leaf of a subexpression on the reversed tokens -/

/-- A step into the second arm. -/
def stepRight : Step → Bool
  | .compR => true
  | .tens_r => true
  | _ => false

/-- The tag of the token of the constructor a step enters. -/
def stepTag : Step → ℕ
  | .compL => 8
  | .compR => 8
  | .tens_l => 9
  | .tens_r => 9

/-- The token read off an empty list. -/
abbrev noTok : CToken := (0, 0, (0, false), (0, false))

/-- **One step on the reversed tokens** with the first leaf: into the second arm, the tokens of the second arm and the
leaves of the first added; into the first arm, the tokens of the first arm; nothing left at a step the constructor
does not have. -/
def rStep (s : Step) (st : List CToken × ℕ) : List CToken × ℕ :=
  if (st.1.getD 0 noTok).1 = stepTag s then
    if stepRight s then ((st.1.drop 1).take (rTreeLen (st.1.drop 1)),
      st.2 + leafToks ((st.1.drop 1).drop (rTreeLen (st.1.drop 1))))
    else ((st.1.drop 1).drop (rTreeLen (st.1.drop 1)), st.2)
  else ([], st.2)

/-- The steps of a path on the reversed tokens. -/
def rBase : List Step → List CToken × ℕ → List CToken × ℕ
  | [], st => st
  | s :: p, st => rBase p (rStep s st)

theorem rBase_nil_toks (p : List Step) (o : ℕ) : rBase p ([], o) = ([], o) := by
  induction p with
  | nil => rfl
  | cons s p ih =>
      rw [rBase]
      have : rStep s ([], o) = ([], o) := by
        cases s <;> simp [rStep, stepTag]
      rw [this, ih]

theorem tokens_ne_nil (c : CExpr S) : c.tokens ≠ [] := by
  cases c <;> simp [CExpr.tokens]

/-- The first of the reversed tokens of an expression that is neither a composition nor a tensor product is not the
token of either. -/
theorem head_rev_tag (c : CExpr S) (hc : ∀ f g, c ≠ .comp f g) (hd : ∀ f g, c ≠ .tensor f g) :
    (c.tokens.reverse.getD 0 noTok).1 ≠ 8 ∧ (c.tokens.reverse.getD 0 noTok).1 ≠ 9 := by
  have hne : c.tokens.reverse ≠ [] := by simpa using tokens_ne_nil c
  have hmem : c.tokens.reverse.getD 0 noTok ∈ c.tokens := by
    rw [List.getD_eq_getElem _ _ (List.length_pos_iff.mpr hne)]
    exact List.mem_reverse.mp (List.getElem_mem _)
  generalize c.tokens.reverse.getD 0 noTok = t at hmem ⊢
  cases c with
  | comp f g => exact absurd rfl (hc f g)
  | tensor f g => exact absurd rfl (hd f g)
  | select ls =>
      simp only [CExpr.tokens, List.mem_cons, List.mem_map] at hmem
      rcases hmem with rfl | ⟨a, _, rfl⟩ <;> simp
  | _ => simp only [CExpr.tokens, List.mem_singleton] at hmem; subst hmem; simp

/-- **The first leaf of a subexpression is read off the reversed tokens.** -/
theorem rBase_tokens (c : CExpr S) (p : List Step) (o : ℕ) :
    (rBase p (c.tokens.reverse, o)).2 = compressedBase c p o := by
  induction p generalizing c o with
  | nil => simp [rBase, compressedBase]
  | cons s p ih =>
      rw [rBase]
      by_cases hcomp : ∃ f g, c = .comp f g
      · obtain ⟨f, g, rfl⟩ := hcomp
        have hr : (CExpr.comp f g).tokens.reverse = compTok :: (g.tokens.reverse ++ f.tokens.reverse) := by
          simp [CExpr.tokens]
        cases s <;>
          simp only [rStep, hr, List.getD_cons_zero, stepTag, stepRight, List.drop_succ_cons, List.drop_zero,
            rTreeLen_tokens, List.take_left', List.drop_left', ite_true, Bool.false_eq_true, ite_false,
            compressedBase, leafToks_reverse, ← leafCount_eq_leafToks] <;>
          first | exact ih _ _ | simp [rBase_nil_toks]
      by_cases htens : ∃ f g, c = .tensor f g
      · obtain ⟨f, g, rfl⟩ := htens
        have hr : (CExpr.tensor f g).tokens.reverse = tensTok :: (g.tokens.reverse ++ f.tokens.reverse) := by
          simp [CExpr.tokens]
        cases s <;>
          simp only [rStep, hr, List.getD_cons_zero, stepTag, stepRight, List.drop_succ_cons, List.drop_zero,
            rTreeLen_tokens, List.take_left', List.drop_left', ite_true, Bool.false_eq_true, ite_false,
            compressedBase, leafToks_reverse, ← leafCount_eq_leafToks] <;>
          first | exact ih _ _ | simp [rBase_nil_toks]
      have h := head_rev_tag c (fun f g h => hcomp ⟨f, g, h⟩) (fun f g h => htens ⟨f, g, h⟩)
      have hne : (c.tokens.reverse.getD 0 noTok).1 ≠ stepTag s := by
        cases s <;> simp only [stepTag] <;> first | exact h.1 | exact h.2
      have hst : rStep s (c.tokens.reverse, o) = ([], o) := by
        unfold rStep
        dsimp only
        simp only [hne, ↓reduceIte]
      rw [hst, rBase_nil_toks]
      cases c <;> first
        | exact absurd ⟨_, _, rfl⟩ hcomp
        | exact absurd ⟨_, _, rfl⟩ htens
        | (cases s <;> rfl)

/-- The first leaf of a subexpression is at most the offset and all the leaf tokens. -/
theorem rBase_le (p : List Step) : ∀ (st : List CToken × ℕ), (rBase p st).2 ≤ st.2 + leafToks st.1 ∧
    (rBase p st).2 + leafToks (rBase p st).1 ≤ st.2 + leafToks st.1 := by
  induction p with
  | nil => intro st; simp [rBase]
  | cons s p ih =>
      intro st
      rw [rBase]
      have hs : (rStep s st).2 + leafToks (rStep s st).1 ≤ st.2 + leafToks st.1 := by
        have hsplit : ∀ (R : List CToken) (k : ℕ), leafToks (R.take k) + leafToks (R.drop k) = leafToks R := by
          intro R k; rw [← leafToks_append, List.take_append_drop]
        have hdrop : leafToks (st.1.drop 1) ≤ leafToks st.1 := by
          have := hsplit st.1 1; omega
        unfold rStep
        split_ifs
        · have := hsplit (st.1.drop 1) (rTreeLen (st.1.drop 1)); dsimp only; omega
        · have := hsplit (st.1.drop 1) (rTreeLen (st.1.drop 1)); dsimp only; omega
        · simp [leafToks]
      have := ih (rStep s st)
      omega

/-! ## The programs -/

variable {I : Type} {eI : BitEncoding I}

/-- The test of a leaf token. -/
def ctokLeafP : Program (CToken × I) Bool (prodBitEncoding ctokenBits eI) BB :=
  let tag := (projectFirst NB _).comp (projectFirst ctokenBits eI)
  notP (orBP (isNatProgram tag 7) (orBP (isNatProgram tag 8) (isNatProgram tag 9)))

theorem ctokLeafP_run (t : CToken) (x : I) : (ctokLeafP (eI := eI)).run (t, x) = ctokLeaf t := by
  simp only [ctokLeafP, ctokLeaf, notP_run, orBP_run, isNatProgram_run,
    Program.comp_run, projectFirst_run]
  rw [Bool.or_assoc]
  rfl

/-- **The number of the leaf tokens**, as a program. -/
def leafToksP (ts : Program I (List CToken) eI TB) : Program I ℕ eI NB :=
  lengthProgram (filterWithProgram ts ctokLeafP)

theorem leafToksP_run (ts : Program I (List CToken) eI TB) (x : I) :
    (leafToksP ts).run x = leafToks (ts.run x) := by
  simp only [leafToksP, lengthProgram_run, filterWithProgram_run, ctokLeafP_run, leafToks]

/-- The number of the subexpressions after a tag, as a program. -/
def rArityP (i : Program I ℕ eI NB) : Program I ℕ eI NB :=
  ifProgram (isNatProgram i 7) (constant eI NB 1)
    (ifProgram (orBP (isNatProgram i 8) (isNatProgram i 9)) (constant eI NB 2) (constant eI NB 0))

theorem rArityP_run (i : Program I ℕ eI NB) (x : I) : (rArityP i).run x = rArity (i.run x) := by
  simp only [rArityP, rArity, ifProgram_run, orBP_run, isNatProgram_run, constant_run, Bool.or_eq_true,
    decide_eq_true_eq]

/-- The encoding of the counters. -/
abbrev rTreeStateBits := prodBitEncoding NB NB

/-- One counting step, as a program. -/
def rTreeStepP : Program ((ℕ × ℕ) × CToken) (ℕ × ℕ) (prodBitEncoding rTreeStateBits ctokenBits) rTreeStateBits :=
  let s := projectFirst rTreeStateBits ctokenBits
  let a := (projectFirst NB NB).comp s
  let b := (projectSecond NB NB).comp s
  let tag := (projectFirst NB _).comp (projectSecond rTreeStateBits ctokenBits)
  let one := constant _ NB 1
  ifProgram (isNatProgram a 0) s ((addP (subP a one) (rArityP tag)).fanout (addP b one))

theorem rTreeStepP_run (s : ℕ × ℕ) (t : CToken) : rTreeStepP.run (s, t) = rTreeStep s t := by
  simp only [rTreeStepP, rTreeStep, ifProgram_run, isNatProgram_run, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, addP_run, subP_run, rArityP_run, constant_run]
  split_ifs <;> simp_all

/-- Each counter grows by at most one; the first is framed twice. -/
theorem rTreeStep_size (s : ℕ × ℕ) (t : CToken) :
    rTreeStateBits.size (rTreeStep s t) ≤ rTreeStateBits.size s + 3 := by
  rw [rTreeStep]
  split
  · omega
  · have har : rArity t.1 ≤ 2 := by unfold rArity; split_ifs <;> decide
    have h₁ : NB.size (s.1 - 1 + rArity t.1) ≤ NB.size s.1 + 1 :=
      (natBitEncoding_size_mono (show s.1 - 1 + rArity t.1 ≤ s.1 + 1 by omega)).trans
        (natBitEncoding_size_succ_le _)
    have h₂ : NB.size (s.2 + 1) ≤ NB.size s.2 + 1 := natBitEncoding_size_succ_le _
    simp only [rTreeStateBits, prodBitEncoding_size]
    omega

/-- The counting fold, as a program. -/
def rTreeFoldP : Program ((ℕ × ℕ) × List CToken) (ℕ × ℕ) (prodBitEncoding rTreeStateBits TB) rTreeStateBits :=
  linFold rTreeStateBits ctokenBits rTreeStepP 0 3 (by
    intro s t
    rw [rTreeStepP_run, zero_mul, Nat.add_zero]
    exact rTreeStep_size s t)

theorem rTreeFoldP_run (s : ℕ × ℕ) (ts : List CToken) : rTreeFoldP.run (s, ts) = ts.foldl rTreeStep s := by
  simp only [rTreeFoldP, linFold_run, rTreeStepP_run]

/-- **The number of the tokens of the first subexpression**, as a program. -/
def rTreeLenP (ts : Program I (List CToken) eI TB) : Program I ℕ eI NB :=
  (projectSecond NB NB).comp (rTreeFoldP.comp ((constant eI rTreeStateBits (1, 0)).fanout ts))

theorem rTreeLenP_run (ts : Program I (List CToken) eI TB) (x : I) : (rTreeLenP ts).run x = rTreeLen (ts.run x) := by
  simp only [rTreeLenP, rTreeLen, Program.comp_run, Program.fanout_run, constant_run, rTreeFoldP_run,
    projectSecond_run]

/-- The encoding of the state of the steps: reversed tokens and the first leaf. -/
abbrev rBaseBits := prodBitEncoding TB NB

/-- **One step on the reversed tokens**, as a program. -/
def rStepP (s : Step) : Program (List CToken × ℕ) (List CToken × ℕ) rBaseBits rBaseBits :=
  let R := projectFirst TB NB
  let o := projectSecond TB NB
  let one := constant rBaseBits NB 1
  let R' := dropP one R
  let k := rTreeLenP R'
  let tag := (projectFirst NB _).comp (getDP (constant rBaseBits NB 0) R noTok)
  ifProgram (isNatProgram tag (stepTag s))
    (if stepRight s then (takeP k R').fanout (addP o (leafToksP (dropP k R'))) else (dropP k R').fanout o)
    ((constant rBaseBits TB []).fanout o)

theorem rStepP_run (s : Step) (st : List CToken × ℕ) : (rStepP s).run st = rStep s st := by
  obtain ⟨R, o⟩ := st
  unfold rStepP rStep
  cases hs : stepRight s <;>
    simp only [ifProgram_run, isNatProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run,
      projectSecond_run, getDP_run, constant_run, takeP_run, dropP_run, addP_run, leafToksP_run, rTreeLenP_run,
      decide_eq_true_eq, ite_true, Bool.false_eq_true, ite_false]

/-- **The steps of a path on the reversed tokens**, as a program. -/
def rBaseP : List Step → Program (List CToken × ℕ) (List CToken × ℕ) rBaseBits rBaseBits
  | [] => Program.identity rBaseBits
  | s :: p => (rBaseP p).comp (rStepP s)

theorem rBaseP_run (p : List Step) (st : List CToken × ℕ) : (rBaseP p).run st = rBase p st := by
  induction p generalizing st with
  | nil => simp [rBaseP, rBase]
  | cons s p ih => simp only [rBaseP, rBase, Program.comp_run, rStepP_run, ih]

end SymPlGH.Paper.Section14Composite
