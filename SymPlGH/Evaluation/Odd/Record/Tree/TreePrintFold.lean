module

public import SymPlGH.Evaluation.Odd.Record.Tree.TreePrintVPrime
public import SymPlGH.Evaluation.Odd.Record.PostfixLabels

/-!
# The coded trees by a stack reading of the tokens

Lemma 15.24 (the two trees are printed in polynomial time).

The coded trees of an expression (`treeFlat`, `cupTreeFlat`) are computed by reading its postfix tokens,
each with its label symbols (`Expr.postLabels`), with a stack. An entry of the stack is the output
word, the code of the top label, the descriptor, the coded tree and the coded cup tree
(`PEntry`, `pentryOf`). A leaf token pushes its entry, a tensor token joins the two last entries,
and a composition token applies the step of one factor to the coded tree of the other
(`printStep`, `foldl_printStep`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open DTree

/-- An entry of the printing stack: the output word, the top label code, the descriptor, the coded
tree and the coded cup tree. -/
abbrev PEntry := List ℕ × (ℕ × (PDesc × (Option (List ℕ × List ℕ) × Option (List ℕ × List ℕ))))

/-- The default entry. -/
def pdflt : PEntry := ([], (0, ((0, []), (none, none))))

variable (T : PTables)

/-- The coded tree of a state. -/
def stateFT (k g : ℕ) : List ℕ × List ℕ :=
  ((2 * T.kgN 2 k g + 1) :: (canonN (T.outLetters k)).map (2 * ·), canonN (T.outLetters k))

/-- **The tree of a juxtaposition**, when the labels compose. -/
def pairFT (c : ℕ) (f g : PEntry) : Option (List ℕ × List ℕ) :=
  if T.mulNat f.2.1 g.2.1 = c then
    match f.2.2.2.1, g.2.2.2.1 with
    | some A, some A' => some (1 :: (A.1 ++ A'.1), A.2 ++ A'.2)
    | _, _ => none
  else none

/-- **The tree of a composition**: the step of the right factor on the tree of the left. -/
def compFT (c : ℕ) (f g : PEntry) : Option (List ℕ × List ℕ) :=
  if T.mulNat g.2.1 f.2.1 = c then f.2.2.2.1.bind fun A => stepFlat T A g.2.2.1 else none

/-- **The cup tree of a composition**: the step of the left factor on the cup tree of the right. -/
def compCup (c : ℕ) (f g : PEntry) : Option (List ℕ × List ℕ) :=
  if T.mulNat g.2.1 f.2.1 = c then g.2.2.2.2.bind fun A => cupStepFlat T A f.2.2.1 else none

/-- **One token of the printing stack.** -/
def printStep (st : List PEntry) (tl : ExprToken × List ℕ) : List PEntry :=
  if tl.1.1 = 3 then
    ((st[0]?.getD pdflt).1, (tl.2.getD 0 0, ((3, []),
      (compFT T (tl.2.getD 0 0) (st[1]?.getD pdflt) (st[0]?.getD pdflt),
        compCup T (tl.2.getD 0 0) (st[1]?.getD pdflt) (st[0]?.getD pdflt))))) :: st.drop 2
  else if tl.1.1 = 4 then
    ((st[1]?.getD pdflt).1 ++ (st[0]?.getD pdflt).1, (tl.2.getD 0 0,
      (tensD (tl.2.getD 0 0) (st[1]?.getD pdflt).2.2.1 (st[0]?.getD pdflt).2.2.1,
        (pairFT T (tl.2.getD 0 0) (st[1]?.getD pdflt) (st[0]?.getD pdflt), none)))) :: st.drop 2
  else if tl.1.1 = 0 then
    (T.outLetters (tl.1.2.getD 0 0), (tl.2.getD 0 0, ((0, [tl.1.2.getD 0 0, tl.2.getD 0 0]),
      (some (stateFT T (tl.1.2.getD 0 0) (tl.2.getD 0 0)), none)))) :: st
  else if tl.1.1 = 1 then
    (tl.1.2, (tl.2.getD 0 0, ((1, [tl.1.2.length, tl.2.getD 0 0]),
      (none, if tl.2.getD 0 0 = T.one then some ([3, 0], [0]) else none)))) :: st
  else
    (tl.1.2, (tl.2.getD 0 0, ((2, [tl.1.2.getD 0 0, tl.2.getD 0 0, tl.2.getD 1 0]), (none, none)))) :: st

namespace RecordDatum

variable {L : PlanarCounting.Statement.ExactFieldPresentation} (R : RecordDatum L) {d : ℕ}
  (code : R.Perms ↪ Fin d)

/-- **The entry of an expression.** -/
def pentryOf {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) : PEntry :=
  (v.map Fin.val, (R.topP code e ℓ, (R.descP code e ℓ, (R.treeFlat T code e ℓ, R.cupTreeFlat T code e ℓ))))

variable {R T}

/-- **The stack reading pushes the entry of an expression.** -/
theorem foldl_printStep (hout : ∀ k : Fin R.signature.coupons,
      T.outLetters k.val = (R.signature.output k).map Fin.val)
    (hr : ∀ a, R.readerCount a ≤ d) :
    ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v) (ℓ : Expr.Labels R.Perms R.readerCount e)
      (st : List PEntry),
      (e.tokens.zip (Expr.postLabels code hr e ℓ)).foldl (printStep T) st = R.pentryOf T code e ℓ :: st
  | _, _, .coupon k, g, st => by
    simp [Expr.tokens, Expr.postLabels, printStep, pentryOf, treeFlat, cupTreeFlat, descP, topP, topLabel,
      stateFT, hout]
  | _, _, .id w, g, st => by
    simp [Expr.tokens, Expr.postLabels, printStep, pentryOf, treeFlat, cupTreeFlat, descP, topP, topLabel]
  | _, _, .read a, ℓ, st => by
    simp [Expr.tokens, Expr.postLabels, printStep, pentryOf, treeFlat, cupTreeFlat, descP, topP, topLabel,
      Expr.readerLetter]
  | _, _, .comp f g, ℓ, st => by
    have hf := (Expr.prefix_align code hr f ℓ.2.1 0).2.2.1
    have hg := (Expr.prefix_align code hr g ℓ.2.2 0).2.2.1
    simp only [Expr.tokens, Expr.postLabels]
    rw [List.zip_append (by simp [hf, hg]), List.zip_append hf.symm, List.foldl_append, List.foldl_append,
      foldl_printStep hout hr f ℓ.2.1 st, foldl_printStep hout hr g ℓ.2.2]
    simp only [List.zip_cons_cons, List.zip_nil_right, List.foldl_cons, List.foldl_nil]
    rfl
  | _, _, .tensor f g, ℓ, st => by
    have hf := (Expr.prefix_align code hr f ℓ.2.1 0).2.2.1
    have hg := (Expr.prefix_align code hr g ℓ.2.2 0).2.2.1
    simp only [Expr.tokens, Expr.postLabels]
    rw [List.zip_append (by simp [hf, hg]), List.zip_append hf.symm, List.foldl_append, List.foldl_append,
      foldl_printStep hout hr f ℓ.2.1 st, foldl_printStep hout hr g ℓ.2.2]
    simp only [List.zip_cons_cons, List.zip_nil_right, List.foldl_cons, List.foldl_nil]
    unfold pentryOf
    rw [List.map_append]
    rfl

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
