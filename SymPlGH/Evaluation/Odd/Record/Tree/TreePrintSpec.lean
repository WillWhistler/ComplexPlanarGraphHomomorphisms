module

public import SymPlGH.Evaluation.Odd.Record.Tree.TreePrintCodes
public import SymPlGH.Evaluation.Odd.Record.Tree.TreeVerticesFold

/-!
# The coded trees of an expression

Theorem 15.20 (the two trees are printed in polynomial time),
Lemma 15.18 and Theorem 15.20.

The distributed trees of a tree state (`treeOf`) and of a cap system (`cupTreeOf`) are computed on
numbers: a tree is its flat word of numbered tokens with the numbers of its position types
(`codeA`). Label conditions are tested on the codes of the labels by a multiplication table
(`PTables`). The descriptor of an expression (`descP`) records the shape and labels of a step
`id_l ⊗ X ⊗ id_r`. The coded trees `treeFlat` and `cupTreeFlat` follow the recursions of `treeOf` and
`cupTreeOf`; on tree states without grows and on cap systems they are the codes of these trees
(`treeFlat_eq`, `cupTreeFlat_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open DTree

/-- **The tables of the tree printer**: those of the vertex reading, the input letters of the
coupons, a multiplication and an inverse on label codes, the code of the unit, the numbers of
letters and coupons, and the number of reader slots of each letter. -/
structure PTables extends TreeFold.XTables where
  inTable : List (List ℕ)
  mulKeys : List (ℕ × ℕ)
  mulVal : ℕ × ℕ → ℕ
  invKeys : List ℕ
  invVal : ℕ → ℕ
  one : ℕ
  nL : ℕ
  nC : ℕ
  rcTable : List ℕ

namespace PTables

variable (T : PTables)

/-- The input letters of a coupon code. -/
def inLetters (k : ℕ) : List ℕ := T.inTable.getD k []

/-- The number of reader slots of a letter code. -/
def rcNat (a : ℕ) : ℕ := T.rcTable.getD a 0

/-- The product of two label codes. -/
def mulNat (a b : ℕ) : ℕ := if (a, b) ∈ T.mulKeys then T.mulVal (a, b) else 0

/-- The inverse of a label code. -/
def invNat (a : ℕ) : ℕ := if a ∈ T.invKeys then T.invVal a else 0

/-- The number of a twist node with twist code `h` over a position of type `o`. -/
def twistN (h o : ℕ) : ℕ := 6 + 8 * (o + (T.nL + 1) * h)

/-- The number of a node with tag `t`, coupon `k` and label code `g`. -/
def kgN (t k g : ℕ) : ℕ := t + 8 * (k + T.nC * g)

/-- The number of a reader node. -/
def readN (a i : ℕ) : ℕ := 5 + 8 * (a + T.nL * i)

end PTables

/-- A descriptor: a tag and its numbers. -/
abbrev PDesc := ℕ × List ℕ

/-- **The descriptor of a tensor product** with label code `c`: `5` for `id_l ⊗ coupon`, `6` for
`id_l ⊗ read`, `7` and `8` for these followed by `⊗ id_r`, `4` otherwise. -/
def tensD (c : ℕ) (df dg : PDesc) : PDesc :=
  if df.1 = 1 ∧ dg.1 = 0 then (5, [df.2.getD 0 0, dg.2.getD 0 0, c, df.2.getD 1 0, dg.2.getD 1 0])
  else if df.1 = 1 ∧ dg.1 = 2 then
    (6, [df.2.getD 0 0, dg.2.getD 0 0, c, df.2.getD 1 0, dg.2.getD 1 0, dg.2.getD 2 0])
  else if df.1 = 5 ∧ dg.1 = 1 then (7, df.2 ++ [c, dg.2.getD 1 0])
  else if df.1 = 6 ∧ dg.1 = 1 then (8, df.2 ++ [c, dg.2.getD 1 0])
  else (4, [])

variable (T : PTables)

/-- **The step of a coded tree** at a descriptor (`stepTree`). -/
def stepFlat (A : List ℕ × List ℕ) (d : PDesc) : Option (List ℕ × List ℕ) :=
  if d.1 = 7 then
    if d.2.getD 3 0 = T.one ∧ d.2.getD 6 0 = T.one ∧ T.mulNat (d.2.getD 3 0) (d.2.getD 4 0) = d.2.getD 2 0 ∧
        T.mulNat (d.2.getD 2 0) (d.2.getD 6 0) = d.2.getD 5 0 then
      if T.inLetters (d.2.getD 1 0) = [] then
        some (substFTN (T.twistN (d.2.getD 4 0)) (afterLetterN (d.2.getD 0 0) A.2)
          (T.kgN 7 (d.2.getD 1 0) (d.2.getD 4 0)) (canonN (T.outLetters (d.2.getD 1 0))) A)
      else
        some (substFTN (T.twistN (d.2.getD 4 0)) (letterPosN (d.2.getD 0 0) A.2)
          (T.kgN 3 (d.2.getD 1 0) (d.2.getD 4 0)) (canonN (T.outLetters (d.2.getD 1 0))) A)
    else none
  else if d.1 = 8 then
    if d.2.getD 3 0 = T.one ∧ d.2.getD 7 0 = T.one ∧ T.mulNat (d.2.getD 3 0) (d.2.getD 4 0) = d.2.getD 2 0 ∧
        T.mulNat (d.2.getD 2 0) (d.2.getD 7 0) = d.2.getD 6 0 ∧ d.2.getD 4 0 = T.one then
      some (substFTN (T.twistN T.one) (letterPosN (d.2.getD 0 0) A.2)
        (T.readN (d.2.getD 1 0) (d.2.getD 5 0)) (canonN [d.2.getD 1 0]) A)
    else none
  else none

/-- **The step of a coded cup tree** at a descriptor (`cupStep`). -/
def cupStepFlat (A : List ℕ × List ℕ) (d : PDesc) : Option (List ℕ × List ℕ) :=
  if d.1 = 7 ∧ d.2.getD 3 0 = T.one ∧ d.2.getD 6 0 = T.one ∧
      T.mulNat (d.2.getD 3 0) (d.2.getD 4 0) = d.2.getD 2 0 ∧
      T.mulNat (d.2.getD 2 0) (d.2.getD 6 0) = d.2.getD 5 0 then
    some (substFTN (T.twistN (T.invNat (d.2.getD 4 0))) (2 * d.2.getD 0 0)
      (T.kgN 4 (d.2.getD 1 0) (d.2.getD 4 0)) (canonN (T.inLetters (d.2.getD 1 0))) A)
  else none

namespace RecordDatum

variable {L : PlanarCounting.Statement.ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws)
  {d : ℕ} (pc : R.Perms → Fin d)

/-- **The descriptor of an expression.** -/
def descP : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v),
    Expr.Labels R.Perms R.readerCount e → PDesc
  | _, _, .coupon k, g => (0, [k.val, (pc g).val])
  | _, _, .id w, g => (1, [w.length, (pc g).val])
  | _, _, .read a, ℓ => (2, [a.val, (pc ℓ.1).val, ℓ.2.val])
  | _, _, .comp _ _, _ => (3, [])
  | _, _, .tensor f g, ℓ => tensD (pc ℓ.1).val (descP f ℓ.2.1) (descP g ℓ.2.2)

/-- The code of the top label. -/
def topP {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) : ℕ := (pc (R.topLabel e ℓ)).val

/-- **The coded tree of an expression** (`treeOf` in numbers). -/
def treeFlat : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v),
    Expr.Labels R.Perms R.readerCount e → Option (List ℕ × List ℕ)
  | _, _, .coupon k, g =>
      some ((2 * T.kgN 2 k.val (pc g).val + 1) :: (canonN (T.outLetters k.val)).map (2 * ·),
        canonN (T.outLetters k.val))
  | _, _, .tensor s s', ℓ =>
      if T.mulNat (R.topP pc s ℓ.2.1) (R.topP pc s' ℓ.2.2) = (pc ℓ.1).val then
        match treeFlat s ℓ.2.1, treeFlat s' ℓ.2.2 with
        | some A, some A' => some (1 :: (A.1 ++ A'.1), A.2 ++ A'.2)
        | _, _ => none
      else none
  | _, _, .comp s B, ℓ =>
      if T.mulNat (R.topP pc B ℓ.2.2) (R.topP pc s ℓ.2.1) = (pc ℓ.1).val then
        (treeFlat s ℓ.2.1).bind fun A => stepFlat T A (R.descP pc B ℓ.2.2)
      else none
  | _, _, _, _ => none

/-- **The coded cup tree of an expression** (`cupTreeOf` in numbers). -/
def cupTreeFlat : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v),
    Expr.Labels R.Perms R.readerCount e → Option (List ℕ × List ℕ)
  | _, _, .id _, g => if (pc g).val = T.one then some ([3, 0], [0]) else none
  | _, _, .comp B rest, ℓ =>
      if T.mulNat (R.topP pc rest ℓ.2.2) (R.topP pc B ℓ.2.1) = (pc ℓ.1).val then
        (cupTreeFlat rest ℓ.2.2).bind fun A => cupStepFlat T A (R.descP pc B ℓ.2.1)
      else none
  | _, _, _, _ => none

/-- The codes of a tree with its position types. -/
def codeA (A : DTree (DNode R) × List (Option (Fin R.letters))) : List ℕ × List ℕ :=
  ((flatOf A.1 A.2).map (R.tokCode pc), A.2.map R.ocode)

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
