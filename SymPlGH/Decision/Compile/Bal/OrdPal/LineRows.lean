module

public import SymPlGH.Decision.Compile.Bal.OrdPal.LineTuples
public import SymPlGH.Decision.Compile.Bal.OrdPal.RowTable

/-!
# The row table of the ordinary line

Section 43 (the existence lemma: one starts with no representatives. Whenever a leaf or a row on current
representatives gives a new tuple, add its normalized output `u_a`. The finite tuple bound ends this construction),
with the bound of Lemma 42.3, on the scalar line of Section 43.

* **Depth and plain expressions** (`LeafExpr.depth`, `LeafExpr.Plain`): the depth of a row expression and the
  property of having no scalar multiple.
* **Expressions of the line** (`exprLeaf`, `exprWord`, `exprMat`): an expression of the leaf line read as a leaf
  expression (`toLeaf`), with its word and its flat value; the leaf expression is plain (`plain_toLeaf`), has the same
  depth (`depth_toLeaf`), and its literal value is the flat value (`exprLeaf_val`, from `matE_lineEval`).
* **The rows over representatives** (`rowExpr`): the unit leaf for the empty row, the join and the bend of
  representatives, the palette leaf of a palette row. They are rows of the existence lemma (`rowExpr_mem`), their
  values are the literal values of their expressions (`rowVal_rowExpr`) and their lengths the lengths of their words
  (`rowLen_rowExpr`).
* **A row of the table** (`row_coef`): a vanishing row is the zero coefficient times a representative; otherwise the
  existence lemma writes it as a natural map `B` after a representative, and its value is the flat matrix of `B`
  times the value of the representative (`matE_mul`).
* **The row table** (`exists_ordRowTable`): from the Gram, positivity, projection and tuple hypotheses of the line
  (`ordLine_gram`, `ordLine_pos`, `ordLine_proj`, `ordLine_tuples`), `exists_line_table` gives at most
  `2 · 3^(b (q²)²)` representatives of depth at most that bound, hence of length at most `2^(2 · 3^(b (q²)²)) w`
  (`LineExpr.len_wd_le`), and every row of the table over them is a coefficient times one of them, the coefficient
  being the flat matrix of a map natural for the aggregate detector.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### Depth and plain row expressions -/

namespace SymPlGH.Decision.Spaces.LeafExpr

variable (pf : SymPlGH.Decision.Compile.Bal.OrdPal.PeriodFn)

/-- The depth of a row expression: `0` at the unit and the palette entries. -/
def depth : LeafExpr → ℕ
  | unit => 0
  | pal _ => 0
  | join a b => max a.depth b.depth + 1
  | bend a => a.depth + 1
  | smul _ a => a.depth + 1

/-- A row expression without scalar multiples. -/
def Plain : LeafExpr → Prop
  | unit => True
  | pal _ => True
  | join a b => a.Plain ∧ b.Plain
  | bend a => a.Plain
  | smul _ _ => False

end SymPlGH.Decision.Spaces.LeafExpr

namespace SymPlGH.Decision.Compile.Bal.OrdPal

variable (pf : PeriodFn)

open CategoryTheory MonoidalCategory Matrix Module
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Chains
  OrderedCoordinateMatrix SymPlGH.Decision.Spaces.Fibres
open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Run
open scoped Kronecker

/-! ### Row expressions of the line -/

section Rows

variable {n : ℕ} (N : ℕ) (pw : ℕ → Word Unit) (pv : ∀ k, Word.Mat (scalarAlphabet n).dim .empty (pw k))
  (cup : Word.Mat (scalarAlphabet n).dim .empty (.tensor (.letter ()) (.letter ())))

/-- Converting a line expression to a leaf expression keeps its depth. -/
theorem depth_toLeaf : ∀ {g : Unit} (e : LineExpr (leafLineData N pw pv cup) g),
    (toLeaf N pw pv cup e).depth = e.depth
  | _, .leaf i => by
    simp only [toLeaf, LineExpr.depth, lineLeaf]
    split_ifs <;> rfl
  | _, .join a b => by
    simp only [toLeaf, LeafExpr.depth, LineExpr.depth, depth_toLeaf a, depth_toLeaf b]
  | _, .bend _ a => by
    simp only [toLeaf, LeafExpr.depth, LineExpr.depth, depth_toLeaf a]

/-- Converting a line expression to a leaf expression gives a plain expression. -/
theorem plain_toLeaf : ∀ {g : Unit} (e : LineExpr (leafLineData N pw pv cup) g), (toLeaf N pw pv cup e).Plain
  | _, .leaf i => by
    simp only [toLeaf, lineLeaf]
    split_ifs <;> exact trivial
  | _, .join a b => ⟨plain_toLeaf a, plain_toLeaf b⟩
  | _, .bend _ a => plain_toLeaf a

/-- The unit leaf of the line. -/
def unitLeaf : Σ g, LineExpr (leafLineData N pw pv cup) g := ⟨(), .leaf ⟨0, Nat.zero_lt_succ N⟩⟩

/-- The unit leaf converts to the unit. -/
theorem toLeaf_unitLeaf : toLeaf N pw pv cup (unitLeaf N pw pv cup).2 = .unit := by
  simp [unitLeaf, toLeaf, lineLeaf]

/-- A palette leaf converts to the palette entry. -/
theorem toLeaf_palLeaf {k : ℕ} (hk : k < N) :
    toLeaf N pw pv cup (.leaf (T := leafLineData N pw pv cup) ⟨k + 1, Nat.succ_lt_succ hk⟩) = .pal k := by
  simp [toLeaf, lineLeaf]

/-- The leaf expression of an expression of the line, given with its line. -/
def exprLeaf (x : Σ g, LineExpr (leafLineData N pw pv cup) g) : LeafExpr := toLeaf N pw pv cup x.2

/-- The leaf expression of the unit leaf is the unit. -/
theorem exprLeaf_unitLeaf : exprLeaf N pw pv cup (unitLeaf N pw pv cup) = .unit :=
  toLeaf_unitLeaf N pw pv cup

/-- Every leaf expression is plain. -/
theorem plain_exprLeaf (x : Σ g, LineExpr (leafLineData N pw pv cup) g) : (exprLeaf N pw pv cup x).Plain :=
  plain_toLeaf N pw pv cup x.2

/-- The leaf expression has the depth of the line expression. -/
theorem depth_exprLeaf (x : Σ g, LineExpr (leafLineData N pw pv cup) g) :
    (exprLeaf N pw pv cup x).depth = x.2.depth :=
  depth_toLeaf N pw pv cup x.2

/-- The word of an expression of the line. -/
def exprWord (x : Σ g, LineExpr (leafLineData N pw pv cup) g) : Word Unit := x.2.wd

/-- The flat value of an expression of the line. -/
def exprMat (x : Σ g, LineExpr (leafLineData N pw pv cup) g) :
    Word.Mat (scalarAlphabet n).dim .empty (exprWord N pw pv cup x) :=
  sflat x.2.ev

/-- The expression word has the length of the word of the leaf expression. -/
theorem wlen_exprWord (x : Σ g, LineExpr (leafLineData N pw pv cup) g) :
    wlen (exprWord N pw pv cup x) = wlen ((exprLeaf N pw pv cup x).word pw) :=
  wlen_wd_toLeaf N pw pv cup x.2

variable (c : SheetCode) (reps : List (Σ g, LineExpr (leafLineData (npAt pf c + 1) pw pv cup) g))

/-- The representative `a`, the unit leaf past the list. -/
def repAtAt (a : ℕ) : Σ g, LineExpr (leafLineData (npAt pf c + 1) pw pv cup) g := reps.getD a (unitLeaf (npAt pf c + 1) pw pv cup)

/-- `repAtAt` at the period of the procedure. -/
abbrev repAt := @repAtAt codePeriod

/-- **The expression of a row** over the representatives: the unit leaf for the empty row, the join and the bend of
representatives, the palette leaf of a palette row, and the palette leaf `np c` (the bent self-pairing of `X`) for the
row `capX`. -/
def rowExprAt : ORow → Σ g, LineExpr (leafLineData (npAt pf c + 1) pw pv cup) g
  | .empty => unitLeaf (npAt pf c + 1) pw pv cup
  | .join a b => ⟨(), .join (repAtAt pf pw pv cup c reps a).2 (repAtAt pf pw pv cup c reps b).2⟩
  | .bend a => ⟨(), .bend () (repAtAt pf pw pv cup c reps a).2⟩
  | .pal k => if h : k < npAt pf c then ⟨(), .leaf ⟨k + 1, Nat.succ_lt_succ (Nat.lt_succ_of_lt h)⟩⟩
      else unitLeaf (npAt pf c + 1) pw pv cup
  | .capX => ⟨(), .leaf ⟨npAt pf c + 1, Nat.lt_succ_self _⟩⟩

/-- `rowExprAt` at the period of the procedure. -/
abbrev rowExpr := @rowExprAt codePeriod

/-- The row expression of a palette entry is its leaf. -/
theorem rowExpr_palAt {k : ℕ} (hk : k < npAt pf c) :
    rowExprAt pf pw pv cup c reps (.pal k) = ⟨(), .leaf ⟨k + 1, Nat.succ_lt_succ (Nat.lt_succ_of_lt hk)⟩⟩ := by
  rw [rowExprAt, dite_eq_left hk]

/-- The representative read at an index below the number of representatives is a representative. -/
theorem repAt_memAt {a : ℕ} (ha : a < reps.length) : repAtAt pf pw pv cup c reps a ∈ reps := by
  rw [repAtAt, List.getD_eq_getElem _ _ ha]
  exact List.getElem_mem ha

/-- `repAt_memAt` at the period of the procedure. -/
theorem repAt_mem {n : ℕ} (pw : ℕ → Word Unit) (pv : ∀ k, Word.Mat (scalarAlphabet n).dim .empty (pw k)) (cup : Word.Mat (scalarAlphabet n).dim .empty (.tensor (.letter ()) (.letter ()))) (c : SheetCode) (reps : List (Σ g, LineExpr (leafLineData (np c + 1) pw pv cup) g)) {a : ℕ} (ha : a < reps.length) : repAt pw pv cup c reps a ∈ reps :=
  repAt_memAt codePeriod (n := n) (pw := pw) (pv := pv) (cup := cup) (c := c) (reps := reps) (a := a) (ha := ha)

/-- The rows of a table over the representatives are rows of the existence lemma. -/
theorem rowExpr_memAt {r : ORow} (hr : r ∈ oRowsAt pf c reps.length) :
    rowExprAt pf pw pv cup c reps r ∈ LineExpr.rowsOver reps [()] := by
  simp only [LineExpr.rowsOver, List.mem_append, List.mem_map, List.mem_flatMap]
  cases r with
  | empty => exact Or.inl (Or.inl ⟨⟨0, Nat.zero_lt_succ _⟩, List.mem_finRange _, rfl⟩)
  | join a b =>
    obtain ⟨ha, hb⟩ := mem_oRows_joinAt pf hr
    exact Or.inl (Or.inr ⟨_, repAt_memAt pf pw pv cup c reps ha, _, repAt_memAt pf pw pv cup c reps hb, rfl⟩)
  | bend a =>
    exact Or.inr ⟨(), List.mem_singleton_self _, _, repAt_memAt pf pw pv cup c reps (mem_oRows_bendAt pf hr), rfl⟩
  | pal k =>
    have hk := mem_oRows_palAt pf hr
    rw [rowExpr_palAt pf pw pv cup c reps hk]
    exact Or.inl (Or.inl ⟨⟨k + 1, Nat.succ_lt_succ (Nat.lt_succ_of_lt hk)⟩, List.mem_finRange _, rfl⟩)
  | capX => exact Or.inl (Or.inl ⟨⟨npAt pf c + 1, Nat.lt_succ_self _⟩, List.mem_finRange _, rfl⟩)

/-- `rowExpr_memAt` at the period of the procedure. -/
theorem rowExpr_mem {n : ℕ} (pw : ℕ → Word Unit) (pv : ∀ k, Word.Mat (scalarAlphabet n).dim .empty (pw k)) (cup : Word.Mat (scalarAlphabet n).dim .empty (.tensor (.letter ()) (.letter ()))) (c : SheetCode) (reps : List (Σ g, LineExpr (leafLineData (np c + 1) pw pv cup) g)) {r : ORow} (hr : r ∈ oRows c reps.length) :
    rowExpr pw pv cup c reps r ∈ LineExpr.rowsOver reps [()] :=
  rowExpr_memAt codePeriod (n := n) (pw := pw) (pv := pv) (cup := cup) (c := c) (reps := reps) (r := r) (hr := hr)

variable (Lv : List ℝ) (J : FM)

/-- **The value of a row is the literal value of its expression** (Section 43). -/
theorem rowVal_rowExprAt {r : ORow} (hr : r ∈ oRowsAt pf c reps.length) :
    rowValAt pf c Lv J (fun a => wlen ((exprLeaf (npAt pf c + 1) pw pv cup (repAtAt pf pw pv cup c reps a)).word pw))
        (fun a => ordLeafValAt pf c Lv J pw (exprLeaf (npAt pf c + 1) pw pv cup (repAtAt pf pw pv cup c reps a))) r =
      ordLeafValAt pf c Lv J pw (exprLeaf (npAt pf c + 1) pw pv cup (rowExprAt pf pw pv cup c reps r)) := by
  cases r with
  | empty =>
    show fid 1 = ordLeafValAt pf c Lv J pw (exprLeaf (npAt pf c + 1) pw pv cup (unitLeaf (npAt pf c + 1) pw pv cup))
    rw [exprLeaf_unitLeaf]
    rfl
  | join a b => rfl
  | bend a => rfl
  | pal k =>
    have hk := mem_oRows_palAt pf hr
    rw [rowExpr_palAt pf pw pv cup c reps hk]
    show encValAt pf c Lv J k =
      ordLeafValAt pf c Lv J pw (toLeaf (npAt pf c + 1) pw pv cup (.leaf ⟨k + 1, Nat.succ_lt_succ (Nat.lt_succ_of_lt hk)⟩))
    rw [toLeaf_palLeaf (npAt pf c + 1) pw pv cup (by omega : k < npAt pf c + 1), ordLeafValAt, leafPrim_ltAt pf hk]
  | capX =>
    show capXRow (qOfAt pf c) (palValAt pf c Lv 12) (encValAt pf c Lv J 14) =
      ordLeafValAt pf c Lv J pw (toLeaf (npAt pf c + 1) pw pv cup (.leaf ⟨npAt pf c + 1, Nat.lt_succ_self _⟩))
    rw [toLeaf_palLeaf (npAt pf c + 1) pw pv cup (by omega : npAt pf c < npAt pf c + 1), ordLeafValAt, leafPrim_npAt]

/-- `rowVal_rowExprAt` at the period of the procedure. -/
theorem rowVal_rowExpr {n : ℕ} (pw : ℕ → Word Unit) (pv : ∀ k, Word.Mat (scalarAlphabet n).dim .empty (pw k)) (cup : Word.Mat (scalarAlphabet n).dim .empty (.tensor (.letter ()) (.letter ()))) (c : SheetCode) (reps : List (Σ g, LineExpr (leafLineData (np c + 1) pw pv cup) g)) (Lv : List ℝ) (J : FM) {r : ORow} (hr : r ∈ oRows c reps.length) :
    rowVal c Lv J (fun a => wlen ((exprLeaf (np c + 1) pw pv cup (repAt pw pv cup c reps a)).word pw))
        (fun a => ordLeafVal c Lv J pw (exprLeaf (np c + 1) pw pv cup (repAt pw pv cup c reps a))) r =
      ordLeafVal c Lv J pw (exprLeaf (np c + 1) pw pv cup (rowExpr pw pv cup c reps r)) :=
  rowVal_rowExprAt codePeriod (n := n) (pw := pw) (pv := pv) (cup := cup) (c := c) (reps := reps) (Lv := Lv) (J := J) (r := r) (hr := hr)

/-- **The length of a row is the length of the word of its expression.** -/
theorem rowLen_rowExprAt (hpwl : ∀ k < npAt pf c + 1, wlen (pw k) = leafLenAt pf c k) {r : ORow}
    (hr : r ∈ oRowsAt pf c reps.length) :
    rowLen (fun a => wlen ((exprLeaf (npAt pf c + 1) pw pv cup (repAtAt pf pw pv cup c reps a)).word pw)) r =
      wlen ((exprLeaf (npAt pf c + 1) pw pv cup (rowExprAt pf pw pv cup c reps r)).word pw) := by
  cases r with
  | empty =>
    show 0 = wlen ((exprLeaf (npAt pf c + 1) pw pv cup (unitLeaf (npAt pf c + 1) pw pv cup)).word pw)
    rw [exprLeaf_unitLeaf]
    rfl
  | join a b => rfl
  | bend a =>
    show wlen ((exprLeaf (npAt pf c + 1) pw pv cup (repAtAt pf pw pv cup c reps a)).word pw) + 2 =
      1 + wlen ((exprLeaf (npAt pf c + 1) pw pv cup (repAtAt pf pw pv cup c reps a)).word pw) + 1
    omega
  | pal k =>
    have hk := mem_oRows_palAt pf hr
    rw [rowExpr_palAt pf pw pv cup c reps hk]
    show (encCodes 0 (palSorts k)).length =
      wlen ((toLeaf (npAt pf c + 1) pw pv cup (.leaf ⟨k + 1, Nat.succ_lt_succ (Nat.lt_succ_of_lt hk)⟩)).word pw)
    rw [toLeaf_palLeaf (npAt pf c + 1) pw pv cup (by omega : k < npAt pf c + 1), ← leafLen_ltAt pf hk, ← hpwl k (by omega)]
    rfl
  | capX =>
    show 4 = wlen ((toLeaf (npAt pf c + 1) pw pv cup (.leaf ⟨npAt pf c + 1, Nat.lt_succ_self _⟩)).word pw)
    rw [toLeaf_palLeaf (npAt pf c + 1) pw pv cup (by omega : npAt pf c < npAt pf c + 1), ← leafLen_npAt pf c, ← hpwl (npAt pf c) (by omega)]
    rfl

/-- `rowLen_rowExprAt` at the period of the procedure. -/
theorem rowLen_rowExpr {n : ℕ} (pw : ℕ → Word Unit) (pv : ∀ k, Word.Mat (scalarAlphabet n).dim .empty (pw k)) (cup : Word.Mat (scalarAlphabet n).dim .empty (.tensor (.letter ()) (.letter ()))) (c : SheetCode) (reps : List (Σ g, LineExpr (leafLineData (np c + 1) pw pv cup) g)) (hpwl : ∀ k < np c + 1, wlen (pw k) = leafLen c k) {r : ORow}
    (hr : r ∈ oRows c reps.length) :
    rowLen (fun a => wlen ((exprLeaf (np c + 1) pw pv cup (repAt pw pv cup c reps a)).word pw)) r =
      wlen ((exprLeaf (np c + 1) pw pv cup (rowExpr pw pv cup c reps r)).word pw) :=
  rowLen_rowExprAt codePeriod (n := n) (pw := pw) (pv := pv) (cup := cup) (c := c) (reps := reps) (hpwl := hpwl) (r := r) (hr := hr)

end Rows

/-- A product of flat matrices depends on its sizes only through their values. -/
theorem fmul_eq_of_sizes {r n c r' n' : ℕ} (A B : FM) (hr : r = r') (hn : n = n') :
    fmul r n c A B = fmul r' n' c A B := by
  subst hr hn
  rfl

/-! ### The row table of the line -/

section Table

open SymPlGH.Assembly SymPlGH.FiniteType
open SymPlGH.Evaluation.Ordinary (classLibrary)
open SymPlGH.Evaluation.Ordinary.Palette (LibRep)

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y)) (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1)
  (frt : OrdinaryFRT M) (c : SheetCode) (Lv : List ℝ) (J : FM) (pw : ℕ → Word Unit)
  (pv : ∀ k, Word.Mat (scalarAlphabet L.order).dim .empty (pw k))
  (cup : Word.Mat (scalarAlphabet L.order).dim .empty (.tensor (.letter ()) (.letter ())))
  (ev : Fin ((scalarAlphabet L.order).dim ()) ≃ Fin (qOfAt pf c))
  (hpvl : ∀ k, matE (treeNum ev (pw k)) finOneEquiv.symm (pv k) = leafPrimAt pf c Lv J k)
  (hcupl : matE (treeNum ev (.tensor (.letter ()) (.letter ()))) finOneEquiv.symm cup = palValAt pf c Lv 12)

include hpvl hcupl in
/-- The literal value of an expression of the line is its flat value (`matE_lineEval`). -/
theorem exprLeaf_valAt (x : Σ g, LineExpr (leafLineData (npAt pf c + 1) pw pv cup) g) :
    ordLeafValAt pf c Lv J pw (exprLeaf (npAt pf c + 1) pw pv cup x) =
      matE (treeNum ev (exprWord (npAt pf c + 1) pw pv cup x)) finOneEquiv.symm (exprMat (npAt pf c + 1) pw pv cup x) :=
  (matE_lineEvalAt pf (npAt pf c + 1) pw pv cup c Lv J ev hpvl hcupl x.2).symm

/-- `exprLeaf_valAt` at the period of the procedure. -/
theorem exprLeaf_val {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K} (L : OrdinaryLift fun x y => ι (M x y)) (c : SheetCode) (Lv : List ℝ) (J : FM) (pw : ℕ → Word Unit) (pv : ∀ k, Word.Mat (scalarAlphabet L.order).dim .empty (pw k)) (cup : Word.Mat (scalarAlphabet L.order).dim .empty (.tensor (.letter ()) (.letter ()))) (ev : Fin ((scalarAlphabet L.order).dim ()) ≃ Fin (qOf c)) (hpvl : ∀ k, matE (treeNum ev (pw k)) finOneEquiv.symm (pv k) = leafPrim c Lv J k) (hcupl : matE (treeNum ev (.tensor (.letter ()) (.letter ()))) finOneEquiv.symm cup = palVal c Lv 12) (x : Σ g, LineExpr (leafLineData (np c + 1) pw pv cup) g) :
    ordLeafVal c Lv J pw (exprLeaf (np c + 1) pw pv cup x) =
      matE (treeNum ev (exprWord (np c + 1) pw pv cup x)) finOneEquiv.symm (exprMat (np c + 1) pw pv cup x) :=
  exprLeaf_valAt codePeriod (q := q) (K := K) (ι := ι) (M := M) (L := L) (c := c) (Lv := Lv) (J := J) (pw := pw) (pv := pv) (cup := cup) (ev := ev) (hpvl := hpvl) (hcupl := hcupl) (x := x)

include hpvl hcupl in
/-- **A row of the existence lemma is a row of the table** (the row tests): a vanishing row is the zero coefficient
times a representative, a nonvanishing one a natural map times a representative, read in the row-major numbers. -/
theorem row_coefAt (reps : List (Σ g, LineExpr (leafLineData (npAt pf c + 1) pw pv cup) g)) (hnl : 0 < reps.length)
    (x : Σ g, LineExpr (leafLineData (npAt pf c + 1) pw pv cup) g)
    (hx : x.2.ev = 0 ∨ ∃ r ∈ reps, ∃ (hg : r.1 = x.1)
      (B : (leafLineData (npAt pf c + 1) pw pv cup).ob r.2.wd ⟶ (leafLineData (npAt pf c + 1) pw pv cup).ob x.2.wd),
      (∀ _ : Unit, (liftAggDetector L hdiag scale frt).Natural B) ∧
        r.2.ev ≫ B = eqToHom (congrArg (leafLineData (npAt pf c + 1) pw pv cup).Lo hg) ≫ x.2.ev) :
    ∃ a < reps.length, ∃ C : FM,
      ordLeafValAt pf c Lv J pw (exprLeaf (npAt pf c + 1) pw pv cup x) =
        fmul (qOfAt pf c ^ wlen ((exprLeaf (npAt pf c + 1) pw pv cup x).word pw))
          (qOfAt pf c ^ wlen ((exprLeaf (npAt pf c + 1) pw pv cup (repAtAt pf pw pv cup c reps a)).word pw)) 1 C
          (ordLeafValAt pf c Lv J pw (exprLeaf (npAt pf c + 1) pw pv cup (repAtAt pf pw pv cup c reps a))) ∧
      Boxed (qOfAt pf c ^ wlen ((exprLeaf (npAt pf c + 1) pw pv cup x).word pw))
        (qOfAt pf c ^ wlen ((exprLeaf (npAt pf c + 1) pw pv cup (repAtAt pf pw pv cup c reps a)).word pw)) C ∧
      ∃ (X Y : Word Unit) (B : (⟨X⟩ : BalObj (scalarLetter L.order)) ⟶ ⟨Y⟩),
        wlen X = wlen ((exprLeaf (npAt pf c + 1) pw pv cup (repAtAt pf pw pv cup c reps a)).word pw) ∧
        wlen Y = wlen ((exprLeaf (npAt pf c + 1) pw pv cup x).word pw) ∧
        (liftAggDetector L hdiag scale frt).Natural B ∧ C = matE (treeNum ev Y) (treeNum ev X) (sflat B) := by
  rcases hx with h0 | ⟨r, hr, hg, B, hB, hcomp⟩
  · have hx0 : exprMat (npAt pf c + 1) pw pv cup x = 0 := (congrArg sflat h0).trans sflat_zero
    refine ⟨0, hnl, 0, ?_, fun _ _ _ => rfl, exprWord (npAt pf c + 1) pw pv cup (repAtAt pf pw pv cup c reps 0),
      exprWord (npAt pf c + 1) pw pv cup x, 0, wlen_exprWord (npAt pf c + 1) pw pv cup _, wlen_exprWord (npAt pf c + 1) pw pv cup x,
      DetectorPassage.natural_zero, ?_⟩
    · rw [fmul_zero_left, exprLeaf_valAt pf L c Lv J pw pv cup ev hpvl hcupl x, hx0, matE_zero]
    · rw [sflat_zero, matE_zero]
  · obtain ⟨a, ha, hra⟩ := List.getElem_of_mem hr
    have hrep : repAtAt pf pw pv cup c reps a = r := by rw [repAtAt, List.getD_eq_getElem _ _ ha, hra]
    have he : eqToHom (congrArg (leafLineData (npAt pf c + 1) pw pv cup).Lo hg) = 𝟙 _ := rfl
    have hcomp' : r.2.ev ≫ B = x.2.ev := hcomp.trans (by rw [he]; exact Category.id_comp _)
    let B' : (⟨exprWord (npAt pf c + 1) pw pv cup r⟩ : BalObj (scalarLetter L.order)) ⟶
      ⟨exprWord (npAt pf c + 1) pw pv cup x⟩ := B
    have h1 : sflat B' * exprMat (npAt pf c + 1) pw pv cup r = exprMat (npAt pf c + 1) pw pv cup x :=
      (sflat_comp r.2.ev B).symm.trans (congrArg sflat hcomp')
    have hY := wlen_exprWord (npAt pf c + 1) pw pv cup x
    have hX := wlen_exprWord (npAt pf c + 1) pw pv cup r
    refine ⟨a, ha, matE (treeNum ev (exprWord (npAt pf c + 1) pw pv cup x)) (treeNum ev (exprWord (npAt pf c + 1) pw pv cup r))
      (sflat B'), ?_, ?_, exprWord (npAt pf c + 1) pw pv cup r, exprWord (npAt pf c + 1) pw pv cup x, B', ?_, hY, hB (), rfl⟩
    · rw [hrep, exprLeaf_valAt pf L c Lv J pw pv cup ev hpvl hcupl x, exprLeaf_valAt pf L c Lv J pw pv cup ev hpvl hcupl r,
        ← h1, matE_mul (treeNum ev (exprWord (npAt pf c + 1) pw pv cup x)) (treeNum ev (exprWord (npAt pf c + 1) pw pv cup r))
          finOneEquiv.symm]
      exact fmul_eq_of_sizes _ _ (by rw [hY]) (by rw [hX])
    · rw [hrep]
      exact (boxed_matE _ _ _).mono (by rw [hY]) (by rw [hX])
    · rw [hrep, hX]

/-- `row_coefAt` at the period of the procedure. -/
theorem row_coef {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K} (L : OrdinaryLift fun x y => ι (M x y)) (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1) (frt : OrdinaryFRT M) (c : SheetCode) (Lv : List ℝ) (J : FM) (pw : ℕ → Word Unit) (pv : ∀ k, Word.Mat (scalarAlphabet L.order).dim .empty (pw k)) (cup : Word.Mat (scalarAlphabet L.order).dim .empty (.tensor (.letter ()) (.letter ()))) (ev : Fin ((scalarAlphabet L.order).dim ()) ≃ Fin (qOf c)) (hpvl : ∀ k, matE (treeNum ev (pw k)) finOneEquiv.symm (pv k) = leafPrim c Lv J k) (hcupl : matE (treeNum ev (.tensor (.letter ()) (.letter ()))) finOneEquiv.symm cup = palVal c Lv 12) (reps : List (Σ g, LineExpr (leafLineData (np c + 1) pw pv cup) g)) (hnl : 0 < reps.length)
    (x : Σ g, LineExpr (leafLineData (np c + 1) pw pv cup) g)
    (hx : x.2.ev = 0 ∨ ∃ r ∈ reps, ∃ (hg : r.1 = x.1)
      (B : (leafLineData (np c + 1) pw pv cup).ob r.2.wd ⟶ (leafLineData (np c + 1) pw pv cup).ob x.2.wd),
      (∀ _ : Unit, (liftAggDetector L hdiag scale frt).Natural B) ∧
        r.2.ev ≫ B = eqToHom (congrArg (leafLineData (np c + 1) pw pv cup).Lo hg) ≫ x.2.ev) :
    ∃ a < reps.length, ∃ C : FM,
      ordLeafVal c Lv J pw (exprLeaf (np c + 1) pw pv cup x) =
        fmul (qOf c ^ wlen ((exprLeaf (np c + 1) pw pv cup x).word pw))
          (qOf c ^ wlen ((exprLeaf (np c + 1) pw pv cup (repAt pw pv cup c reps a)).word pw)) 1 C
          (ordLeafVal c Lv J pw (exprLeaf (np c + 1) pw pv cup (repAt pw pv cup c reps a))) ∧
      Boxed (qOf c ^ wlen ((exprLeaf (np c + 1) pw pv cup x).word pw))
        (qOf c ^ wlen ((exprLeaf (np c + 1) pw pv cup (repAt pw pv cup c reps a)).word pw)) C ∧
      ∃ (X Y : Word Unit) (B : (⟨X⟩ : BalObj (scalarLetter L.order)) ⟶ ⟨Y⟩),
        wlen X = wlen ((exprLeaf (np c + 1) pw pv cup (repAt pw pv cup c reps a)).word pw) ∧
        wlen Y = wlen ((exprLeaf (np c + 1) pw pv cup x).word pw) ∧
        (liftAggDetector L hdiag scale frt).Natural B ∧ C = matE (treeNum ev Y) (treeNum ev X) (sflat B) :=
  row_coefAt codePeriod (q := q) (K := K) (ι := ι) (M := M) (L := L) (hdiag := hdiag) (scale := scale) (frt := frt) (c := c) (Lv := Lv) (J := J) (pw := pw) (pv := pv) (cup := cup) (ev := ev) (hpvl := hpvl) (hcupl := hcupl) (reps := reps) (hnl := hnl) (x := x) (hx := hx)

include hpvl hcupl in
/-- **The row table of the ordinary line** (the existence lemma of Section 43 with the bound of Lemma 42.3): at most
`2 · 3^(b (q²)²)` leaf expressions, plain and of depth at most that bound, such that every row of the table over them
(the empty state, the joins and bends of leaves, the palette states, the bent self-pairing of `X`) is a coefficient
times one leaf, the coefficient
being the flat matrix of a map natural for the aggregate detector. -/
theorem exists_ordRowTableAt [CharZero K] [FiniteDimensional ℚ K]
    (hpv : ∀ k, LibRep (classLibrary L) (X := .empty) (Y := pw k) (pv k))
    (hcup : LibRep (classLibrary L) (X := .empty) (Y := .tensor (.letter ()) (.letter ())) cup)
    (hpwl : ∀ k < npAt pf c + 1, wlen (pw k) = leafLenAt pf c k)
    {w : ℕ} (hw : 2 ≤ w) (hpww : ∀ k < npAt pf c + 1, wlen (pw k) ≤ w) :
    ∃ (nl : ℕ) (e : ℕ → LeafExpr) (leaf : ORow → ℕ) (coef : ORow → FM),
      nl ≤ 2 * 3 ^ (finrank ℚ K * (L.order ^ 2) ^ 2) ∧
      (∀ b < nl, (e b).Plain ∧ (e b).depth ≤ 2 * 3 ^ (finrank ℚ K * (L.order ^ 2) ^ 2) ∧
        wlen ((e b).word pw) ≤ 2 ^ (2 * 3 ^ (finrank ℚ K * (L.order ^ 2) ^ 2)) * w) ∧
      ∀ r ∈ oRowsAt pf c nl, leaf r < nl ∧
        rowValAt pf c Lv J (fun a => wlen ((e a).word pw)) (fun a => ordLeafValAt pf c Lv J pw (e a)) r =
          fmul (qOfAt pf c ^ rowLen (fun a => wlen ((e a).word pw)) r) (qOfAt pf c ^ wlen ((e (leaf r)).word pw)) 1 (coef r)
            (ordLeafValAt pf c Lv J pw (e (leaf r))) ∧
        Boxed (qOfAt pf c ^ rowLen (fun a => wlen ((e a).word pw)) r) (qOfAt pf c ^ wlen ((e (leaf r)).word pw)) (coef r) ∧
        ∃ (X Y : Word Unit) (B : (⟨X⟩ : BalObj (scalarLetter L.order)) ⟶ ⟨Y⟩),
          wlen X = wlen ((e (leaf r)).word pw) ∧ wlen Y = rowLen (fun a => wlen ((e a).word pw)) r ∧
          (liftAggDetector L hdiag scale frt).Natural B ∧ coef r = matE (treeNum ev Y) (treeNum ev X) (sflat B) := by
  classical
  obtain ⟨reps, hlen, hreps, hrows⟩ := exists_line_table (fun _ : Unit => liftAggDetector L hdiag scale frt)
    (leafLineData (npAt pf c + 1) pw pv cup) (2 * 3 ^ (finrank ℚ K * (L.order ^ 2) ^ 2)) [()]
    (ordLine_gram (npAt pf c + 1) pw pv cup) (ordLine_pos (npAt pf c + 1) pw pv cup)
    (ordLine_proj L hdiag scale frt (npAt pf c + 1) pw pv cup hpv hcup)
    (ordLine_tuples L hdiag scale frt (npAt pf c + 1) pw pv cup hpv hcup)
  have hempty : ORow.empty ∈ oRowsAt pf c reps.length := List.mem_cons_self
  have hnl : 0 < reps.length := by
    rcases hrows _ (rowExpr_memAt pf pw pv cup c reps hempty) with h0 | ⟨r, hr, -⟩
    · exfalso
      have h1 := exprLeaf_valAt pf L c Lv J pw pv cup ev hpvl hcupl (unitLeaf (npAt pf c + 1) pw pv cup)
      have h2 : exprMat (npAt pf c + 1) pw pv cup (unitLeaf (npAt pf c + 1) pw pv cup) = 0 := (congrArg sflat h0).trans sflat_zero
      rw [exprLeaf_unitLeaf, h2, matE_zero] at h1
      have h3 := congrFun (congrFun h1 0) 0
      simp [ordLeafValAt, fid] at h3
    · exact List.length_pos_of_mem hr
  have key := fun (r : ORow) (hr : r ∈ oRowsAt pf c reps.length) =>
    row_coefAt pf L hdiag scale frt c Lv J pw pv cup ev hpvl hcupl reps hnl (rowExprAt pf pw pv cup c reps r)
      (hrows _ (rowExpr_memAt pf pw pv cup c reps hr))
  choose! leaf hleaf coef hval hbox hnat using key
  refine ⟨reps.length, fun a => exprLeaf (npAt pf c + 1) pw pv cup (repAtAt pf pw pv cup c reps a), leaf, coef, hlen,
    fun b hb => ?_, fun r hr => ?_⟩
  · obtain ⟨hd, -⟩ := hreps _ (repAt_memAt pf pw pv cup c reps hb)
    have hdep : (exprLeaf (npAt pf c + 1) pw pv cup (repAtAt pf pw pv cup c reps b)).depth ≤
        2 * 3 ^ (finrank ℚ K * (L.order ^ 2) ^ 2) := (depth_exprLeaf (npAt pf c + 1) pw pv cup _).trans_le hd
    refine ⟨plain_exprLeaf (npAt pf c + 1) pw pv cup _, hdep, ?_⟩
    have hl := LineExpr.len_wd_le (T := leafLineData (npAt pf c + 1) pw pv cup) wlen hw
      (fun i => by
        show wlen ((lineLeaf (npAt pf c + 1) i).word pw) ≤ w
        unfold lineLeaf
        split_ifs with h
        · exact Nat.zero_le _
        · exact hpww _ (by omega))
      (fun _ _ => rfl) (fun _ a => by show 1 + wlen a + 1 = wlen a + 2; omega) (repAtAt pf pw pv cup c reps b).2
    rw [← depth_exprLeaf (npAt pf c + 1) pw pv cup] at hl
    calc wlen ((exprLeaf (npAt pf c + 1) pw pv cup (repAtAt pf pw pv cup c reps b)).word pw)
        = wlen (exprWord (npAt pf c + 1) pw pv cup (repAtAt pf pw pv cup c reps b)) := (wlen_exprWord (npAt pf c + 1) pw pv cup _).symm
      _ ≤ 2 ^ (exprLeaf (npAt pf c + 1) pw pv cup (repAtAt pf pw pv cup c reps b)).depth * w := hl
      _ ≤ 2 ^ (2 * 3 ^ (finrank ℚ K * (L.order ^ 2) ^ 2)) * w :=
        Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num) hdep)
  · refine ⟨hleaf r hr, ?_, ?_, ?_⟩
    · rw [rowVal_rowExprAt pf pw pv cup c reps Lv J hr, rowLen_rowExprAt pf pw pv cup c reps hpwl hr]
      exact hval r hr
    · rw [rowLen_rowExprAt pf pw pv cup c reps hpwl hr]
      exact hbox r hr
    · rw [rowLen_rowExprAt pf pw pv cup c reps hpwl hr]
      exact hnat r hr

end Table

end SymPlGH.Decision.Compile.Bal.OrdPal
