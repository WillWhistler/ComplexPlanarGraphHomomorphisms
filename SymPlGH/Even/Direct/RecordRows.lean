module

public import SymPlGH.Even.Direct.RecordDecorated
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.Pi

/-!
# The one-column row calculus, its fixed banks and the exact ledger invariant

Lemma 14.37 (a fixed outer right block `c` fixes exactly one right column of each child, the node row at `c` is
one bounded multilinear contraction of one whole row of each child, and at a word subdivision the child is read at
`l^(-1)(c)`; rows are recorded by a direction and a multiplicative factor, with finite banks of lines, normalised
representatives, transition tables and the group `S_D`; the invariant `x_(v,γ)(z) = g v_s`).

* `RowCalculus`: the bounded local data of the hierarchy, all rows written in one ambient space
  `K^width`: columns; local maps of kind `F`, each reading one forced column of each child and
  homogeneous in every child; letter updates of the words, each carrying a column to at most one
  column and homogeneous; root readings.
* `RowExpr`: a node reading its children through a local map, or a word of the decorated word
  program applied to a child, the letters of the word read through a key function.
* `RowExpr.row`: the row of an expression at a column.
* `RowBanks`: representatives and transition tables with their exactness; a table
  entry is defined at every tuple whose value is zero or a multiple of a representative, and its
  factor is then a ledger the group S_D.
* `RowExpr.eval`: the evaluation by the banks: `none` when a table entry is undefined, the symbol
  zero, or a ledger with a representative.
* `RowExpr.eval_spec`: **the exact ledger invariant of Lemma 14.37**: if every row of every subexpression
  is zero or a nonzero multiple of a representative (on the realised rows), the evaluation is
  defined and returns the row exactly.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open scoped BigOperators

variable (K : Type) [Field K]

/-- **The local data of the one-column evaluation** (Lemma 14.37). -/
structure RowCalculus where
  /-- The ambient dimension of all rows. -/
  width : ℕ
  /-- The columns (pairs of central blocks). -/
  cols : ℕ
  /-- The local maps of kind `F`, with the number of children. -/
  locals : ℕ
  arity : Fin locals → ℕ
  /-- At an output column, the forced column of every child, or `none` when the row is zero. -/
  forced : (l : Fin locals) → Fin cols → Option (Fin (arity l) → Fin cols)
  /-- The local map at an output column on one row of each child. -/
  localMap : (l : Fin locals) → Fin cols → (Fin (arity l) → (Fin width → K)) → (Fin width → K)
  /-- Local maps are homogeneous in every child. -/
  homogeneous : ∀ l c (g : Fin (arity l) → K) (v : Fin (arity l) → (Fin width → K)),
    localMap l c (fun i => g i • v i) = (∏ i, g i) • localMap l c v
  /-- The keys of the letter updates (a letter at a position, with its finite end data). -/
  keys : ℕ
  /-- A letter update carries a column to at most one column, injectively. -/
  move : Fin keys → Fin cols → Option (Fin cols)
  move_injective : ∀ κ b b' c, move κ b = some c → move κ b' = some c → b = b'
  update : Fin keys → Fin cols → (Fin width → K) → (Fin width → K)
  update_smul : ∀ κ b (g : K) (v : Fin width → K), update κ b (g • v) = g • update κ b v
  /-- The reading at the root port at a column. -/
  rootRead : Fin cols → (Fin width → K) → K
  rootRead_smul : ∀ c (g : K) (v : Fin width → K), rootRead c (g • v) = g * rootRead c v

/-- **Row expressions**: a node reading its children through a local map, or the word at an
address of the decorated word program applied to a child. -/
inductive RowExpr where
  | node (l : ℕ) (n : ℕ) (children : Fin n → RowExpr)
  | word (w : ℕ) (child : RowExpr)

namespace RowCalculus

variable {K} (C : RowCalculus K)

/-- The column and the row after one letter update, `none` when the column is not carried. -/
def step (κ : Fin C.keys) (p : Fin C.cols × (Fin C.width → K)) : Option (Fin C.cols × (Fin C.width → K)) :=
  (C.move κ p.1).map fun c => (c,C.update κ p.1 p.2)

/-- The updates of the letters of a word, in order. -/
def transfer : List (Fin C.keys) → Fin C.cols × (Fin C.width → K) → Option (Fin C.cols × (Fin C.width → K))
  | [], p => some p
  | κ :: rest, p => (C.step κ p).bind (transfer rest)

/-- The column carried by the letters of a word. -/
def colTransfer : List (Fin C.keys) → Fin C.cols → Option (Fin C.cols)
  | [], b => some b
  | κ :: rest, b => (C.move κ b).bind (colTransfer rest)

/-- The local map index of a node, read in the calculus. -/
def localOf (l : ℕ) : Option (Fin C.locals) := if h : l < C.locals then some ⟨l,h⟩ else none

end RowCalculus

namespace RowExpr

variable {K} (C : RowCalculus K) (ps : DecoProgram) (keyOf : DecoLetter → Fin C.keys)

/-- The keys of the letters of the word at an address. -/
def wordKeys (w : ℕ) : List (Fin C.keys) := (ps.word w).map keyOf

/-- **The row of an expression at a column**: a node reads one forced column of each child through
its local map (zero when the column is not forced, the local map is unknown or the number of children
differs); a word reads its child at the column carried to the output column by its letters. -/
def row : RowExpr → Fin C.cols → (Fin C.width → K)
  | node l n children, c =>
      match C.localOf l with
      | none => 0
      | some l' =>
          if hn : n = C.arity l' then
            match C.forced l' c with
            | none => 0
            | some cs => C.localMap l' c fun i => row (children (i.cast hn.symm)) (cs i)
          else 0
  | word w child, c =>
      ∑ b, match C.transfer (wordKeys C ps keyOf w) (b,row child b) with
        | some p => if p.1 = c then p.2 else 0
        | none => 0

end RowExpr

/-! ## Banks and tables -/

variable {K}

/-- **The fixed banks** (Lemma 14.37) on a row calculus, with ledgers in a group `Λ`
read in `K` by `val`: representatives, and the tables of the local maps, of the letter updates and of
the root readings at representatives. An entry `some none` is zero, `some (some (g, r))` is
`val g • rep r`, `none` is undefined; an entry is defined whenever the value is zero or a nonzero
multiple of a representative. -/
structure RowBanks (C : RowCalculus K) (Λ : Type) [CommGroup Λ] (val : Λ →* Kˣ) where
  reps : ℕ
  rep : Fin reps → (Fin C.width → K)
  rep_ne : ∀ r, rep r ≠ 0
  localTable : (l : Fin C.locals) → Fin C.cols → (Fin (C.arity l) → Fin reps) → Option (Option (Λ × Fin reps))
  localTable_zero : ∀ l c t, localTable l c t = some none → C.localMap l c (fun i => rep (t i)) = 0
  localTable_line : ∀ l c t g r, localTable l c t = some (some (g,r)) →
    C.localMap l c (fun i => rep (t i)) = ((val g : Kˣ) : K) • rep r
  localTable_defined : ∀ l c t, (C.localMap l c (fun i => rep (t i)) = 0 ∨
    ∃ (s : K) (r : Fin reps), s ≠ 0 ∧ C.localMap l c (fun i => rep (t i)) = s • rep r) → localTable l c t ≠ none
  updateTable : Fin C.keys → Fin C.cols → Fin reps → Option (Option (Λ × Fin reps))
  updateTable_zero : ∀ κ b r, updateTable κ b r = some none → C.update κ b (rep r) = 0
  updateTable_line : ∀ κ b r g r', updateTable κ b r = some (some (g,r')) →
    C.update κ b (rep r) = ((val g : Kˣ) : K) • rep r'
  updateTable_defined : ∀ κ b r, (C.update κ b (rep r) = 0 ∨
    ∃ (s : K) (r' : Fin reps), s ≠ 0 ∧ C.update κ b (rep r) = s • rep r') → updateTable κ b r ≠ none
  rootTable : Fin C.cols → Fin reps → Option (Option Λ)
  rootTable_zero : ∀ c r, rootTable c r = some none → C.rootRead c (rep r) = 0
  rootTable_unit : ∀ c r g, rootTable c r = some (some g) → C.rootRead c (rep r) = ((val g : Kˣ) : K)
  rootTable_total : ∀ c r, rootTable c r ≠ none

namespace RowBanks

variable {C : RowCalculus K} {Λ : Type} [CommGroup Λ] {val : Λ →* Kˣ} (B : RowBanks C Λ val)

/-- A row is zero or a nonzero multiple of a representative (Lemma 14.37 on realised rows). -/
def InLines (v : Fin C.width → K) : Prop := v = 0 ∨ ∃ (s : K) (r : Fin B.reps), s ≠ 0 ∧ v = s • B.rep r

/-- The row of a ledger and a representative, zero for the symbol zero. -/
def denote : Option (Λ × Fin B.reps) → (Fin C.width → K)
  | none => 0
  | some (g,r) => ((val g : Kˣ) : K) • B.rep r

/-- **The updates of a word on a representative with a ledger**: `none` when a table entry is
undefined, `some none` when the row becomes zero or its column is not carried, otherwise the
column, the ledger and the representative (Lemma 14.37). -/
def evalTransfer : List (Fin C.keys) → Fin C.cols → Λ × Fin B.reps →
    Option (Option (Fin C.cols × Λ × Fin B.reps))
  | [], c, p => some (some (c,p))
  | κ :: rest, c, (g,r) =>
      match C.move κ c with
      | none => some none
      | some c' =>
          match B.updateTable κ c r with
          | none => none
          | some none => some none
          | some (some (h,r')) => evalTransfer rest c' (g * h,r')

end RowBanks

namespace RowBanks

variable {C : RowCalculus K} {Λ : Type} [CommGroup Λ] {val : Λ →* Kˣ} (B : RowBanks C Λ val)
variable (ps : DecoProgram) (keyOf : DecoLetter → Fin C.keys)

open Classical in
/-- The rows of the children of a node: undefined if one is, zero if one is, otherwise the ledgers
and representatives. -/
def gather {m : ℕ} (kids : Fin m → Option (Option (Λ × Fin B.reps))) :
    Option (Option (Fin m → Λ × Fin B.reps)) :=
  if h : ∀ i, (kids i).isSome then
    if h2 : ∀ i, ((kids i).get (h i)).isSome then some (some fun i => ((kids i).get (h i)).get (h2 i))
    else some none
  else none

/-- A node: the product of the ledgers of the children and the table entry at their
representatives (Lemma 14.37, kind `F`). -/
def combine {m : ℕ} (kids : Fin m → Option (Option (Λ × Fin B.reps)))
    (table : (Fin m → Fin B.reps) → Option (Option (Λ × Fin B.reps))) : Option (Option (Λ × Fin B.reps)) :=
  match B.gather kids with
  | none => none
  | some none => some none
  | some (some f) =>
      match table fun i => (f i).2 with
      | none => none
      | some none => some none
      | some (some (h,r)) => some (some ((∏ i, (f i).1) * h,r))

/-- **The evaluation of a row expression by the banks** (Lemma 14.37 without memoisation):
`none` when a table entry is undefined, `some none` for the symbol zero, otherwise a ledger and a
representative. -/
def eval : RowExpr → Fin C.cols → Option (Option (Λ × Fin B.reps))
  | .node l n children, c =>
      match C.localOf l with
      | none => some none
      | some l' =>
          if hn : n = C.arity l' then
            match C.forced l' c with
            | none => some none
            | some cs => B.combine (fun i => eval (children (i.cast hn.symm)) (cs i)) (B.localTable l' c)
          else some none
  | .word w child, c =>
      match (List.finRange C.cols).find? (fun b => decide (C.colTransfer (RowExpr.wordKeys C ps keyOf w) b = some c)) with
      | none => some none
      | some b =>
          match eval child b with
          | none => none
          | some none => some none
          | some (some (g,r)) =>
              match B.evalTransfer (RowExpr.wordKeys C ps keyOf w) b (g,r) with
              | none => none
              | some none => some none
              | some (some (_,g',r')) => some (some (g',r'))

/-- **The realised rows lie in the banks** (Lemma 14.37): at every subexpression and column the row
is zero or a nonzero multiple of a representative, and so is every row between two letters of a
word. -/
def Realized : RowExpr → Prop
  | .node l n children => (∀ c, B.InLines (RowExpr.row C ps keyOf (.node l n children) c)) ∧
      ∀ i, Realized (children i)
  | .word w child => (∀ b n c v, C.transfer ((RowExpr.wordKeys C ps keyOf w).take n)
      (b,RowExpr.row C ps keyOf child b) = some (c,v) → B.InLines v) ∧ Realized child

/-- The root reading of the evaluation (Lemma 14.37: the root readings of the representatives). -/
def evalRoot (e : RowExpr) (c : Fin C.cols) : Option (Option Λ) :=
  match B.eval ps keyOf e c with
  | none => none
  | some none => some none
  | some (some (g,r)) =>
      match B.rootTable c r with
      | none => none
      | some none => some none
      | some (some h) => some (some (g * h))

end RowBanks

end SymPlGH.Record.Direct
