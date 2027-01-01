module

public import SymPlGH.Even.Direct.Compile.CompileProgramTokens
public import SymPlGH.Complexity.Structured.Basic
public import SymPlGH.Complexity.Structured.Product
public import SymPlGH.Complexity.Structured.ProductRouting
public import SymPlGH.Complexity.Structured.Constant
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.Option
public import SymPlGH.Complexity.Structured.OptionSome
public import SymPlGH.Complexity.Structured.OptionTag
public import SymPlGH.Complexity.Structured.Finite
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.FramedListAttachRetained
public import SymPlGH.Complexity.Structured.FramedListFirstIndex
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.FramedListAllBool
public import SymPlGH.Complexity.Structured.FramedListSplitAt
public import SymPlGH.Complexity.Structured.FramedListAppend

/-!
# Programs for the greedy search of the elimination

Lemmas 14.23 and 14.34 (the elimination of a drawing read as an algorithm, the
proof of `PlanarElimination.exists_of_isPlanar`). The searches of the greedy elimination are
structured programs over framed lists: the first element with a property and the list without it
(`extractFirstProgram`, from `extractFirst_eq_idx`), the first element with a property
(`findProgram`), membership of a port in a row, the two searches `fuseSplitProgram` and
`capSplitProgram`. Their run lemmas are the definitions of `CompileGreedy.lean`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.CompileProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct

/-- The bit encoding of a natural number. -/
abbrev NB : BitEncoding ℕ := natBitEncoding
/-- The bit encoding of a boolean. -/
abbrev BB : BitEncoding Bool := boolBitEncoding
/-- The bit encoding of a port. -/
abbrev PB : BitEncoding (ℕ × Bool) := cportBits
/-- The bit encoding of a row of ports. -/
abbrev RB : BitEncoding (List (ℕ × Bool)) := listBitEncoding cportBits
/-- The bit encoding of a list of tokens. -/
abbrev TB : BitEncoding (List CToken) := listBitEncoding ctokenBits

/-- A node of the elimination on tokens: its row of ports and the tokens of its expression. -/
abbrev TNode := List (ℕ × Bool) × List CToken

/-- The bit encoding of a token node. -/
abbrev NodeB : BitEncoding TNode := prodBitEncoding RB TB
/-- The bit encoding of a list of token nodes. -/
abbrev nodesB : BitEncoding (List TNode) := listBitEncoding NodeB

/-! ## Conditionals -/

section General

variable {I A O : Type} {eI : BitEncoding I} {eA : BitEncoding A} {eO : BitEncoding O}

/-- Boolean case analysis (both branches are computed). -/
def ifProgram (c : Program I Bool eI BB) (t e : Program I O eI eO) : Program I O eI eO :=
  (selectByBool eO).comp (c.fanout (t.fanout e))

/-- Running the program `ifProgram c t e` on `i` returns `if c.run i then t.run i else e.run i`. -/
@[simp] theorem ifProgram_run (c : Program I Bool eI BB) (t e : Program I O eI eO) (i : I) :
    (ifProgram c t e).run i = if c.run i then t.run i else e.run i := by
  simp [ifProgram, selectByBool_run]

/-- Case analysis on an optional value computed from the input; the present value is passed with
the input. -/
def optCase (o : Program I (Option A) eI (optionBitEncoding eA)) (default : A)
    (s : Program (A × I) O (prodBitEncoding eA eI) eO) (z : Program I O eI eO) : Program I O eI eO :=
  ifProgram ((optionIsSome eA).comp o) (s.comp (((optionGetD eA default).comp o).fanout (Program.identity eI))) z

/-- Running the program `optCase o default s z` on `i` returns `match o.run i with`. -/
theorem optCase_run (o : Program I (Option A) eI (optionBitEncoding eA)) (default : A)
    (s : Program (A × I) O (prodBitEncoding eA eI) eO) (z : Program I O eI eO) (i : I) :
    (optCase o default s z).run i = match o.run i with
      | some a => s.run (a,i)
      | none => z.run i := by
  simp only [optCase, ifProgram_run, Program.comp_run, optionIsSome_run, Program.fanout_run, optionGetD_run,
    Program.identity_run]
  have key : ∀ x : Option A, (if x.isSome = true then s.run (x.getD default, i) else z.run i) =
      (match x with
        | some a => s.run (a,i)
        | none => z.run i) := fun x => by cases x <;> rfl
  exact key (o.run i)

end General

/-! ## Ports -/

/-- The other end of a ribbon end. -/
def matePort : Program (ℕ × Bool) (ℕ × Bool) PB PB :=
  (projectFirst NB BB).fanout ((ofFiniteDomain BB BB not).comp (projectSecond NB BB))

/-- Running the program `matePort` on `p` returns `mate p`. -/
@[simp] theorem matePort_run (p : ℕ × Bool) : matePort.run p = mate p := by
  simp [matePort, projectFirst_run, projectSecond_run, ofFiniteDomain_run, mate]

/-- Equality of ports. -/
def portEq : Program ((ℕ × Bool) × (ℕ × Bool)) Bool (prodBitEncoding PB PB) BB :=
  andBoolProgram.comp
    ((equal.comp (((projectFirst NB BB).comp (projectFirst PB PB)).fanout
        ((projectFirst NB BB).comp (projectSecond PB PB)))).fanout
      ((ofFiniteDomain (prodBitEncoding BB BB) BB (fun q => q.1 == q.2)).comp
        (((projectSecond NB BB).comp (projectFirst PB PB)).fanout
          ((projectSecond NB BB).comp (projectSecond PB PB)))))

/-- Running the program `portEq` on `(p,q)` returns `(p == q)`. -/
@[simp] theorem portEq_run (p q : ℕ × Bool) : portEq.run (p,q) = (p == q) := by
  obtain ⟨a,b⟩ := p
  obtain ⟨c,d⟩ := q
  simp only [portEq, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, equal_run,
    ofFiniteDomain_run, andBoolProgram_run]
  by_cases h : a = c
  · subst h
    cases b <;> cases d <;> simp
  · have : ((a,b) == (c,d)) = false := by simp [h]
    rw [this]
    simp [h]

/-- Membership of a port in a row. -/
def memRow : Program ((ℕ × Bool) × List (ℕ × Bool)) Bool (prodBitEncoding PB RB) BB :=
  lessThan.comp ((firstIndexFramedList PB).fanout ((lengthFramedList PB).comp (projectSecond PB RB)))

/-- Running the program `memRow` on `(p,row)` returns `decide (p ∈ row)`. -/
@[simp] theorem memRow_run (p : ℕ × Bool) (row : List (ℕ × Bool)) : memRow.run (p,row) = decide (p ∈ row) := by
  simp only [memRow, Program.comp_run, Program.fanout_run, firstIndexFramedList_run, lengthFramedList_run,
    projectSecond_run, lessThan_run]
  exact decide_eq_decide.mpr List.idxOf_lt_length_iff

/-! ## The first element with a property -/

/-- Extraction is reading at the first index satisfying `P` and erasing that index. -/
theorem extractFirst_eq_idx {α : Type} (P : α → Bool) : ∀ l : List α,
    extractFirst P l = (l[(l.map P).idxOf true]?).map fun a => (a,l.eraseIdx ((l.map P).idxOf true))
  | [] => rfl
  | a :: l => by
    unfold extractFirst
    by_cases h : P a = true
    · simp [h]
    · have h' : P a = false := by simpa using h
      rw [extractFirst_eq_idx P l]
      simp [h']
      rfl

/-- Finding is reading at the first index satisfying `P`. -/
theorem find?_eq_idx {α : Type} (P : α → Bool) : ∀ l : List α, l.find? P = l[(l.map P).idxOf true]?
  | [] => rfl
  | a :: l => by
    by_cases h : P a = true
    · simp [h]
    · have h' : P a = false := by simpa using h
      simp [h', find?_eq_idx P l]

section Search

variable {A C : Type} {eA : BitEncoding A} {eC : BitEncoding C}

/-- The index of the first element with a property. -/
def firstTrue (pred : Program (A × C) Bool (prodBitEncoding eA eC) BB) :
    Program (List A × C) ℕ (prodBitEncoding (listBitEncoding eA) eC) NB :=
  (firstIndexFramedList BB).comp ((constant _ BB true).fanout
    ((mapFramedList pred).comp (attachRetainedToFramedList eA eC)))

/-- Running the program `firstTrue pred` on `(l,c)` returns `(l.map fun a => pred.run (a,c)).idxOf
true`. -/
@[simp] theorem firstTrue_run (pred : Program (A × C) Bool (prodBitEncoding eA eC) BB) (l : List A) (c : C) :
    (firstTrue pred).run (l,c) = (l.map fun a => pred.run (a,c)).idxOf true := by
  simp [firstTrue, firstIndexFramedList_run, constant_run, mapFramedList_run, Function.comp_def]

/-- Pair a selected element with the rest of the list. -/
def pairSelected (default : A) :
    Program (Option A × List A) (Option (A × List A)) (prodBitEncoding (optionBitEncoding eA) (listBitEncoding eA))
      (optionBitEncoding (prodBitEncoding eA (listBitEncoding eA))) :=
  optCase (projectFirst (optionBitEncoding eA) (listBitEncoding eA)) default
    ((optionSome _).comp ((projectFirst eA _).fanout
      ((projectSecond (optionBitEncoding eA) (listBitEncoding eA)).comp (projectSecond eA _))))
    (constant _ _ none)

/-- Running the program `pairSelected (eA := eA) default` on `(o,l)` returns `o.map fun a => (a,l)`. -/
@[simp] theorem pairSelected_run (default : A) (o : Option A) (l : List A) :
    (pairSelected (eA := eA) default).run (o,l) = o.map fun a => (a,l) := by
  rw [pairSelected, optCase_run]
  cases o <;> simp [projectFirst_run, projectSecond_run, constant_run]

/-- **The first element with a property and the list without it.** -/
def extractFirstProgram (pred : Program (A × C) Bool (prodBitEncoding eA eC) BB) (default : A) :
    Program (List A × C) (Option (A × List A)) (prodBitEncoding (listBitEncoding eA) eC)
      (optionBitEncoding (prodBitEncoding eA (listBitEncoding eA))) :=
  (pairSelected default).comp ((selectEraseFramedList eA).comp
    ((firstTrue pred).fanout (projectFirst (listBitEncoding eA) eC)))

/-- Running the program `extractFirstProgram pred default` on `(l,c)` returns `extractFirst (fun a
=> pred.run (a,c)) l`. -/
@[simp] theorem extractFirstProgram_run (pred : Program (A × C) Bool (prodBitEncoding eA eC) BB) (default : A)
    (l : List A) (c : C) :
    (extractFirstProgram pred default).run (l,c) = extractFirst (fun a => pred.run (a,c)) l := by
  rw [extractFirst_eq_idx]
  simp [extractFirstProgram, selectEraseFramedList_run, projectFirst_run]

/-- **The first element with a property.** -/
def findProgram (pred : Program (A × C) Bool (prodBitEncoding eA eC) BB) :
    Program (List A × C) (Option A) (prodBitEncoding (listBitEncoding eA) eC) (optionBitEncoding eA) :=
  (selectOptionalFramedList eA).comp ((firstTrue pred).fanout (projectFirst (listBitEncoding eA) eC))

/-- Running the program `findProgram pred` on `(l,c)` returns `l.find? fun a => pred.run (a,c)`. -/
@[simp] theorem findProgram_run (pred : Program (A × C) Bool (prodBitEncoding eA eC) BB) (l : List A) (c : C) :
    (findProgram pred).run (l,c) = l.find? fun a => pred.run (a,c) := by
  rw [find?_eq_idx]
  simp [findProgram, selectOptionalFramedList_run, projectFirst_run]

end Search

/-! ## The two searches of the elimination -/

/-- `(x, p) ↦ p ∈ x.1`. -/
def nodeHas : Program (TNode × (ℕ × Bool)) Bool (prodBitEncoding NodeB PB) BB :=
  memRow.comp ((projectSecond NodeB PB).fanout ((projectFirst RB TB).comp (projectFirst NodeB PB)))

/-- Running the program `nodeHas` on `(x,p)` returns `decide (p ∈ x.1)`. -/
@[simp] theorem nodeHas_run (x : TNode) (p : ℕ × Bool) : nodeHas.run (x,p) = decide (p ∈ x.1) := by
  simp [nodeHas, projectFirst_run, projectSecond_run]

/-- The first node containing a port, and the other nodes. -/
def extractHas : Program (List TNode × (ℕ × Bool)) (Option (TNode × List TNode)) (prodBitEncoding nodesB PB)
    (optionBitEncoding (prodBitEncoding NodeB nodesB)) :=
  extractFirstProgram nodeHas ([],[])

/-- Running the program `extractHas` on `(l,p)` returns `extractFirst (fun x => decide (p ∈ x.1))
l`. -/
@[simp] theorem extractHas_run (l : List TNode) (p : ℕ × Bool) :
    extractHas.run (l,p) = extractFirst (fun x => decide (p ∈ x.1)) l := by
  simp [extractHas]

/-- The predicate of a fusion at a port. -/
def fusePredProgram : Program ((ℕ × Bool) × List TNode) Bool (prodBitEncoding PB nodesB) BB :=
  optCase (extractHas.comp ((projectSecond PB nodesB).fanout (projectFirst PB nodesB))) (([],[]),[])
    ((optionIsSome (prodBitEncoding NodeB nodesB)).comp ((extractFirstProgram nodeHas ([],[])).comp
      (((projectSecond NodeB nodesB).comp (projectFirst (prodBitEncoding NodeB nodesB) (prodBitEncoding PB nodesB))).fanout
        (matePort.comp ((projectFirst PB nodesB).comp
          (projectSecond (prodBitEncoding NodeB nodesB) (prodBitEncoding PB nodesB)))))))
    (constant _ BB false)

/-- Running the program `fusePredProgram` on `(p,l)` returns `fusePred l p`. -/
@[simp] theorem fusePredProgram_run (p : ℕ × Bool) (l : List TNode) : fusePredProgram.run (p,l) = fusePred l p := by
  rw [fusePredProgram, optCase_run]
  simp only [Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, extractHas_run]
  unfold fusePred
  cases extractFirst (fun x => decide (p ∈ x.1)) l with
  | none => simp [constant_run]
  | some q => simp [optionIsSome_run]

/-- The ports of all nodes. -/
def portsOf : Program (List TNode) (List (ℕ × Bool)) nodesB RB :=
  (flattenFramedList PB).comp (mapFramedList (projectFirst RB TB))

/-- Running the program `portsOf` on `l` returns `l.flatMap Prod.fst`. -/
@[simp] theorem portsOf_run (l : List TNode) : portsOf.run l = l.flatMap Prod.fst := by
  simp only [portsOf, Program.comp_run, flattenFramedList_run, mapFramedList_run]
  rfl

/-- **The search of a fusion** (`fuseSplit`). -/
def fuseSplitProgram : Program (List TNode) (Option ((ℕ × Bool) × TNode × TNode × List TNode)) nodesB
    (optionBitEncoding (prodBitEncoding PB (prodBitEncoding NodeB (prodBitEncoding NodeB nodesB)))) :=
  let I2 := prodBitEncoding PB nodesB
  let found : Program (List TNode) (Option (ℕ × Bool)) nodesB (optionBitEncoding PB) :=
    (findProgram fusePredProgram).comp (portsOf.fanout (Program.identity nodesB))
  -- after the port: (p, nodes)
  let first : Program ((ℕ × Bool) × List TNode) (Option (TNode × List TNode)) I2
      (optionBitEncoding (prodBitEncoding NodeB nodesB)) :=
    extractHas.comp ((projectSecond PB nodesB).fanout (projectFirst PB nodesB))
  -- after the first node: ((x, rest), (p, nodes))
  let I3 := prodBitEncoding (prodBitEncoding NodeB nodesB) I2
  let second : Program ((TNode × List TNode) × ((ℕ × Bool) × List TNode)) (Option (TNode × List TNode)) I3
      (optionBitEncoding (prodBitEncoding NodeB nodesB)) :=
    extractHas.comp (((projectSecond NodeB nodesB).comp (projectFirst (prodBitEncoding NodeB nodesB) I2)).fanout
      (matePort.comp ((projectFirst PB nodesB).comp (projectSecond (prodBitEncoding NodeB nodesB) I2))))
  -- after the second node: ((y, rest'), ((x, rest), (p, nodes)))
  let I4 := prodBitEncoding (prodBitEncoding NodeB nodesB) I3
  let OB := prodBitEncoding PB (prodBitEncoding NodeB (prodBitEncoding NodeB nodesB))
  let assemble : Program ((TNode × List TNode) × ((TNode × List TNode) × ((ℕ × Bool) × List TNode)))
      (Option ((ℕ × Bool) × TNode × TNode × List TNode)) I4 (optionBitEncoding OB) :=
    (optionSome OB).comp
      (((projectFirst PB nodesB).comp ((projectSecond (prodBitEncoding NodeB nodesB) I2).comp
          (projectSecond (prodBitEncoding NodeB nodesB) I3))).fanout
        (((projectFirst NodeB nodesB).comp ((projectFirst (prodBitEncoding NodeB nodesB) I2).comp
            (projectSecond (prodBitEncoding NodeB nodesB) I3))).fanout
          (((projectFirst NodeB nodesB).comp (projectFirst (prodBitEncoding NodeB nodesB) I3)).fanout
            ((projectSecond NodeB nodesB).comp (projectFirst (prodBitEncoding NodeB nodesB) I3)))))
  optCase found (0,false)
    (optCase first (([],[]),[]) (optCase second (([],[]),[]) assemble (constant _ _ none)) (constant _ _ none))
    (constant _ _ none)

/-- Running the program `fuseSplitProgram` on `l` returns `fuseSplit l`. -/
theorem fuseSplitProgram_run (l : List TNode) : fuseSplitProgram.run l = fuseSplit l := by
  simp only [fuseSplitProgram]
  rw [optCase_run]
  simp only [Program.comp_run, Program.fanout_run, Program.identity_run, findProgram_run, fusePredProgram_run,
    portsOf_run]
  unfold fuseSplit
  cases (l.flatMap Prod.fst).find? (fusePred l) with
  | none => simp [constant_run]
  | some p =>
    simp only
    rw [optCase_run]
    simp only [Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, extractHas_run]
    cases extractFirst (fun x => decide (p ∈ x.1)) l with
    | none => simp [constant_run]
    | some q =>
      simp only
      rw [optCase_run]
      simp only [Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, extractHas_run,
        matePort_run]
      cases extractFirst (fun x => decide (mate p ∈ x.1)) q.2 with
      | none => simp [constant_run]
      | some r => simp

/-- The two ports after a port in the rotation of a row to that port: `adjacentIn`. -/
def adjacentProgram : Program (List (ℕ × Bool) × (ℕ × Bool)) Bool (prodBitEncoding RB PB) BB :=
  let I := prodBitEncoding RB PB
  let idx : Program _ ℕ I NB := (firstIndexFramedList PB).comp ((projectSecond RB PB).fanout (projectFirst RB PB))
  let rot : Program _ (List (ℕ × Bool)) I RB :=
    (appendFramedList PB).comp (((dropVariableFramedList PB).comp (idx.fanout (projectFirst RB PB))).fanout
      ((takeFramedList PB).comp (idx.fanout (projectFirst RB PB))))
  let second : Program _ (Option (ℕ × Bool)) I (optionBitEncoding PB) :=
    (selectOptionalFramedList PB).comp ((constant I NB 1).fanout rot)
  optCase second (0,false)
    (portEq.comp ((projectFirst PB I).fanout (matePort.comp ((projectSecond RB PB).comp (projectSecond PB I)))))
    (constant _ BB false)

/-- Adjacency in a row is decided by the entry after `p` in the row rotated to `p`. -/
theorem adjacentIn_eq (row : List (ℕ × Bool)) (p : ℕ × Bool) :
    adjacentIn row p = match (row.drop (row.idxOf p) ++ row.take (row.idxOf p))[1]? with
      | some q => q == mate p
      | none => false := by
  unfold adjacentIn
  rw [List.rotate_eq_drop_append_take (List.idxOf_le_length)]
  rcases row.drop (row.idxOf p) ++ row.take (row.idxOf p) with _ | ⟨a,_ | ⟨b,l⟩⟩ <;> rfl

/-- Running the program `adjacentProgram` on `(row,p)` returns `adjacentIn row p`. -/
@[simp] theorem adjacentProgram_run (row : List (ℕ × Bool)) (p : ℕ × Bool) :
    adjacentProgram.run (row,p) = adjacentIn row p := by
  rw [adjacentIn_eq]
  simp only [adjacentProgram]
  rw [optCase_run]
  simp only [Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, constant_run,
    selectOptionalFramedList_run, appendFramedList_run, dropVariableFramedList_run, takeFramedList_run,
    firstIndexFramedList_run]
  cases (row.drop (row.idxOf p) ++ row.take (row.idxOf p))[1]? with
  | none => rfl
  | some q => simp

/-- The predicate of a cap at a port. -/
def capPredProgram : Program ((ℕ × Bool) × List TNode) Bool (prodBitEncoding PB nodesB) BB :=
  optCase (extractHas.comp ((projectSecond PB nodesB).fanout (projectFirst PB nodesB))) (([],[]),[])
    (adjacentProgram.comp
      (((projectFirst RB TB).comp ((projectFirst NodeB nodesB).comp
          (projectFirst (prodBitEncoding NodeB nodesB) (prodBitEncoding PB nodesB)))).fanout
        ((projectFirst PB nodesB).comp (projectSecond (prodBitEncoding NodeB nodesB) (prodBitEncoding PB nodesB)))))
    (constant _ BB false)

/-- Running the program `capPredProgram` on `(p,l)` returns `capPred l p`. -/
@[simp] theorem capPredProgram_run (p : ℕ × Bool) (l : List TNode) : capPredProgram.run (p,l) = capPred l p := by
  rw [capPredProgram, optCase_run]
  simp only [Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, extractHas_run]
  unfold capPred
  cases extractFirst (fun x => decide (p ∈ x.1)) l with
  | none => simp [constant_run]
  | some q => simp

/-- **The search of a cap** (`capSplit`). -/
def capSplitProgram : Program (List TNode) (Option ((ℕ × Bool) × TNode × List TNode)) nodesB
    (optionBitEncoding (prodBitEncoding PB (prodBitEncoding NodeB nodesB))) :=
  let I2 := prodBitEncoding PB nodesB
  let found : Program (List TNode) (Option (ℕ × Bool)) nodesB (optionBitEncoding PB) :=
    (findProgram capPredProgram).comp (portsOf.fanout (Program.identity nodesB))
  let first : Program ((ℕ × Bool) × List TNode) (Option (TNode × List TNode)) I2
      (optionBitEncoding (prodBitEncoding NodeB nodesB)) :=
    extractHas.comp ((projectSecond PB nodesB).fanout (projectFirst PB nodesB))
  let I3 := prodBitEncoding (prodBitEncoding NodeB nodesB) I2
  let OB := prodBitEncoding PB (prodBitEncoding NodeB nodesB)
  let assemble : Program ((TNode × List TNode) × ((ℕ × Bool) × List TNode))
      (Option ((ℕ × Bool) × TNode × List TNode)) I3 (optionBitEncoding OB) :=
    (optionSome OB).comp
      (((projectFirst PB nodesB).comp (projectSecond (prodBitEncoding NodeB nodesB) I2)).fanout
        (projectFirst (prodBitEncoding NodeB nodesB) I2))
  optCase found (0,false) (optCase first (([],[]),[]) assemble (constant _ _ none)) (constant _ _ none)

/-- Running the program `capSplitProgram` on `l` returns `capSplit l`. -/
theorem capSplitProgram_run (l : List TNode) : capSplitProgram.run l = capSplit l := by
  simp only [capSplitProgram]
  rw [optCase_run]
  simp only [Program.comp_run, Program.fanout_run, Program.identity_run, findProgram_run, capPredProgram_run,
    portsOf_run]
  unfold capSplit
  cases (l.flatMap Prod.fst).find? (capPred l) with
  | none => simp [constant_run]
  | some p =>
    simp only
    rw [optCase_run]
    simp only [Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, extractHas_run]
    cases extractFirst (fun x => decide (p ∈ x.1)) l with
    | none => simp [constant_run]
    | some q => simp

end SymPlGH.Record.Direct.CompileProg
