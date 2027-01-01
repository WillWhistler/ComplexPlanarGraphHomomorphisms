module

public import SymPlGH.Even.Direct.Compile.CompileProgramLens
public import SymPlGH.Complexity.Structured.FramedListGather
public import SymPlGH.Complexity.Structured.OptionMapWithRetained
public import SymPlGH.Complexity.Structured.OptionMap
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProgramFold
public import SymPlGH.Complexity.Structured.FramedListCons

/-!
# Small program combinators of the even evaluator

See Section 14. Combinators on optional values and lists used by the passes of the even evaluator:
the first present one of two optional values (`orElseProgram`), an optional value mapped by a program with a retained
input (`optMapProgram`), the entry of a list at an index with a default (`getDP`), equality with a fixed number (`isNatProgram`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)

section General

variable {I A B C : Type} {eI : BitEncoding I} {eA : BitEncoding A} {eB : BitEncoding B} {eC : BitEncoding C}

/-- The first present value of two optional values. -/
def orElseProgram (x y : Program I (Option A) eI (optionBitEncoding eA)) : Program I (Option A) eI (optionBitEncoding eA) :=
  ifProgram ((optionIsSome eA).comp x) x y

/-- The fallback program returns the first value when it is `some`, otherwise the second. -/
@[simp] theorem orElseProgram_run (x y : Program I (Option A) eI (optionBitEncoding eA)) (i : I) :
    (orElseProgram x y).run i = (x.run i).or (y.run i) := by
  unfold orElseProgram
  rw [ifProgram_run]
  have hc : ((optionIsSome eA).comp x).run i = (x.run i).isSome := rfl
  rw [hc]
  cases x.run i <;> rfl

/-- An optional value mapped by a program with a retained input. -/
def optMapProgram (o : Program I (Option A) eI (optionBitEncoding eA)) (r : Program I B eI eB)
    (client : Program (A × B) C (prodBitEncoding eA eB) eC) (dA : A) (dC : C) :
    Program I (Option C) eI (optionBitEncoding eC) :=
  (mapOptionProgram (projectSecond eA eC) (dA, dC)).comp ((mapOptionWithRetained client dA).comp (o.fanout r))

/-- The optional map program maps the optional value through the client at the retained input. -/
@[simp] theorem optMapProgram_run (o : Program I (Option A) eI (optionBitEncoding eA)) (r : Program I B eI eB)
    (client : Program (A × B) C (prodBitEncoding eA eB) eC) (dA : A) (dC : C) (i : I) :
    (optMapProgram o r client dA dC).run i = (o.run i).map fun a => client.run (a, r.run i) := by
  simp only [optMapProgram, Program.comp_run, Program.fanout_run, mapOptionWithRetained_run, mapOptionProgram_run,
    Option.map_map]
  rfl

/-- The entry of a list at an index, with a default. -/
def getDP (j : Program I ℕ eI NB) (l : Program I (List A) eI (listBitEncoding eA)) (d : A) :
    Program I A eI eA :=
  (selectFramedListGetD eA d).comp (j.fanout l)

/-- The lookup program returns the entry of the list at the index, or the default. -/
@[simp] theorem getDP_run (j : Program I ℕ eI NB) (l : Program I (List A) eI (listBitEncoding eA)) (d : A) (i : I) :
    (getDP j l d).run i = (l.run i).getD (j.run i) d := by
  simp [getDP, List.getD_eq_getElem?_getD]

/-- Equality of a number with a fixed number. -/
def isNatProgram (t : Program I ℕ eI NB) (k : ℕ) : Program I Bool eI BB :=
  equal.comp (t.fanout (constant eI NB k))

/-- The equality test program decides whether the value equals `k`. -/
@[simp] theorem isNatProgram_run (t : Program I ℕ eI NB) (k : ℕ) (i : I) :
    (isNatProgram t k).run i = decide (t.run i = k) := by
  simp [isNatProgram]


/-- Strict comparison of two numbers. -/
abbrev ltP := @SymPlGH.Record.Direct.CompileProg.ltP

/-- The comparison program decides `x < y`. -/
@[simp] theorem ltP_run (x y : Program I ℕ eI NB) (i : I) : (ltP x y).run i = decide (x.run i < y.run i) := by
  simp [ltP]

/-- Comparison of two numbers. -/
def leP (x y : Program I ℕ eI NB) : Program I Bool eI BB := lessThan.comp (x.fanout (successor.comp y))

/-- The comparison program decides `x ≤ y`. -/
@[simp] theorem leP_run (x y : Program I ℕ eI NB) (i : I) : (leP x y).run i = decide (x.run i ≤ y.run i) := by
  simp [leP]

/-- Concatenation of two lists. -/
def appP (x y : Program I (List A) eI (listBitEncoding eA)) : Program I (List A) eI (listBitEncoding eA) :=
  (appendFramedList eA).comp (x.fanout y)

/-- The append program concatenates the two lists. -/
@[simp] theorem appP_run (x y : Program I (List A) eI (listBitEncoding eA)) (i : I) :
    (appP x y).run i = x.run i ++ y.run i := by
  simp [appP]

/-- A list of one element. -/
def singleProgram (x : Program I A eI eA) : Program I (List A) eI (listBitEncoding eA) :=
  (singletonFramedList eA).comp x

/-- The singleton program returns the one-element list of the value. -/
@[simp] theorem singleProgram_run (x : Program I A eI eA) (i : I) : (singleProgram x).run i = [x.run i] := by
  simp [singleProgram]

/-- An element put in front of a list. -/
def consP (x : Program I A eI eA) (l : Program I (List A) eI (listBitEncoding eA)) :
    Program I (List A) eI (listBitEncoding eA) :=
  (consFramedList eA).comp (x.fanout l)

/-- The cons program puts the value in front of the list. -/
@[simp] theorem consP_run (x : Program I A eI eA) (l : Program I (List A) eI (listBitEncoding eA)) (i : I) :
    (consP x l).run i = x.run i :: l.run i := by
  simp [consP]

/-- Negation of a Boolean. -/
abbrev notP := @SymPlGH.Record.Direct.CompileProg.notP

/-- The negation program negates the Boolean value. -/
@[simp] theorem notP_run (x : Program I Bool eI BB) (i : I) : (notP x).run i = !(x.run i) := by
  simp [notP]

/-- Truncated subtraction of two numbers. -/
def subP (x y : Program I ℕ eI NB) : Program I ℕ eI NB := subtract.comp (x.fanout y)

/-- The subtraction program returns the truncated difference. -/
@[simp] theorem subP_run (x y : Program I ℕ eI NB) (i : I) : (subP x y).run i = x.run i - y.run i := by
  simp [subP]

/-- Sum of two numbers. -/
def addP (x y : Program I ℕ eI NB) : Program I ℕ eI NB := add.comp (x.fanout y)

/-- The addition program returns the sum. -/
@[simp] theorem addP_run (x y : Program I ℕ eI NB) (i : I) : (addP x y).run i = x.run i + y.run i := by
  simp [addP]

end General

end SymPlGH.Evaluation.Odd.Record.EvenProg
