module

public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.FramedListAttachRetained
public import SymPlGH.Complexity.Structured.FramedListFilter
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.FramedListCons
public import SymPlGH.Complexity.Structured.FramedListSingleton
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.FramedListZipDefault
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.FramedListLookup
public import SymPlGH.Complexity.Structured.FramedListAnyBool
public import SymPlGH.Complexity.Structured.FramedList
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.NaturalMultiplication
public import SymPlGH.Complexity.Structured.NaturalDivision
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.SumInject
public import SymPlGH.Complexity.Structured.FixedFiniteValueTable
public import SymPlGH.Complexity.Structured.FramedListNatMember

/-!
# Small list and arithmetic programs for the seed

Combinators over the framed-list library used by the seed program of Lemma 14.23: maps and
flat maps with one retained value, affine maps of naturals, membership of a natural in a list, and
the grade `gradeOf N r = (r - 1) % N + 1` of Lemmas 14.3 and 14.13.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Record.Direct.SeedKit

open SymPlGH SymPlGH.Complexity.Structured

noncomputable section

/-- The first projection program is `Prod.fst`. -/
@[simp] theorem projectFirst_fun {A B : Type} (eA : BitEncoding A) (eB : BitEncoding B) :
    (projectFirst eA eB).run = Prod.fst := rfl

/-- The second projection program is `Prod.snd`. -/
@[simp] theorem projectSecond_fun {A B : Type} (eA : BitEncoding A) (eB : BitEncoding B) :
    (projectSecond eA eB).run = Prod.snd := rfl

/-- Map with one retained value. -/
def mapWith {A C B : Type} {eA : BitEncoding A} {eC : BitEncoding C} {eB : BitEncoding B}
    (client : Program (A × C) B (prodBitEncoding eA eC) eB) :
    Program (List A × C) (List B) (prodBitEncoding (listBitEncoding eA) eC) (listBitEncoding eB) :=
  (mapFramedList client).comp (attachRetainedToFramedList eA eC)

/-- Running the program `mapWith client` on `(l,c)` returns `l.map fun a => client.run (a,c)`. -/
@[simp] theorem mapWith_run {A C B : Type} {eA : BitEncoding A} {eC : BitEncoding C} {eB : BitEncoding B}
    (client : Program (A × C) B (prodBitEncoding eA eC) eB) (l : List A) (c : C) :
    (mapWith client).run (l,c) = l.map fun a => client.run (a,c) := by
  simp [mapWith,List.map_map,Function.comp_def]

/-- Flat map with one retained value. -/
def flatMapWith {A C B : Type} {eA : BitEncoding A} {eC : BitEncoding C} {eB : BitEncoding B}
    (client : Program (A × C) (List B) (prodBitEncoding eA eC) (listBitEncoding eB)) :
    Program (List A × C) (List B) (prodBitEncoding (listBitEncoding eA) eC) (listBitEncoding eB) :=
  (flattenFramedList eB).comp (mapWith client)

/-- Running the program `flatMapWith client` on `(l,c)` returns `l.flatMap fun a => client.run
(a,c)`. -/
@[simp] theorem flatMapWith_run {A C B : Type} {eA : BitEncoding A} {eC : BitEncoding C} {eB : BitEncoding B}
    (client : Program (A × C) (List B) (prodBitEncoding eA eC) (listBitEncoding eB)) (l : List A) (c : C) :
    (flatMapWith client).run (l,c) = l.flatMap fun a => client.run (a,c) := by
  simp [flatMapWith,List.flatMap]

/-- Flat map without a retained value. -/
def flatMapList {A B : Type} {eA : BitEncoding A} {eB : BitEncoding B}
    (client : Program A (List B) eA (listBitEncoding eB)) :
    Program (List A) (List B) (listBitEncoding eA) (listBitEncoding eB) :=
  (flattenFramedList eB).comp (mapFramedList client)

/-- Running the program `flatMapList client` on `l` returns `l.flatMap client.run`. -/
@[simp] theorem flatMapList_run {A B : Type} {eA : BitEncoding A} {eB : BitEncoding B}
    (client : Program A (List B) eA (listBitEncoding eB)) (l : List A) :
    (flatMapList client).run l = l.flatMap client.run := by
  simp [flatMapList,List.flatMap]

/-- Append the outputs of two programs on the same input. -/
def appendBoth {I B : Type} {eI : BitEncoding I} {eB : BitEncoding B}
    (first second : Program I (List B) eI (listBitEncoding eB)) :
    Program I (List B) eI (listBitEncoding eB) :=
  (appendFramedList eB).comp (first.fanout second)

/-- Running the program `appendBoth first second` on `i` returns `first.run i ++ second.run i`. -/
@[simp] theorem appendBoth_run {I B : Type} {eI : BitEncoding I} {eB : BitEncoding B}
    (first second : Program I (List B) eI (listBitEncoding eB)) (i : I) :
    (appendBoth first second).run i = first.run i ++ second.run i := by
  simp [appendBoth,appendFramedList_run]

/-- The affine map `n ↦ a n + b`. -/
def affine {I : Type} {eI : BitEncoding I} (a b : ℕ) (arg : Program I ℕ eI natBitEncoding) :
    Program I ℕ eI natBitEncoding :=
  add.comp ((multiplication.comp ((constant eI natBitEncoding a).fanout arg)).fanout (constant eI natBitEncoding b))

/-- Running the program `affine a b arg` on `i` returns `a * arg.run i + b`. -/
@[simp] theorem affine_run {I : Type} {eI : BitEncoding I} (a b : ℕ) (arg : Program I ℕ eI natBitEncoding) (i : I) :
    (affine a b arg).run i = a * arg.run i + b := by
  simp [affine,add_run,multiplication_run]

/-- The grade `(r - 1) % N + 1` of Lemma 14.13. -/
def gradeProgram {I : Type} {eI : BitEncoding I} (N : ℕ) (arg : Program I ℕ eI natBitEncoding) :
    Program I ℕ eI natBitEncoding :=
  successor.comp ((projectSecond natBitEncoding natBitEncoding).comp
    (naturalDivMod.comp ((subtract.comp (arg.fanout (constant eI natBitEncoding 1))).fanout
      (constant eI natBitEncoding N))))

/-- Running the program `gradeProgram N arg` on `i` returns `(arg.run i - 1) % N + 1`. -/
@[simp] theorem gradeProgram_run {I : Type} {eI : BitEncoding I} (N : ℕ) (arg : Program I ℕ eI natBitEncoding) (i : I) :
    (gradeProgram N arg).run i = (arg.run i - 1) % N + 1 := by
  simp [gradeProgram,successor_run,subtract_run,naturalDivMod_run]

/-- Whether a natural occurs in a list (`natMemberProgram`). -/
abbrev memProgram : Program (ℕ × List ℕ) Bool (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))
    boolBitEncoding :=
  natMemberProgram

/-- Folding disjunction from `b` is `b` or `any`. -/
theorem foldl_or_eq_any (l : List Bool) (b : Bool) : l.foldl (fun acc v => acc || v) b = (b || l.any id) := by
  induction l generalizing b with
  | nil => simp
  | cons a l ih => simp [ih,Bool.or_assoc]

/-- Running the program `memProgram` on `(n,l)` returns `decide (n ∈ l)`. -/
@[simp] theorem memProgram_run (n : ℕ) (l : List ℕ) : memProgram.run (n,l) = decide (n ∈ l) :=
  natMemberProgram_run n l

end

end SymPlGH.Record.Direct.SeedKit
