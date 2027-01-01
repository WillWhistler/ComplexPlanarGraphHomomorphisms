module

public import SymPlGH.Even.Direct.Core.CoreRetireOps
public import SymPlGH.Even.Direct.Core.CoreRayProgram
public import SymPlGH.Even.Direct.Core.CoreExpr
public import SymPlGH.Even.Direct.Core.CoreVertex
public import SymPlGH.Even.Direct.Bigon.BigonSweep

/-!
# Lists and numbers of the writers, as programs

Theorem 14.10 and Lemma 14.23: the writers of a move name their new
ribbons in slots above a base (`sweepName`, the pairing of the step and the slot), read legs, chains of strips and
paths of fringe leaves as lists, and read ribbons off tables. These operations are programs over any input here: a
map of a list with the input (`mapWithProgram`, `flatMapWithProgram`), products and the pairing of numbers (`natMulProgram`,
`natPairP`), the names of the slots, legs and host ribbons (`sweepNameProgram`, `legNameProgram`, `hostNameProgram`), positions,
lengths, reversals, prefixes, suffixes, zips and rotations of lists, and the first value of a key in a table with a
default (`lookupDP`, read by the first entry of a key that satisfies a test through `find?_map_eq_lookup`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct.CoreProg

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record SymPlGH.Record.Direct
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run ltP ltP_run addP addP_run subP subP_run appP appP_run
  singleProgram singleProgram_run consP consP_run optCaseE optCaseE_run)

/-! ## Facts on lists -/

/-- The first entry of a list whose key is `k`, read off the list of the keys and values. -/
theorem find?_map_eq_lookup {α β : Type} (f : α → ℕ) (g : α → β) (k : ℕ) :
    ∀ l : List α, (l.find? fun x => f x = k).map g = (l.map fun x => (f x, g x)).lookup k
  | [] => rfl
  | x :: l => by
      by_cases h : f x = k
      · subst h
        simp [List.find?_cons, List.lookup_cons]
      · have hb : (k == f x) = false := beq_false_of_ne (Ne.symm h)
        simp only [List.find?_cons, List.map_cons, List.lookup_cons, hb, h, decide_false]
        exact find?_map_eq_lookup f g k l

/-- A zip of two lists is the map of the prefix of the first with the entries of the second. -/
theorem take_mapIdx_eq_zip {A B : Type} (d : B) (l₁ : List A) (l₂ : List B) :
    (l₁.take l₂.length).mapIdx (fun k a => (a, l₂[k]?.getD d)) = l₁.zip l₂ := by
  apply List.ext_getElem
  · simp [Nat.min_comm]
  · intro k h₁ h₂
    have hk : k < l₂.length := by simp at h₂; omega
    simp [List.getElem?_eq_getElem hk]

/-- The last `Y` ribbon of a chain of strips is the entry at its length in the list of the outputs after the input. -/
theorem chainOut_eq : ∀ (yIn : ℕ) (ts : List (ℕ × ℕ × ℕ)), chainOut yIn ts = (yIn :: ts.map (·.2.2)).getD ts.length 0
  | _, [] => rfl
  | _, (_, _, w) :: rest => by
      simp only [chainOut, List.map_cons, List.length_cons, List.getD_cons_succ]
      exact chainOut_eq w rest

section Ctx

variable {I : Type} {eI : BitEncoding I}

/-! ## Maps with the input -/

/-- **A map of a list read off the input**, every entry read together with the input. -/
def mapWithProgram {A B : Type} {eA : BitEncoding A} {eB : BitEncoding B} (l : Program I (List A) eI (listBitEncoding eA))
    (body : Program (A × I) B (prodBitEncoding eA eI) eB) : Program I (List B) eI (listBitEncoding eB) :=
  (mapFramedList body).comp ((attachRetainedToFramedList eA eI).comp (l.fanout (Program.identity eI)))

/-- Running the program `mapWithProgram l body` on `i` returns `(l.run i).map fun a => body.run (a, i)`. -/
@[simp] theorem mapWithProgram_run {A B : Type} {eA : BitEncoding A} {eB : BitEncoding B}
    (l : Program I (List A) eI (listBitEncoding eA)) (body : Program (A × I) B (prodBitEncoding eA eI) eB) (i : I) :
    (mapWithProgram l body).run i = (l.run i).map fun a => body.run (a, i) := by
  simp only [mapWithProgram, Program.comp_run, Program.fanout_run, Program.identity_run, attachRetainedToFramedList_run,
    mapFramedList_run, List.map_map]
  rfl

/-- The entry of a map body. -/
def entProgram {A : Type} (eA : BitEncoding A) : Program (A × I) A (prodBitEncoding eA eI) eA := projectFirst eA eI

/-- Running the program `entProgram eA` on `(a, i)` returns `a`. -/
@[simp] theorem entProgram_run {A : Type} (eA : BitEncoding A) (a : A) (i : I) : (entProgram (eI := eI) eA).run (a, i) = a := rfl

/-- A program of the input read in a map body. -/
def inProgram {A X : Type} {eA : BitEncoding A} {eX : BitEncoding X} (x : Program I X eI eX) :
    Program (A × I) X (prodBitEncoding eA eI) eX := x.comp (projectSecond eA eI)

/-- Running the program `inProgram x` on `(a, i)` returns `x.run i`. -/
@[simp] theorem inProgram_run {A X : Type} {eA : BitEncoding A} {eX : BitEncoding X} (x : Program I X eI eX) (a : A)
    (i : I) : (inProgram (eA := eA) x).run (a, i) = x.run i := rfl

/-! ## Numbers -/

/-- A fixed number. -/
def natProgram (n : ℕ) : Program I ℕ eI NB := constant eI NB n

/-- Running the program `natProgram (eI := eI) n` on `i` returns `n`. -/
@[simp] theorem natProgram_run (n : ℕ) (i : I) : (natProgram (eI := eI) n).run i = n := by simp [natProgram]

/-- The product of two numbers. -/
def natMulProgram (x y : Program I ℕ eI NB) : Program I ℕ eI NB := multiplication.comp (x.fanout y)

/-- Running the program `natMulProgram x y` on `i` returns `x.run i * y.run i`. -/
@[simp] theorem natMulProgram_run (x y : Program I ℕ eI NB) (i : I) : (natMulProgram x y).run i = x.run i * y.run i := by
  simp [natMulProgram]

/-- **The pairing of two numbers** (`Nat.pair`). -/
def natPairP (x y : Program I ℕ eI NB) : Program I ℕ eI NB :=
  ifProgram (ltP x y) (addP (natMulProgram y y) x) (addP (addP (natMulProgram x x) x) y)

/-- Running the program `natPairP x y` on `i` returns `Nat.pair (x.run i) (y.run i)`. -/
@[simp] theorem natPairP_run (x y : Program I ℕ eI NB) (i : I) :
    (natPairP x y).run i = Nat.pair (x.run i) (y.run i) := by
  simp only [natPairP, ifProgram_run, ltP_run, addP_run, natMulProgram_run, Nat.pair, decide_eq_true_eq]

/-- **The name of the slot `j` of the step `k` above the base `b`** (`sweepName`). -/
def sweepNameProgram (b k j : Program I ℕ eI NB) : Program I ℕ eI NB := addP b (natMulProgram (natProgram 3) (natPairP k j))

/-- Running the program `sweepNameProgram b k j` on `i` returns `sweepName (b.run i) (k.run i) (j.run i)`. -/
@[simp] theorem sweepNameProgram_run (b k j : Program I ℕ eI NB) (i : I) :
    (sweepNameProgram b k j).run i = sweepName (b.run i) (k.run i) (j.run i) := by
  simp [sweepNameProgram, sweepName]

/-- The leg ribbon of an original dart (`legName`). -/
def legNameProgram (o : Program I ℕ eI NB) : Program I ℕ eI NB := natMulProgram (natProgram 3) o

/-- Running the program `legNameProgram o` on `i` returns `legName (o.run i)`. -/
@[simp] theorem legNameProgram_run (o : Program I ℕ eI NB) (i : I) : (legNameProgram o).run i = legName (o.run i) := by
  simp [legNameProgram, legName]

/-- The host ribbon written by the corner of an original dart (`hostName`). -/
def hostNameProgram (o : Program I ℕ eI NB) : Program I ℕ eI NB := addP (natMulProgram (natProgram 3) o) (natProgram 1)

/-- Running the program `hostNameProgram o` on `i` returns `hostName (o.run i)`. -/
@[simp] theorem hostNameProgram_run (o : Program I ℕ eI NB) (i : I) : (hostNameProgram o).run i = hostName (o.run i) := by
  simp [hostNameProgram, hostName]

/-! ## Lists -/

section Lists

variable {A : Type} {eA : BitEncoding A}

/-- The length of a list. -/
def lengthProgram (l : Program I (List A) eI (listBitEncoding eA)) : Program I ℕ eI NB := (lengthFramedList eA).comp l

/-- Running the program `lengthProgram l` on `i` returns `(l.run i).length`. -/
@[simp] theorem lengthProgram_run (l : Program I (List A) eI (listBitEncoding eA)) (i : I) :
    (lengthProgram l).run i = (l.run i).length := by
  simp [lengthProgram, lengthFramedList_run]

/-- The reversed list. -/
def revProgram (l : Program I (List A) eI (listBitEncoding eA)) : Program I (List A) eI (listBitEncoding eA) :=
  (reverseFramedList eA).comp l

/-- Running the program `revProgram l` on `i` returns `(l.run i).reverse`. -/
@[simp] theorem revProgram_run (l : Program I (List A) eI (listBitEncoding eA)) (i : I) :
    (revProgram l).run i = (l.run i).reverse := by
  simp [revProgram, reverseFramedList_run]

/-- The first entries of a list. -/
def takeP (n : Program I ℕ eI NB) (l : Program I (List A) eI (listBitEncoding eA)) :
    Program I (List A) eI (listBitEncoding eA) :=
  (takeFramedList eA).comp (n.fanout l)

/-- Running the program `takeP n l` on `i` returns `(l.run i).take (n.run i)`. -/
@[simp] theorem takeP_run (n : Program I ℕ eI NB) (l : Program I (List A) eI (listBitEncoding eA)) (i : I) :
    (takeP n l).run i = (l.run i).take (n.run i) := by
  simp [takeP]

/-- A list without its first entries. -/
def dropP (n : Program I ℕ eI NB) (l : Program I (List A) eI (listBitEncoding eA)) :
    Program I (List A) eI (listBitEncoding eA) :=
  (dropVariableFramedList eA).comp (n.fanout l)

/-- Running the program `dropP n l` on `i` returns `(l.run i).drop (n.run i)`. -/
@[simp] theorem dropP_run (n : Program I ℕ eI NB) (l : Program I (List A) eI (listBitEncoding eA)) (i : I) :
    (dropP n l).run i = (l.run i).drop (n.run i) := by
  simp [dropP]

/-- The concatenation of a list of lists. -/
def flattenProgram (l : Program I (List (List A)) eI (listBitEncoding (listBitEncoding eA))) :
    Program I (List A) eI (listBitEncoding eA) :=
  (flattenFramedList eA).comp l

/-- Running the program `flattenProgram l` on `i` returns `(l.run i).flatten`. -/
@[simp] theorem flattenProgram_run (l : Program I (List (List A)) eI (listBitEncoding (listBitEncoding eA))) (i : I) :
    (flattenProgram l).run i = (l.run i).flatten := by
  simp [flattenProgram]

/-- **The lists of the entries of a list read off the input, concatenated** (`List.flatMap`). -/
def flatMapWithProgram {B : Type} {eB : BitEncoding B} (l : Program I (List A) eI (listBitEncoding eA))
    (body : Program (A × I) (List B) (prodBitEncoding eA eI) (listBitEncoding eB)) :
    Program I (List B) eI (listBitEncoding eB) :=
  flattenProgram (mapWithProgram l body)

/-- Running the program `flatMapWithProgram l body` on `i` returns `(l.run i).flatMap fun a => body.run
(a, i)`. -/
@[simp] theorem flatMapWithProgram_run {B : Type} {eB : BitEncoding B} (l : Program I (List A) eI (listBitEncoding eA))
    (body : Program (A × I) (List B) (prodBitEncoding eA eI) (listBitEncoding eB)) (i : I) :
    (flatMapWithProgram l body).run i = (l.run i).flatMap fun a => body.run (a, i) := by
  simp [flatMapWithProgram, List.flatMap_def]

/-- The entries of a list with their positions. -/
def enumProgram (l : Program I (List A) eI (listBitEncoding eA)) :
    Program I (List (ℕ × A)) eI (listBitEncoding (prodBitEncoding NB eA)) :=
  (enumerateFramedList eA).comp l

/-- Running the program `enumProgram l` on `i` returns `(l.run i).mapIdx fun k a => (k, a)`. -/
@[simp] theorem enumProgram_run (l : Program I (List A) eI (listBitEncoding eA)) (i : I) :
    (enumProgram l).run i = (l.run i).mapIdx fun k a => (k, a) := by
  simp [enumProgram]

/-- **The zip of two lists.** -/
def zipP {B : Type} {eB : BitEncoding B} (d : B) (l₁ : Program I (List A) eI (listBitEncoding eA))
    (l₂ : Program I (List B) eI (listBitEncoding eB)) :
    Program I (List (A × B)) eI (listBitEncoding (prodBitEncoding eA eB)) :=
  (zipFramedListsWithDefault eA eB d).comp ((takeP (lengthProgram l₂) l₁).fanout l₂)

/-- Running the program `zipP d l₁ l₂` on `i` returns `(l₁.run i).zip (l₂.run i)`. -/
@[simp] theorem zipP_run {B : Type} {eB : BitEncoding B} (d : B) (l₁ : Program I (List A) eI (listBitEncoding eA))
    (l₂ : Program I (List B) eI (listBitEncoding eB)) (i : I) :
    (zipP d l₁ l₂).run i = (l₁.run i).zip (l₂.run i) := by
  simp only [zipP, Program.comp_run, Program.fanout_run, zipFramedListsWithDefault_run, takeP_run, lengthProgram_run]
  exact take_mapIdx_eq_zip d _ _

end Lists

/-- The position of a number in a list (its length when it is absent). -/
def idxOfProgram (x : Program I ℕ eI NB) (l : Program I (List ℕ) eI (listBitEncoding NB)) : Program I ℕ eI NB :=
  (firstIndexFramedList NB).comp (x.fanout l)

/-- Running the program `idxOfProgram x l` on `i` returns `(l.run i).idxOf (x.run i)`. -/
@[simp] theorem idxOfProgram_run (x : Program I ℕ eI NB) (l : Program I (List ℕ) eI (listBitEncoding NB)) (i : I) :
    (idxOfProgram x l).run i = (l.run i).idxOf (x.run i) := by
  simp [idxOfProgram, firstIndexFramedList_run]

/-- **A list rotated to start at a number** (`rotateAt`). -/
def rotateAtProgram (a : Program I ℕ eI NB) (l : Program I (List ℕ) eI (listBitEncoding NB)) :
    Program I (List ℕ) eI (listBitEncoding NB) :=
  appP (dropP (idxOfProgram a l) l) (takeP (idxOfProgram a l) l)

/-- Running the program `rotateAtProgram a l` on `i` returns `rotateAt (a.run i) (l.run i)`. -/
@[simp] theorem rotateAtProgram_run (a : Program I ℕ eI NB) (l : Program I (List ℕ) eI (listBitEncoding NB)) (i : I) :
    (rotateAtProgram a l).run i = rotateAt (a.run i) (l.run i) := by
  simp only [rotateAtProgram, appP_run, dropP_run, takeP_run, idxOfProgram_run, rotateAt]
  exact (List.rotate_eq_drop_append_take List.idxOf_le_length).symm

/-- **The first value of a key in a table**, or the default when the key is absent. -/
def lookupDP {V : Type} {eV : BitEncoding V} (k : Program I ℕ eI NB)
    (tbl : Program I (List (ℕ × V)) eI (listBitEncoding (prodBitEncoding NB eV))) (d : Program I V eI eV) :
    Program I V eI eV :=
  optCaseE ((firstOptionalValueForKey NB eV).comp (k.fanout (((mapFramedList (projectFirst NB eV)).comp tbl).fanout
    ((mapFramedList (projectSecond NB eV)).comp tbl)))) (projectFirst eV eI) d

/-- Running the program `lookupDP k tbl d` on `i` returns `((tbl.run i).lookup (k.run i)).getD
(d.run i)`. -/
@[simp] theorem lookupDP_run {V : Type} {eV : BitEncoding V} (k : Program I ℕ eI NB)
    (tbl : Program I (List (ℕ × V)) eI (listBitEncoding (prodBitEncoding NB eV))) (d : Program I V eI eV) (i : I) :
    (lookupDP k tbl d).run i = ((tbl.run i).lookup (k.run i)).getD (d.run i) := by
  have h1 : (projectFirst NB eV).run = Prod.fst := funext fun _ => rfl
  have h2 : (projectSecond NB eV).run = Prod.snd := funext fun _ => rfl
  simp only [lookupDP, optCaseE_run, Program.comp_run, Program.fanout_run, mapFramedList_run,
    firstOptionalValueForKey_run, h1, h2, ← lookup_eq_getElem?_idxOf]
  cases (tbl.run i).lookup (k.run i) <;> rfl

/-- The last `Y` ribbon of a chain of strips from its input (`chainOut`). -/
def chainOutProgram (yIn : Program I ℕ eI NB) (ts : Program I (List (ℕ × ℕ × ℕ)) eI (listBitEncoding (prodBitEncoding NB
    (prodBitEncoding NB NB)))) : Program I ℕ eI NB :=
  getDP (lengthProgram ts) (consP yIn ((mapFramedList ((projectSecond NB NB).comp (projectSecond NB _))).comp ts)) 0

/-- Running the program `chainOutProgram yIn ts` on `i` returns `chainOut (yIn.run i) (ts.run i)`. -/
@[simp] theorem chainOutProgram_run (yIn : Program I ℕ eI NB)
    (ts : Program I (List (ℕ × ℕ × ℕ)) eI (listBitEncoding (prodBitEncoding NB (prodBitEncoding NB NB)))) (i : I) :
    (chainOutProgram yIn ts).run i = chainOut (yIn.run i) (ts.run i) := by
  rw [chainOut_eq]
  simp only [chainOutProgram, getDP_run, lengthProgram_run, consP_run, Program.comp_run, mapFramedList_run]
  rfl

end Ctx

end SymPlGH.Record.Direct.CoreProg
