module

public import SymPlGH.Evaluation.Odd.Record.Tree.TreePrintProgram

/-!
# The token step of the printing stack as a program

Theorem 15.20 (the two trees are printed in polynomial time).

The tables of the printer are read by programs (`mulProgram`, `invProgram`, `inLettersProgram`), the
steps of a coded tree and of a coded cup tree at a descriptor (`stepFlatProgram`,
`cupStepFlatProgram`) and the token step of the printing stack (`printStepProgram`) are structured
programs computing `stepFlat`, `cupStepFlat` and `printStep`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

namespace TreePrint

open SymPlGH.Complexity SymPlGH.Complexity.Structured TreeFold

local notation "NB" => natBitEncoding
local notation "NL" => listBitEncoding natBitEncoding
local notation "BB" => boolBitEncoding
local notation "NN" => prodBitEncoding natBitEncoding natBitEncoding
local notation "AB" => prodBitEncoding (listBitEncoding natBitEncoding) (listBitEncoding natBitEncoding)
local notation "OA" => optionBitEncoding (prodBitEncoding (listBitEncoding natBitEncoding)
  (listBitEncoding natBitEncoding))
local notation "DB" => prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)

variable (T : PTables)

/-- The product of two label codes, read from the table. -/
def mulProgram : Program (ℕ × ℕ) ℕ NN NB := by
  let mem := lessThan.comp (((firstIndexFramedList NN).comp ((Program.identity NN).fanout
    (constant NN (listBitEncoding NN) T.mulKeys))).fanout (constant NN NB T.mulKeys.length))
  let val := fixedFiniteValueTableProgram NN NB T.mulKeys T.mulVal 0
  exact (selectByBool NB).comp (mem.fanout (val.fanout (constant NN NB 0)))

/-- Running `mulProgram` multiplies codes. -/
@[simp] theorem mulProgram_run (a b : ℕ) : (mulProgram T).run (a, b) = T.mulNat a b := by
  simp only [mulProgram, Program.comp_run, Program.fanout_run, Program.identity_run, constant_run,
    firstIndexFramedList_run, lessThan_run, fixedFiniteValueTableProgram_run, selectByBool_run,
    lookup_table, PTables.mulNat]
  by_cases h : (a, b) ∈ T.mulKeys
  · simp [h, List.idxOf_lt_length_of_mem h]
  · simp [h]

/-- The inverse of a label code, read from the table. -/
def invProgram : Program ℕ ℕ NB NB := by
  let mem := lessThan.comp (((firstIndexFramedList NB).comp ((Program.identity NB).fanout
    (constant NB NL T.invKeys))).fanout (constant NB NB T.invKeys.length))
  let val := fixedFiniteValueTableProgram NB NB T.invKeys T.invVal 0
  exact (selectByBool NB).comp (mem.fanout (val.fanout (constant NB NB 0)))

/-- Running `invProgram` inverts codes. -/
@[simp] theorem invProgram_run (a : ℕ) : (invProgram T).run a = T.invNat a := by
  simp only [invProgram, Program.comp_run, Program.fanout_run, Program.identity_run, constant_run,
    firstIndexFramedList_run, lessThan_run, fixedFiniteValueTableProgram_run, selectByBool_run,
    lookup_table, PTables.invNat]
  by_cases h : a ∈ T.invKeys
  · simp [h, List.idxOf_lt_length_of_mem h]
  · simp [h]

/-- The input letters of a coupon code, read from the table. -/
def inLettersProgram : Program ℕ (List ℕ) NB NL :=
  (selectFramedListGetD NL []).comp ((Program.identity NB).fanout (constant NB (listBitEncoding NL) T.inTable))

/-- Running `inLettersProgram` gives the input letters. -/
@[simp] theorem inLettersProgram_run (k : ℕ) : (inLettersProgram T).run k = T.inLetters k := by
  simp [inLettersProgram, selectFramedListGetD_run, PTables.inLetters, List.getD_eq_getElem?_getD]

/-- The test `x = c` for a fixed code. -/
def isNat {I : Type} {IE : BitEncoding I} (c : ℕ) (x : Program I ℕ IE NB) : Program I Bool IE BB :=
  equal.comp (x.fanout (constant IE NB c))

/-- Running `isNat c` tests equality with `c`. -/
@[simp] theorem isNat_run {I : Type} {IE : BitEncoding I} (c : ℕ) (x : Program I ℕ IE NB) (v : I) :
    (isNat c x).run v = decide (x.run v = c) := by
  simp [isNat, equal_run]

/-- The test `x = y`. -/
def eqNat {I : Type} {IE : BitEncoding I} (x y : Program I ℕ IE NB) : Program I Bool IE BB :=
  equal.comp (x.fanout y)

/-- Running `eqNat` tests equality. -/
@[simp] theorem eqNat_run {I : Type} {IE : BitEncoding I} (x y : Program I ℕ IE NB) (v : I) :
    (eqNat x y).run v = decide (x.run v = y.run v) := by
  simp [eqNat, equal_run]

/-- Conjunction. -/
def andB {I : Type} {IE : BitEncoding I} (x y : Program I Bool IE BB) : Program I Bool IE BB :=
  andBoolProgram.comp (x.fanout y)

/-- Running `andB` is the conjunction. -/
@[simp] theorem andB_run {I : Type} {IE : BitEncoding I} (x y : Program I Bool IE BB) (v : I) :
    (andB x y).run v = (x.run v && y.run v) := by
  simp [andB]

/-- The step program from its context. -/
def substAt' {I : Type} {IE : BitEncoding I} (h p ν : Program I ℕ IE NB) (N ts l : Program I (List ℕ) IE NL) :
    Program I (List ℕ × List ℕ) IE AB :=
  (substProgram T.nL).comp ((h.fanout (p.fanout (ν.fanout (N.fanout ts)))).fanout l)

/-- Running `substAt'` computes the numeric substitution. -/
@[simp] theorem substAt'_run {I : Type} {IE : BitEncoding I} (h p ν : Program I ℕ IE NB)
    (N ts l : Program I (List ℕ) IE NL) (v : I) :
    (substAt' T h p ν N ts l).run v =
      substFTN (T.twistN (h.run v)) (p.run v) (ν.run v) (N.run v) (l.run v, ts.run v) := by
  simp only [substAt', Program.comp_run, Program.fanout_run, substProgram_run]
  rfl

local notation "SI" => prodBitEncoding (prodBitEncoding (listBitEncoding natBitEncoding)
  (listBitEncoding natBitEncoding)) (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))

/-- **The step of a coded tree at a descriptor.** -/
def stepFlatProgram : Program ((List ℕ × List ℕ) × PDesc) (Option (List ℕ × List ℕ)) SI OA := by
  let A : Program ((List ℕ × List ℕ) × PDesc) (List ℕ × List ℕ) SI AB := projectFirst AB DB
  let tree := (projectFirst NL NL).comp A
  let ts := (projectSecond NL NL).comp A
  let d : Program ((List ℕ × List ℕ) × PDesc) PDesc SI DB := projectSecond AB DB
  let tag := (projectFirst NB NL).comp d
  let ds := (projectSecond NB NL).comp d
  let at_ := fun (j : ℕ) => dAt j ds
  let one := constant SI NB T.one
  let mul := fun (x y : Program ((List ℕ × List ℕ) × PDesc) ℕ SI NB) => (mulProgram T).comp (x.fanout y)
  let ok7 := andB (eqNat (at_ 3) one) (andB (eqNat (at_ 6) one) (andB (eqNat (mul (at_ 3) (at_ 4)) (at_ 2))
    (eqNat (mul (at_ 2) (at_ 6)) (at_ 5))))
  let ok8 := andB (eqNat (at_ 3) one) (andB (eqNat (at_ 7) one) (andB (eqNat (mul (at_ 3) (at_ 4)) (at_ 2))
    (andB (eqNat (mul (at_ 2) (at_ 7)) (at_ 6)) (eqNat (at_ 4) one))))
  let k := at_ 1
  let out := canonProgram.comp ((lettersProgram T.toFoldTables).comp k)
  let empty := isNat 0 ((lengthFramedList NB).comp ((inLettersProgram T).comp k))
  let ins := substAt' T (at_ 4) (afterLetterProgram.comp ((at_ 0).fanout ts))
    (affine 7 8 (plusMul T.nC k (at_ 4))) out ts tree
  let grw := substAt' T (at_ 4) (letterPosProgram.comp ((at_ 0).fanout ts))
    (affine 3 8 (plusMul T.nC k (at_ 4))) out ts tree
  let rd := substAt' T one (letterPosProgram.comp ((at_ 0).fanout ts))
    (affine 5 8 (plusMul T.nL (at_ 1) (at_ 5))) (canonProgram.comp ((singletonFramedList NB).comp (at_ 1)))
    ts tree
  let some_ := fun (x : Program ((List ℕ × List ℕ) × PDesc) (List ℕ × List ℕ) SI AB) => (optionSome AB).comp x
  let none_ := constant SI OA none
  let sel := selectByBool OA
  exact sel.comp ((isNat 7 tag).fanout ((sel.comp (ok7.fanout ((sel.comp (empty.fanout
    ((some_ ins).fanout (some_ grw)))).fanout none_))).fanout
    (sel.comp ((isNat 8 tag).fanout ((sel.comp (ok8.fanout ((some_ rd).fanout none_))).fanout none_)))))

/-- Running `stepFlatProgram` computes the flat step. -/
theorem stepFlatProgram_run (A : List ℕ × List ℕ) (d : PDesc) :
    (stepFlatProgram T).run (A, d) = stepFlat T A d := by
  simp only [stepFlatProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    dAt_run, constant_run, mulProgram_run, eqNat_run, isNat_run, andB_run, lettersProgram_run,
    canonProgram_run, inLettersProgram_run, lengthFramedList_run, afterLetterProgram_run,
    letterPosProgram_run, singletonFramedList_run, affine_run, plusMul_run, substAt'_run, optionSome_run,
    selectByBool_run, Bool.and_eq_true, decide_eq_true_eq, List.length_eq_zero_iff]
  unfold stepFlat PTables.kgN PTables.readN
  by_cases h7 : d.1 = 7
  · simp [h7]
  · by_cases h8 : d.1 = 8
    · simp [h8]
    · simp [h7, h8]

/-- **The step of a coded cup tree at a descriptor.** -/
def cupStepFlatProgram : Program ((List ℕ × List ℕ) × PDesc) (Option (List ℕ × List ℕ)) SI OA := by
  let A : Program ((List ℕ × List ℕ) × PDesc) (List ℕ × List ℕ) SI AB := projectFirst AB DB
  let tree := (projectFirst NL NL).comp A
  let ts := (projectSecond NL NL).comp A
  let d : Program ((List ℕ × List ℕ) × PDesc) PDesc SI DB := projectSecond AB DB
  let tag := (projectFirst NB NL).comp d
  let ds := (projectSecond NB NL).comp d
  let at_ := fun (j : ℕ) => dAt j ds
  let one := constant SI NB T.one
  let mul := fun (x y : Program ((List ℕ × List ℕ) × PDesc) ℕ SI NB) => (mulProgram T).comp (x.fanout y)
  let ok := andB (isNat 7 tag) (andB (eqNat (at_ 3) one) (andB (eqNat (at_ 6) one)
    (andB (eqNat (mul (at_ 3) (at_ 4)) (at_ 2)) (eqNat (mul (at_ 2) (at_ 6)) (at_ 5)))))
  let k := at_ 1
  let cup := substAt' T ((invProgram T).comp (at_ 4))
    (multiplication.comp ((constant SI NB 2).fanout (at_ 0)))
    (affine 4 8 (plusMul T.nC k (at_ 4))) (canonProgram.comp ((inLettersProgram T).comp k)) ts tree
  exact (selectByBool OA).comp (ok.fanout (((optionSome AB).comp cup).fanout (constant SI OA none)))

/-- Running `cupStepFlatProgram` computes the flat cup step. -/
theorem cupStepFlatProgram_run (A : List ℕ × List ℕ) (d : PDesc) :
    (cupStepFlatProgram T).run (A, d) = cupStepFlat T A d := by
  simp only [cupStepFlatProgram, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, dAt_run, constant_run, mulProgram_run, invProgram_run, eqNat_run, isNat_run,
    andB_run, canonProgram_run, inLettersProgram_run, multiplication_run, affine_run, plusMul_run,
    substAt'_run, optionSome_run, selectByBool_run, Bool.and_eq_true, decide_eq_true_eq]
  unfold cupStepFlat PTables.kgN
  by_cases h7 : d.1 = 7
  · simp [h7]
  · simp [h7]

end TreePrint

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Evaluation.Odd.Record

namespace TreePrint

open SymPlGH.Complexity SymPlGH.Complexity.Structured TreeFold

local notation "NB" => natBitEncoding
local notation "NL" => listBitEncoding natBitEncoding
local notation "BB" => boolBitEncoding
local notation "AB" => prodBitEncoding (listBitEncoding natBitEncoding) (listBitEncoding natBitEncoding)
local notation "OA" => optionBitEncoding (prodBitEncoding (listBitEncoding natBitEncoding)
  (listBitEncoding natBitEncoding))
local notation "DB" => prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)
local notation "PE" => prodBitEncoding (listBitEncoding natBitEncoding) (prodBitEncoding natBitEncoding
  (prodBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))
    (prodBitEncoding (optionBitEncoding (prodBitEncoding (listBitEncoding natBitEncoding)
      (listBitEncoding natBitEncoding))) (optionBitEncoding (prodBitEncoding
        (listBitEncoding natBitEncoding) (listBitEncoding natBitEncoding))))))
local notation "TLB" => prodBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))
  (listBitEncoding natBitEncoding)

variable (T : PTables)

/-- The parts of an entry. -/
def eWord {I : Type} {IE : BitEncoding I} (e : Program I PEntry IE PE) : Program I (List ℕ) IE NL :=
  (projectFirst NL _).comp e
/-- The program reading the top of an entry. -/
def eTop {I : Type} {IE : BitEncoding I} (e : Program I PEntry IE PE) : Program I ℕ IE NB :=
  (projectFirst NB _).comp ((projectSecond NL _).comp e)
/-- The program reading the description of an entry. -/
def eDesc {I : Type} {IE : BitEncoding I} (e : Program I PEntry IE PE) : Program I PDesc IE DB :=
  (projectFirst DB _).comp ((projectSecond NB _).comp ((projectSecond NL _).comp e))
/-- The program reading the tree of an entry. -/
def eTree {I : Type} {IE : BitEncoding I} (e : Program I PEntry IE PE) :
    Program I (Option (List ℕ × List ℕ)) IE OA :=
  (projectFirst OA OA).comp ((projectSecond DB _).comp ((projectSecond NB _).comp ((projectSecond NL _).comp e)))
/-- The program reading the cup tree of an entry. -/
def eCup {I : Type} {IE : BitEncoding I} (e : Program I PEntry IE PE) :
    Program I (Option (List ℕ × List ℕ)) IE OA :=
  (projectSecond OA OA).comp ((projectSecond DB _).comp ((projectSecond NB _).comp ((projectSecond NL _).comp e)))

/-- Build an entry. -/
def mkEntry {I : Type} {IE : BitEncoding I} (w : Program I (List ℕ) IE NL) (top : Program I ℕ IE NB)
    (d : Program I PDesc IE DB) (t c : Program I (Option (List ℕ × List ℕ)) IE OA) : Program I PEntry IE PE :=
  w.fanout (top.fanout (d.fanout (t.fanout c)))

/-- Running `mkEntry` assembles the entry. -/
@[simp] theorem mkEntry_run {I : Type} {IE : BitEncoding I} (w : Program I (List ℕ) IE NL)
    (top : Program I ℕ IE NB) (d : Program I PDesc IE DB) (t c : Program I (Option (List ℕ × List ℕ)) IE OA)
    (v : I) : (mkEntry w top d t c).run v = (w.run v, (top.run v, (d.run v, (t.run v, c.run v)))) := rfl

/-- Running `eWord` reads the word. -/
@[simp] theorem eWord_run {I : Type} {IE : BitEncoding I} (e : Program I PEntry IE PE) (v : I) :
    (eWord e).run v = (e.run v).1 := rfl
/-- Running `eTop` reads the top. -/
@[simp] theorem eTop_run {I : Type} {IE : BitEncoding I} (e : Program I PEntry IE PE) (v : I) :
    (eTop e).run v = (e.run v).2.1 := rfl
/-- Running `eDesc` reads the description. -/
@[simp] theorem eDesc_run {I : Type} {IE : BitEncoding I} (e : Program I PEntry IE PE) (v : I) :
    (eDesc e).run v = (e.run v).2.2.1 := rfl
/-- Running `eTree` reads the tree. -/
@[simp] theorem eTree_run {I : Type} {IE : BitEncoding I} (e : Program I PEntry IE PE) (v : I) :
    (eTree e).run v = (e.run v).2.2.2.1 := rfl
/-- Running `eCup` reads the cup tree. -/
@[simp] theorem eCup_run {I : Type} {IE : BitEncoding I} (e : Program I PEntry IE PE) (v : I) :
    (eCup e).run v = (e.run v).2.2.2.2 := rfl

/-- **The descriptor of a tensor product** as a program. -/
def tensDProgram : Program (ℕ × (PDesc × PDesc)) PDesc (prodBitEncoding NB (prodBitEncoding DB DB)) DB := by
  let I := prodBitEncoding NB (prodBitEncoding DB DB)
  let c : Program (ℕ × (PDesc × PDesc)) ℕ I NB := projectFirst NB _
  let df : Program (ℕ × (PDesc × PDesc)) PDesc I DB := (projectFirst DB DB).comp (projectSecond NB _)
  let dg : Program (ℕ × (PDesc × PDesc)) PDesc I DB := (projectSecond DB DB).comp (projectSecond NB _)
  let tf := (projectFirst NB NL).comp df
  let tg := (projectFirst NB NL).comp dg
  let lf := (projectSecond NB NL).comp df
  let lg := (projectSecond NB NL).comp dg
  let both := fun (a b : ℕ) => andB (isNat a tf) (isNat b tg)
  let mk := fun (tag : ℕ) (xs : Program (ℕ × (PDesc × PDesc)) (List ℕ) I NL) => (constant I NB tag).fanout xs
  let fixed := fun (xs : List (Program (ℕ × (PDesc × PDesc)) ℕ I NB)) => listFixedPrograms I NB xs
  let r5 := mk 5 (fixed [dAt 0 lf, dAt 0 lg, c, dAt 1 lf, dAt 1 lg])
  let r6 := mk 6 (fixed [dAt 0 lf, dAt 0 lg, c, dAt 1 lf, dAt 1 lg, dAt 2 lg])
  let r7 := mk 7 ((appendFramedList NB).comp (lf.fanout (fixed [c, dAt 1 lg])))
  let r8 := mk 8 ((appendFramedList NB).comp (lf.fanout (fixed [c, dAt 1 lg])))
  let r4 := mk 4 (constant I NL [])
  let sel := selectByBool DB
  exact sel.comp ((both 1 0).fanout (r5.fanout (sel.comp ((both 1 2).fanout (r6.fanout
    (sel.comp ((both 5 1).fanout (r7.fanout (sel.comp ((both 6 1).fanout (r8.fanout r4)))))))))))

/-- Running `tensDProgram` computes the tensor description. -/
theorem tensDProgram_run (c : ℕ) (df dg : PDesc) : tensDProgram.run (c, (df, dg)) = tensD c df dg := by
  simp only [tensDProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    dAt_run, constant_run, listFixedPrograms_run, List.map_cons, List.map_nil, isNat_run, andB_run,
    appendFramedList_run, selectByBool_run, tensD, Bool.and_eq_true]
  by_cases h1 : df.1 = 1 <;> by_cases h2 : dg.1 = 0 <;> by_cases h3 : dg.1 = 2 <;> by_cases h4 : df.1 = 5 <;>
    by_cases h5 : dg.1 = 1 <;> by_cases h6 : df.1 = 6 <;> simp [h1, h2, h3, h4, h5, h6]

/-- The coded tree of a state. -/
def stateFTProgram : Program (ℕ × ℕ) (List ℕ × List ℕ) (prodBitEncoding NB NB) AB := by
  let I := prodBitEncoding NB NB
  let k : Program (ℕ × ℕ) ℕ I NB := projectFirst NB NB
  let g : Program (ℕ × ℕ) ℕ I NB := projectSecond NB NB
  let canon := canonProgram.comp ((lettersProgram T.toFoldTables).comp k)
  exact ((consFramedList NB).comp ((twoMulAddOne.comp (affine 2 8 (plusMul T.nC k g))).fanout
    ((mapFramedList (multiplication.comp ((constant NB NB 2).fanout (Program.identity NB)))).comp canon))).fanout
    canon

/-- Running `stateFTProgram` computes the state flat tree. -/
theorem stateFTProgram_run (k g : ℕ) : (stateFTProgram T).run (k, g) = stateFT T k g := by
  simp [stateFTProgram, stateFT, consFramedList_run, mapFramedList_run, multiplication_run,
    PTables.kgN]

/-- The juxtaposition of two coded trees. -/
def pairCombine : Program ((List ℕ × List ℕ) × (List ℕ × List ℕ)) (List ℕ × List ℕ)
    (prodBitEncoding AB AB) AB := by
  let A : Program ((List ℕ × List ℕ) × (List ℕ × List ℕ)) (List ℕ × List ℕ) (prodBitEncoding AB AB) AB :=
    projectFirst AB AB
  let A' : Program ((List ℕ × List ℕ) × (List ℕ × List ℕ)) (List ℕ × List ℕ) (prodBitEncoding AB AB) AB :=
    projectSecond AB AB
  let toks := (appendFramedList NB).comp (((projectFirst NL NL).comp A).fanout ((projectFirst NL NL).comp A'))
  let tys := (appendFramedList NB).comp (((projectSecond NL NL).comp A).fanout ((projectSecond NL NL).comp A'))
  exact ((consFramedList NB).comp ((constant _ NB 1).fanout toks)).fanout tys

/-- Running `pairCombine` pairs two flat trees. -/
@[simp] theorem pairCombine_run (A A' : List ℕ × List ℕ) :
    pairCombine.run (A, A') = (1 :: (A.1 ++ A'.1), A.2 ++ A'.2) := by
  simp [pairCombine, consFramedList_run, appendFramedList_run]

/-- The juxtaposition of two optional coded trees, as a function. -/
def pairOptFn : Option (List ℕ × List ℕ) → Option (List ℕ × List ℕ) → Option (List ℕ × List ℕ)
  | some A, some A' => some (1 :: (A.1 ++ A'.1), A.2 ++ A'.2)
  | _, _ => none

/-- The paired flat tree is the pairing of the two trees when the product of the top codes is `c`,
    and undefined otherwise. -/
theorem pairFT_eq (c : ℕ) (f g : PEntry) :
    pairFT T c f g = if T.mulNat f.2.1 g.2.1 = c then pairOptFn f.2.2.2.1 g.2.2.2.1 else none := by
  unfold pairFT
  split_ifs
  · cases f.2.2.2.1 <;> cases g.2.2.2.1 <;> rfl
  · rfl

/-- The juxtaposition of two optional coded trees. -/
def pairOpt : Program (Option (List ℕ × List ℕ) × Option (List ℕ × List ℕ)) (Option (List ℕ × List ℕ))
    (prodBitEncoding OA OA) OA := by
  let inner : Program ((List ℕ × List ℕ) × (List ℕ × List ℕ)) (Option (List ℕ × List ℕ))
      (prodBitEncoding AB AB) OA :=
    (optionSome AB).comp (pairCombine.comp ((projectSecond AB AB).fanout (projectFirst AB AB)))
  let mid : Program ((List ℕ × List ℕ) × Option (List ℕ × List ℕ)) (Option (List ℕ × List ℕ))
      (prodBitEncoding AB OA) OA :=
    (bindOptionWithRetained inner ([], [])).comp ((projectSecond AB OA).fanout (projectFirst AB OA))
  exact bindOptionWithRetained mid ([], [])

/-- Running `pairOpt` pairs the options. -/
theorem pairOpt_run (o o' : Option (List ℕ × List ℕ)) : pairOpt.run (o, o') = pairOptFn o o' := by
  cases o <;> cases o' <;> simp [pairOpt, bindOptionWithRetained_run, pairOptFn]

end TreePrint

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Evaluation.Odd.Record

namespace TreePrint

open SymPlGH.Complexity SymPlGH.Complexity.Structured TreeFold

local notation "NB" => natBitEncoding
local notation "NL" => listBitEncoding natBitEncoding
local notation "BB" => boolBitEncoding
local notation "AB" => prodBitEncoding (listBitEncoding natBitEncoding) (listBitEncoding natBitEncoding)
local notation "OA" => optionBitEncoding (prodBitEncoding (listBitEncoding natBitEncoding)
  (listBitEncoding natBitEncoding))
local notation "DB" => prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)
local notation "PE" => prodBitEncoding (listBitEncoding natBitEncoding) (prodBitEncoding natBitEncoding
  (prodBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))
    (prodBitEncoding (optionBitEncoding (prodBitEncoding (listBitEncoding natBitEncoding)
      (listBitEncoding natBitEncoding))) (optionBitEncoding (prodBitEncoding
        (listBitEncoding natBitEncoding) (listBitEncoding natBitEncoding))))))
local notation "TLB" => prodBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))
  (listBitEncoding natBitEncoding)
local notation "PSB" => listBitEncoding (prodBitEncoding (listBitEncoding natBitEncoding) (prodBitEncoding natBitEncoding
  (prodBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))
    (prodBitEncoding (optionBitEncoding (prodBitEncoding (listBitEncoding natBitEncoding)
      (listBitEncoding natBitEncoding))) (optionBitEncoding (prodBitEncoding
        (listBitEncoding natBitEncoding) (listBitEncoding natBitEncoding)))))))

variable (T : PTables)

/-- **The token step of the printing stack** as a program. -/
def printStepProgram : Program (List PEntry × (ExprToken × List ℕ)) (List PEntry)
    (prodBitEncoding PSB TLB) PSB := by
  let I := prodBitEncoding PSB TLB
  let st : Program (List PEntry × (ExprToken × List ℕ)) (List PEntry) I PSB := projectFirst PSB TLB
  let tl : Program (List PEntry × (ExprToken × List ℕ)) (ExprToken × List ℕ) I TLB := projectSecond PSB TLB
  let tok := (projectFirst (prodBitEncoding NB NL) NL).comp tl
  let labs := (projectSecond (prodBitEncoding NB NL) NL).comp tl
  let tag := (projectFirst NB NL).comp tok
  let pay := (projectSecond NB NL).comp tok
  let c := dAt 0 labs
  let s0 := (selectFramedListGetD PE pdflt).comp ((constant I NB 0).fanout st)
  let s1 := (selectFramedListGetD PE pdflt).comp ((constant I NB 1).fanout st)
  let rest := (dropVariableFramedList PE).comp ((constant I NB 2).fanout st)
  let cmp := eqNat ((mulProgram T).comp ((eTop s0).fanout (eTop s1))) c
  let tns := eqNat ((mulProgram T).comp ((eTop s1).fanout (eTop s0))) c
  let noneP := constant I OA none
  let selO := selectByBool OA
  let compT := selO.comp (cmp.fanout (((bindOptionWithRetained (stepFlatProgram T) ([], [])).comp
    ((eTree s1).fanout (eDesc s0))).fanout noneP))
  let compC := selO.comp (cmp.fanout (((bindOptionWithRetained (cupStepFlatProgram T) ([], [])).comp
    ((eCup s0).fanout (eDesc s1))).fanout noneP))
  let e3 := mkEntry (eWord s0) c (constant I DB (3, [])) compT compC
  let e4 := mkEntry ((appendFramedList NB).comp ((eWord s1).fanout (eWord s0))) c
    (tensDProgram.comp (c.fanout ((eDesc s1).fanout (eDesc s0))))
    (selO.comp (tns.fanout ((pairOpt.comp ((eTree s1).fanout (eTree s0))).fanout noneP))) noneP
  let k := dAt 0 pay
  let e0 := mkEntry ((lettersProgram T.toFoldTables).comp k) c
    ((constant I NB 0).fanout (listFixedPrograms I NB [k, c]))
    ((optionSome AB).comp ((stateFTProgram T).comp (k.fanout c))) noneP
  let e1 := mkEntry pay c ((constant I NB 1).fanout (listFixedPrograms I NB [(lengthFramedList NB).comp pay, c]))
    noneP (selO.comp ((isNat T.one c).fanout ((constant I OA (some ([3, 0], [0]))).fanout noneP)))
  let e2 := mkEntry pay c ((constant I NB 2).fanout (listFixedPrograms I NB [k, c, dAt 1 labs])) noneP noneP
  let push := fun (e : Program (List PEntry × (ExprToken × List ℕ)) PEntry I PE)
      (r : Program (List PEntry × (ExprToken × List ℕ)) (List PEntry) I PSB) =>
    (consFramedList PE).comp (e.fanout r)
  let sel := selectByBool PSB
  exact sel.comp ((isNat 3 tag).fanout ((push e3 rest).fanout (sel.comp ((isNat 4 tag).fanout
    ((push e4 rest).fanout (sel.comp ((isNat 0 tag).fanout ((push e0 st).fanout (sel.comp ((isNat 1 tag).fanout
      ((push e1 st).fanout (push e2 st))))))))))))

/-- Running `printStepProgram` performs the print step. -/
theorem printStepProgram_run (st : List PEntry) (tok : ExprToken) (labs : List ℕ) :
    (printStepProgram T).run (st, (tok, labs)) = printStep T st (tok, labs) := by
  simp only [printStepProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    dAt_run, constant_run, selectFramedListGetD_run, dropVariableFramedList_run, eqNat_run, isNat_run,
    mulProgram_run, eTop_run, eTree_run, eCup_run, eDesc_run, eWord_run, mkEntry_run,
    bindOptionWithRetained_run, stepFlatProgram_run, cupStepFlatProgram_run, appendFramedList_run,
    tensDProgram_run, pairOpt_run, lettersProgram_run, listFixedPrograms_run, List.map_cons, List.map_nil,
    optionSome_run, stateFTProgram_run, lengthFramedList_run, consFramedList_run, selectByBool_run,
    decide_eq_true_eq]
  unfold printStep compFT compCup
  rw [pairFT_eq]
  simp only [List.getD_eq_getElem?_getD]
  by_cases h3 : tok.1 = 3
  · simp [h3]
  · by_cases h4 : tok.1 = 4
    · simp [h4]
    · by_cases h0 : tok.1 = 0
      · simp [h0]
      · by_cases h1 : tok.1 = 1
        · simp [h1]
        · simp [h3, h4, h0, h1]

end TreePrint

end SymPlGH.Evaluation.Odd.Record
