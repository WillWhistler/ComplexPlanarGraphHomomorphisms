module

public import SymPlGH.Evaluation.Odd.Record.Tree.TreeStepTests
public import SymPlGH.Evaluation.Odd.Record.Tree.TreeStartFrame
public import SymPlGH.Evaluation.Odd.Record.Tree.TreePrintTables
public import SymPlGH.Complexity.Structured.FramedListSplitLengths
public import SymPlGH.Complexity.Structured.FramedListPrefixRange
public import SymPlGH.Complexity.Structured.FramedListAnyBool

/-!
# The programs of the tree steps

Lemmas 12.7, 12.8, 15.23 and 15.24.

From the token word of a compiled expression, the keep test (`keepTestProgram`) and the kernel test
(`sameTestProgram`) of a step are structured programs computing `keepSem` and `sameSem`. With the number of steps read
from the stack reading (`treeCountProgram`), the markers of the legs (`treeLegsProgram`) and the test that the
expression has labels (`treeLabelledProgram`) they are the programs of the tree steps (`treeStepPrograms`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Evaluation.Odd.States
open SymPlGH SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open TreePrint
open RecordDatum (allDecodedSem keyAt keyEqSem)
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "NB" => natBitEncoding
local notation "BB" => boolBitEncoding
local notation "NL" => listBitEncoding natBitEncoding
local notation "TKB" => prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)
local notation "AB" => prodBitEncoding (listBitEncoding natBitEncoding) (listBitEncoding natBitEncoding)
local notation "PB" => prodBitEncoding natBitEncoding natBitEncoding
local notation "DB" => prodBitEncoding natBitEncoding boolBitEncoding
local notation "RB" => listBitEncoding (prodBitEncoding natBitEncoding natBitEncoding)
local notation "WB" => listBitEncoding (prodBitEncoding natBitEncoding boolBitEncoding)
local notation "E7" => prodBitEncoding WB NL
local notation "E6" => prodBitEncoding RB E7
local notation "E5" => prodBitEncoding DB E6
local notation "E4" => prodBitEncoding NB E5
local notation "E3" => prodBitEncoding NB E4
local notation "E2" => prodBitEncoding NB E3

/-! ### Combinators -/

/-- **A test of every entry of a list** as a program. -/
def allOf {α : Type} {ea : BitEncoding α} (P : Program α Bool ea BB) : Program (List α) Bool (listBitEncoding ea) BB :=
  (allBoolFramedListProgram.comp (mapFramedList P)).transport (fun l => l.all P.run) (fun l => by
    simp only [Program.comp_run, mapFramedList_run, ProductValues.allBool_map])

/-- Running `allOf P` tests that every element satisfies `P`. -/
@[simp] theorem allOf_run {α : Type} {ea : BitEncoding α} (P : Program α Bool ea BB) (l : List α) :
    (allOf P).run l = l.all P.run := rfl

/-- **The positions of a list** as a program. -/
def positionsProgram {α : Type} (ea : BitEncoding α) : Program (List α) (List ℕ) (listBitEncoding ea) NL :=
  ((framedPrefixRange ea).comp ((lengthFramedList ea).fanout (Program.identity (listBitEncoding ea)))).transport
    (fun l => List.range l.length) (fun l => by
      simp only [Program.comp_run, Program.fanout_run, lengthFramedList_run, Program.identity_run,
        framedPrefixRange_run, min_self])

/-- Running `positionsProgram` gives the index range. -/
@[simp] theorem positionsProgram_run {α : Type} (ea : BitEncoding α) (l : List α) :
    (positionsProgram ea).run l = List.range l.length := rfl

/-- Disjunction. -/
def orB {I : Type} {IE : BitEncoding I} (x y : Program I Bool IE BB) : Program I Bool IE BB :=
  orBoolProgram.comp (x.fanout y)

/-- Running `orB` is the disjunction. -/
@[simp] theorem orB_run {I : Type} {IE : BitEncoding I} (x y : Program I Bool IE BB) (v : I) :
    (orB x y).run v = (x.run v || y.run v) := rfl

/-- Negation. -/
def notB {I : Type} {IE : BitEncoding I} (x : Program I Bool IE BB) : Program I Bool IE BB :=
  (ofFiniteDomain BB BB (fun b => !b)).comp x

/-- Running `notB` is the negation. -/
@[simp] theorem notB_run {I : Type} {IE : BitEncoding I} (x : Program I Bool IE BB) (v : I) :
    (notB x).run v = !x.run v := rfl

/-- The token word in the encoding of lists of tokens. -/
def tokensAsList : Program (List ExprToken) (List ExprToken) tokensBits (listBitEncoding TKB) :=
  Program.identity tokensBits

/-- Running `tokensAsList` is the identity. -/
@[simp] theorem tokensAsList_run (toks : List ExprToken) : tokensAsList.run toks = toks := rfl

/-- The number of labels of the first part of an entry. -/
def pArity1 {I : Type} {IE : BitEncoding I} (x : Program I SEntry IE seEntryBits) : Program I ℕ IE NB :=
  (projectFirst NB E5).comp ((projectSecond NB E4).comp ((projectSecond NB E3).comp ((projectSecond NB E2).comp x)))

/-- Running `pArity1` reads the first arity. -/
@[simp] theorem pArity1_run {I : Type} {IE : BitEncoding I} (x : Program I SEntry IE seEntryBits) (v : I) :
    (pArity1 x).run v = seArity1 (x.run v) := rfl

/-- The step count of an expression is at most its number of tokens. -/
theorem seSteps_le_length {n : ℕ} {S : CouponSignature n} :
    ∀ {u v : List (Fin n)} (e : Expr S u v), seSteps (seOf e) ≤ e.tokens.length
  | _, _, .coupon _ => by simp [seOf, seLeaf, seSteps, Expr.tokens]
  | _, _, .id _ => by simp [seOf, seLeaf, seSteps, Expr.tokens]
  | _, _, .read _ => by simp [seOf, seLeaf, seSteps, Expr.tokens]
  | _, _, .comp f g => by
    have h1 := seSteps_le_length f
    have h2 := seSteps_le_length g
    simp only [seOf, seSteps_seComp, Expr.tokens, List.length_append, List.length_singleton]
    omega
  | _, _, .tensor f g => by
    have h1 := seSteps_le_length f
    have h2 := seSteps_le_length g
    simp only [seOf, seSteps_seTensor, Expr.tokens, List.length_append, List.length_singleton]
    omega

/-! ### Tests read from the entry of the stack reading -/

section Entry

variable {d q : ℕ}

local notation "OD" => optionBitEncoding (finBitEncoding d)

/-- The test of one position for `allDecodedSem`. -/
def decodedAtProgram : Program (ℕ × ((SEntry × List (Option (Fin d))) × ℕ)) Bool
    (prodBitEncoding NB (prodBitEncoding (prodBitEncoding seEntryBits (listBitEncoding OD)) NB)) BB :=
  let IE := prodBitEncoding NB (prodBitEncoding (prodBitEncoding seEntryBits (listBitEncoding OD)) NB)
  let p : Program _ ℕ IE NB := projectFirst NB (prodBitEncoding (prodBitEncoding seEntryBits (listBitEncoding OD)) NB)
  let E : Program _ SEntry IE seEntryBits := (projectFirst seEntryBits (listBitEncoding OD)).comp
    ((projectFirst (prodBitEncoding seEntryBits (listBitEncoding OD)) NB).comp
      (projectSecond NB (prodBitEncoding (prodBitEncoding seEntryBits (listBitEncoding OD)) NB)))
  let found : Program _ (List (Option (Fin d))) IE (listBitEncoding OD) :=
    (projectSecond seEntryBits (listBitEncoding OD)).comp
      ((projectFirst (prodBitEncoding seEntryBits (listBitEncoding OD)) NB).comp
        (projectSecond NB (prodBitEncoding (prodBitEncoding seEntryBits (listBitEncoding OD)) NB)))
  let j : Program _ ℕ IE NB := (projectSecond (prodBitEncoding seEntryBits (listBitEncoding OD)) NB).comp
    (projectSecond NB (prodBitEncoding (prodBitEncoding seEntryBits (listBitEncoding OD)) NB))
  let r1 : Program _ ℕ IE NB := (projectFirst NB NB).comp ((selectFramedListGetD PB (0, 0)).comp (p.fanout (pReads E)))
  let o : Program _ (Option (Fin d)) IE OD := (selectFramedListGetD OD none).comp (p.fanout found)
  (orB (lessThan.comp (j.fanout r1)) ((optionIsSome (finBitEncoding d)).comp o)).transport
    (fun y => !decide ((readAt y.2.1.1 y.1).1 ≤ y.2.2) || (y.2.1.2.getD y.1 none).isSome) (by
      rintro ⟨p, ⟨E, found⟩, j⟩
      simp (config := { zetaDelta := true }) only [orB_run, Program.comp_run, Program.fanout_run, projectFirst_run,
        projectSecond_run, pReads_run, selectFramedListGetD_run, lessThan_run, optionIsSome_run, readAt,
        List.getD_eq_getElem?_getD]
      simp only [← decide_not, Nat.not_le])

/-- Running `decodedAtProgram` tests whether a read is decoded. -/
@[simp] theorem decodedAtProgram_run : (decodedAtProgram (d := d)).run =
    fun y => !decide ((readAt y.2.1.1 y.1).1 ≤ y.2.2) || (y.2.1.2.getD y.1 none).isSome := rfl

/-- **The test that every label read up to a step is decoded** as a program. -/
def allDecodedProgram : Program ((SEntry × List (Option (Fin d))) × ℕ) Bool
    (prodBitEncoding (prodBitEncoding seEntryBits (listBitEncoding OD)) NB) BB :=
  ((allOf decodedAtProgram).comp ((attachRetainedToFramedList NB (prodBitEncoding (prodBitEncoding seEntryBits
    (listBitEncoding OD)) NB)).comp (((positionsProgram OD).comp ((projectSecond seEntryBits (listBitEncoding OD)).comp
      (projectFirst (prodBitEncoding seEntryBits (listBitEncoding OD)) NB))).fanout
      (Program.identity (prodBitEncoding (prodBitEncoding seEntryBits (listBitEncoding OD)) NB))))).transport
    (fun y => allDecodedSem y.1.1 y.1.2 y.2) (by
      rintro ⟨⟨E, found⟩, j⟩
      simp only [Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, Program.identity_run,
        positionsProgram_run, attachRetainedToFramedList_run, allOf_run, decodedAtProgram_run, List.all_map]
      rfl)

/-- Running `allDecodedProgram` computes the decoding test. -/
@[simp] theorem allDecodedProgram_run (E : SEntry) (found : List (Option (Fin d))) (j : ℕ) :
    allDecodedProgram.run ((E, found), j) = allDecodedSem E found j := rfl

/-- The test of one position for `keyEqSem`. -/
def keyEqAtProgram : Program (ℕ × ((SEntry × ℕ) × (List (List (Fin q)) × List (List (Fin q))))) Bool
    (prodBitEncoding NB (prodBitEncoding (prodBitEncoding seEntryBits NB)
      (prodBitEncoding (listBitEncoding (wordBits q)) (listBitEncoding (wordBits q))))) BB :=
  let BLs := prodBitEncoding (listBitEncoding (wordBits q)) (listBitEncoding (wordBits q))
  let IE := prodBitEncoding NB (prodBitEncoding (prodBitEncoding seEntryBits NB) BLs)
  let p : Program _ ℕ IE NB := projectFirst NB (prodBitEncoding (prodBitEncoding seEntryBits NB) BLs)
  let E : Program _ SEntry IE seEntryBits := (projectFirst seEntryBits NB).comp
    ((projectFirst (prodBitEncoding seEntryBits NB) BLs).comp
      (projectSecond NB (prodBitEncoding (prodBitEncoding seEntryBits NB) BLs)))
  let j : Program _ ℕ IE NB := (projectSecond seEntryBits NB).comp
    ((projectFirst (prodBitEncoding seEntryBits NB) BLs).comp
      (projectSecond NB (prodBitEncoding (prodBitEncoding seEntryBits NB) BLs)))
  let Ba : Program _ (List (List (Fin q))) IE (listBitEncoding (wordBits q)) :=
    (projectFirst (listBitEncoding (wordBits q)) (listBitEncoding (wordBits q))).comp
      ((projectSecond (prodBitEncoding seEntryBits NB) BLs).comp
        (projectSecond NB (prodBitEncoding (prodBitEncoding seEntryBits NB) BLs)))
  let Bb : Program _ (List (List (Fin q))) IE (listBitEncoding (wordBits q)) :=
    (projectSecond (listBitEncoding (wordBits q)) (listBitEncoding (wordBits q))).comp
      ((projectSecond (prodBitEncoding seEntryBits NB) BLs).comp
        (projectSecond NB (prodBitEncoding (prodBitEncoding seEntryBits NB) BLs)))
  let r : Program _ (ℕ × ℕ) IE PB := (selectFramedListGetD PB (0, 0)).comp (p.fanout (pReads E))
  let j1 : Program _ ℕ IE NB := add.comp (j.fanout (constant IE NB 1))
  let kA := orB (equal.comp (((projectFirst NB NB).comp r).fanout j))
    (equal.comp (((projectSecond NB NB).comp r).fanout j1))
  let kB := orB (orB (isNat 0 p) (isNat 1 p)) (eqNat p (add.comp ((constant IE NB 1).fanout (pArity1 E))))
  let key : Program _ Bool IE BB :=
    (selectByBool BB).comp ((lessThan.comp (j1.fanout (pSteps E))).fanout (kA.fanout kB))
  let blkA : Program _ (List (Fin q)) IE (wordBits q) := (selectFramedListGetD (wordBits q) []).comp (p.fanout Ba)
  let blkB : Program _ (List (Fin q)) IE (wordBits q) := (selectFramedListGetD (wordBits q) []).comp (p.fanout Bb)
  (orB (notB key) ((equalFramedLists (finBitEncoding q)).comp (blkA.fanout blkB))).transport
    (fun y => !keyAt y.2.1.1 y.2.1.2 y.1 || decide (y.2.2.1.getD y.1 [] = y.2.2.2.getD y.1 [])) (by
      rintro ⟨p, ⟨E, j⟩, Ba, Bb⟩
      simp (config := { zetaDelta := true }) only [orB_run, notB_run, Program.comp_run, Program.fanout_run,
        projectFirst_run, projectSecond_run, pReads_run, pSteps_run, pArity1_run, selectFramedListGetD_run,
        lessThan_run, equal_run, isNat_run, eqNat_run, add_run, constant_run, selectByBool_run,
        equalFramedLists_run, decide_eq_true_eq, Bool.beq_eq_decide_eq, keyAt, readAt, List.getD_eq_getElem?_getD]
      split_ifs <;> rfl)

/-- Running `keyEqAtProgram` compares the keys at a read. -/
@[simp] theorem keyEqAtProgram_run : (keyEqAtProgram (q := q)).run =
    fun y => !keyAt y.2.1.1 y.2.1.2 y.1 || decide (y.2.2.1.getD y.1 [] = y.2.2.2.getD y.1 []) := rfl

/-- **The test that the blocks of two tuples agree at the key positions of a step** as a program. -/
def keyEqTestProgram : Program ((SEntry × ℕ) × (List (List (Fin q)) × List (List (Fin q)))) Bool
    (prodBitEncoding (prodBitEncoding seEntryBits NB)
      (prodBitEncoding (listBitEncoding (wordBits q)) (listBitEncoding (wordBits q)))) BB :=
  let BLs := prodBitEncoding (listBitEncoding (wordBits q)) (listBitEncoding (wordBits q))
  ((allOf keyEqAtProgram).comp ((attachRetainedToFramedList NB (prodBitEncoding (prodBitEncoding seEntryBits NB) BLs)).comp
    (((positionsProgram (wordBits q)).comp
      ((projectFirst (listBitEncoding (wordBits q)) (listBitEncoding (wordBits q))).comp
        (projectSecond (prodBitEncoding seEntryBits NB) BLs))).fanout
      (Program.identity (prodBitEncoding (prodBitEncoding seEntryBits NB) BLs))))).transport
    (fun y => keyEqSem y.1.1 y.1.2 y.2.1 y.2.2) (by
      rintro ⟨⟨E, j⟩, Ba, Bb⟩
      simp (config := { zetaDelta := true }) only [Program.comp_run, Program.fanout_run, projectFirst_run,
        projectSecond_run, Program.identity_run, positionsProgram_run, attachRetainedToFramedList_run, allOf_run,
        keyEqAtProgram_run, List.all_map]
      rfl)

/-- Running `keyEqTestProgram` computes the key equality test. -/
@[simp] theorem keyEqTestProgram_run (E : SEntry) (j : ℕ) (Ba Bb : List (List (Fin q))) :
    keyEqTestProgram.run ((E, j), (Ba, Bb)) = keyEqSem E j Ba Bb := rfl

/-- **The window of a step** as a program. -/
def windowProgram : Program (SEntry × ℕ) (ℕ × Bool) (prodBitEncoding seEntryBits NB) DB :=
  let E : Program _ SEntry (prodBitEncoding seEntryBits NB) seEntryBits := projectFirst seEntryBits NB
  let j : Program _ ℕ (prodBitEncoding seEntryBits NB) NB := projectSecond seEntryBits NB
  ((selectByBool DB).comp ((lessThan.comp ((add.comp (j.fanout (constant _ NB 1))).fanout (pSteps E))).fanout
    (((selectFramedListGetD DB (0, false)).comp (j.fanout (pWins E))).fanout
      (constant (prodBitEncoding seEntryBits NB) DB (0, false))))).transport
    (fun y => if y.2 + 1 < seSteps y.1 then (seWins y.1).getD y.2 (0, false) else (0, false)) (by
      rintro ⟨E, j⟩
      simp (config := { zetaDelta := true }) only [Program.comp_run, Program.fanout_run, projectFirst_run,
        projectSecond_run, add_run, constant_run, pSteps_run, pWins_run, selectFramedListGetD_run, lessThan_run,
        selectByBool_run, decide_eq_true_eq, List.getD_eq_getElem?_getD])

/-- Running `windowProgram` reads the window at a step. -/
@[simp] theorem windowProgram_run (E : SEntry) (j : ℕ) :
    windowProgram.run (E, j) = if j + 1 < seSteps E then (seWins E).getD j (0, false) else (0, false) := rfl

end Entry

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws)
variable {d q : ℕ} (code : R.Perms ↪ Fin d) (CL : RecordCodeLegs R laws q)

local notation "OD" => optionBitEncoding (finBitEncoding d)

/-- **The test at the root** as a program on the entry and the codes found on the legs. -/
def lastCheckProgram : Program (SEntry × List (Option (Fin d))) Bool (prodBitEncoding seEntryBits (listBitEncoding OD))
    BB :=
  let IE := prodBitEncoding seEntryBits (listBitEncoding OD)
  let found : Program _ (List (Option (Fin d))) IE (listBitEncoding OD) :=
    projectSecond seEntryBits (listBitEncoding OD)
  let lk : Program (SEntry × List (Option (Fin d))) ℕ IE NB → Program (SEntry × List (Option (Fin d))) Bool IE BB :=
    fun p => (ofFiniteDomain OD BB (fun o => decide (o = some (code 1)))).comp
      ((selectFramedListGetD OD none).comp (p.fanout found))
  (andB (lk (constant IE NB 0)) (andB (lk (constant IE NB 1))
    (lk (add.comp ((constant IE NB 1).fanout (pArity1 (projectFirst seEntryBits (listBitEncoding OD)))))))).transport
    (fun y => R.lastCheckSem code y.1 y.2) (by
      rintro ⟨E, found⟩
      simp (config := { zetaDelta := true }) only [andB_run, Program.comp_run, Program.fanout_run, projectFirst_run,
        projectSecond_run, constant_run, add_run, pArity1_run, selectFramedListGetD_run, ofFiniteDomain_run]
      simp [lastCheckSem, List.getD_eq_getElem?_getD])

/-- Running `lastCheckProgram` computes the last check. -/
@[simp] theorem lastCheckProgram_run (E : SEntry) (found : List (Option (Fin d))) :
    (R.lastCheckProgram code).run (E, found) = R.lastCheckSem code E found := rfl

/-- **The blocks of the legs at the positions of a list of kinds** as a program. -/
def blocksLProgram : Program (List (Fin (R.letters + 1)) × List (Fin q)) (List (List (Fin q)))
    (prodBitEncoding (listBitEncoding (finBitEncoding (R.letters + 1))) (wordBits q)) (listBitEncoding (wordBits q)) :=
  ((splitLengthsFramedList (finBitEncoding q)).comp (((mapFramedList (ofFiniteDomain (finBitEncoding (R.letters + 1))
    NB CL.kindWidth)).comp (projectFirst (listBitEncoding (finBitEncoding (R.letters + 1))) (wordBits q))).fanout
    (projectSecond (listBitEncoding (finBitEncoding (R.letters + 1))) (wordBits q)))).transport
    (fun p => R.blocksL laws CL p.1 p.2) (by
      rintro ⟨ks, legs⟩
      simp only [Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, mapFramedList_run,
        splitLengthsFramedList_run]
      rfl)

/-- Running `blocksLProgram` computes the leg blocks. -/
@[simp] theorem blocksLProgram_run (ks : List (Fin (R.letters + 1))) (legs : List (Fin q)) :
    (R.blocksLProgram laws CL).run (ks, legs) = R.blocksL laws CL ks legs := rfl

variable {T : PTables} {M₀ B : ℕ} (hT : PTBound T M₀ B)

/-- **The keep test of a step from the token word and the legs** as a program. -/
def keepTestProgram (hd : 0 < d) (i₀ : Fin (R.keepWidth laws code)) :
    Program ((ℕ × List ExprToken) × List (Fin q)) Bool (prodBitEncoding (prodBitEncoding NB tokensBits) (wordBits q))
      BB :=
  let VE := prodBitEncoding (prodBitEncoding NB tokensBits) (wordBits q)
  let j : Program _ ℕ VE NB :=
    (projectFirst NB tokensBits).comp (projectFirst (prodBitEncoding NB tokensBits) (wordBits q))
  let toks : Program _ (List ExprToken) VE tokensBits :=
    (projectSecond NB tokensBits).comp (projectFirst (prodBitEncoding NB tokensBits) (wordBits q))
  let legs : Program _ (List (Fin q)) VE (wordBits q) := projectSecond (prodBitEncoding NB tokensBits) (wordBits q)
  let E : Program _ SEntry VE seEntryBits := seFoldProgram.comp toks
  let ks := (kindTokensProgram R.letters).comp toks
  let found := (R.foundCodesProgram code CL).comp (ks.fanout legs)
  let codes := (R.legCodesProgram laws code CL hd).comp (ks.fanout legs)
  let j1 : Program _ ℕ VE NB := add.comp (j.fanout (constant VE NB 1))
  let parts := (partsProgram hT).comp ((j1.fanout toks).fanout ((pFins E).fanout codes))
  let sup := (R.keepSupported laws code i₀).comp (((R.keepInstrsProgram laws code).comp (codedJoinProgram.comp
    ((optionGetD (listBitEncoding AB) []).comp parts))).fanout
      (constant VE (listBitEncoding (cornerPinBits unitBitEncoding)) []))
  let test := andB ((optionIsSome (listBitEncoding AB)).comp parts) sup
  let dec := allDecodedProgram.comp ((E.fanout found).fanout j)
  let last := (R.lastCheckProgram code).comp (E.fanout found)
  ((selectByBool BB).comp ((lessThan.comp (j1.fanout (pSteps E))).fanout ((andB dec test).fanout last))).transport
    (fun v => R.keepSem laws code CL T hd i₀ v.1.2 v.2 v.1.1) (by
      rintro ⟨⟨jv, tk⟩, lg⟩
      simp (config := { zetaDelta := true }) only [Program.comp_run, Program.fanout_run, projectFirst_run,
        projectSecond_run, add_run, constant_run, pSteps_run, pFins_run, lessThan_run, selectByBool_run,
        decide_eq_true_eq, andB_run, optionIsSome_run, optionGetD_run, codedJoinProgram_run, keepInstrsProgram_run,
        partsProgram_run, foundCodesProgram_run, legCodesProgram_run, allDecodedProgram_run, lastCheckProgram_run]
      unfold keepSem
      generalize partsAt T tk (seFins (seFoldProgram.run tk))
        ((R.legCodes code CL hd ((kindTokensProgram R.letters).run tk) lg).map Fin.val) (jv + 1) = o
      by_cases hc : jv + 1 < seSteps (seFoldProgram.run tk) <;> cases o <;> simp [hc])

/-- Running `keepTestProgram` computes the keep test. -/
@[simp] theorem keepTestProgram_run (hd : 0 < d) (i₀ : Fin (R.keepWidth laws code)) (j : ℕ) (toks : List ExprToken)
    (legs : List (Fin q)) :
    (R.keepTestProgram laws code CL hT hd i₀).run ((j, toks), legs) = R.keepSem laws code CL T hd i₀ toks legs j := rfl

/-- **The kernel test of a step from the token word and two tuples of legs** as a program. -/
def sameTestProgram (hd : 0 < d) (i₀ : Fin (R.sameWidth laws code)) :
    Program ((ℕ × List ExprToken) × (List (Fin q) × List (Fin q))) Bool
      (prodBitEncoding (prodBitEncoding NB tokensBits) (prodBitEncoding (wordBits q) (wordBits q))) BB :=
  let LL := prodBitEncoding (wordBits q) (wordBits q)
  let VE := prodBitEncoding (prodBitEncoding NB tokensBits) LL
  let j : Program _ ℕ VE NB := (projectFirst NB tokensBits).comp (projectFirst (prodBitEncoding NB tokensBits) LL)
  let toks : Program _ (List ExprToken) VE tokensBits :=
    (projectSecond NB tokensBits).comp (projectFirst (prodBitEncoding NB tokensBits) LL)
  let la : Program _ (List (Fin q)) VE (wordBits q) :=
    (projectFirst (wordBits q) (wordBits q)).comp (projectSecond (prodBitEncoding NB tokensBits) LL)
  let lb : Program _ (List (Fin q)) VE (wordBits q) :=
    (projectSecond (wordBits q) (wordBits q)).comp (projectSecond (prodBitEncoding NB tokensBits) LL)
  let E : Program _ SEntry VE seEntryBits := seFoldProgram.comp toks
  let ks := (kindTokensProgram R.letters).comp toks
  let key := keyEqTestProgram.comp ((E.fanout j).fanout (((R.blocksLProgram laws CL).comp (ks.fanout la)).fanout
    ((R.blocksLProgram laws CL).comp (ks.fanout lb))))
  let partsA := (partsProgram hT).comp ((j.fanout toks).fanout ((pFins E).fanout
    ((R.legCodesProgram laws code CL hd).comp (ks.fanout la))))
  let partsB := (partsProgram hT).comp ((j.fanout toks).fanout ((pFins E).fanout
    ((R.legCodesProgram laws code CL hd).comp (ks.fanout lb))))
  let joinA := codedJoinProgram.comp ((optionGetD (listBitEncoding AB) []).comp partsA)
  let joinB := codedJoinProgram.comp ((optionGetD (listBitEncoding AB) []).comp partsB)
  let sup := (R.sameSupported laws code i₀).comp (((R.sameInstrsProgram laws code).comp
    ((windowProgram.comp (E.fanout j)).fanout (joinA.fanout joinB))).fanout
      (constant VE (listBitEncoding (cornerPinBits unitBitEncoding)) []))
  (andB key (andB (andB ((optionIsSome (listBitEncoding AB)).comp partsA)
    ((optionIsSome (listBitEncoding AB)).comp partsB)) sup)).transport
    (fun v => R.sameSem laws code CL T hd i₀ v.1.2 v.2.1 v.2.2 v.1.1) (by
      rintro ⟨⟨jv, tk⟩, la, lb⟩
      simp (config := { zetaDelta := true }) only [Program.comp_run, Program.fanout_run, projectFirst_run,
        projectSecond_run, andB_run, optionIsSome_run, optionGetD_run, codedJoinProgram_run, sameInstrsProgram_run,
        windowProgram_run, partsProgram_run, legCodesProgram_run, blocksLProgram_run, keyEqTestProgram_run, pFins_run]
      unfold sameSem
      generalize partsAt T tk (seFins (seFoldProgram.run tk))
        ((R.legCodes code CL hd ((kindTokensProgram R.letters).run tk) la).map Fin.val) jv = oa
      generalize partsAt T tk (seFins (seFoldProgram.run tk))
        ((R.legCodes code CL hd ((kindTokensProgram R.letters).run tk) lb).map Fin.val) jv = ob
      cases oa <;> cases ob <;> simp)

/-- Running `sameTestProgram` computes the same test. -/
@[simp] theorem sameTestProgram_run (hd : 0 < d) (i₀ : Fin (R.sameWidth laws code)) (j : ℕ) (toks : List ExprToken)
    (la lb : List (Fin q)) :
    (R.sameTestProgram laws code CL hT hd i₀).run ((j, toks), (la, lb)) =
      R.sameSem laws code CL T hd i₀ toks la lb j := rfl

/-! ### Labels and legs -/

/-- Whether the labels of a kind exist: the reader of a letter needs a slot. -/
def kindInhabited (κ : Fin (R.letters + 1)) : Bool := Fin.cases true (fun a => decide (0 < R.readerCount a)) κ

/-- **An expression has labels exactly when every reader of it has a slot.** -/
theorem nonempty_labels_iff : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v),
    Nonempty (Expr.Labels R.Perms R.readerCount e) ↔ (Expr.kindIdx e).all R.kindInhabited = true
  | _, _, .coupon _ => by
    simp only [Expr.kindIdx, List.all_cons, List.all_nil, kindInhabited, Fin.cases_zero, Bool.and_true, iff_true]
    exact ⟨(1 : R.Perms)⟩
  | _, _, .id _ => by
    simp only [Expr.kindIdx, List.all_cons, List.all_nil, kindInhabited, Fin.cases_zero, Bool.and_true, iff_true]
    exact ⟨(1 : R.Perms)⟩
  | _, _, .read a => by
    simp only [Expr.kindIdx, List.all_cons, List.all_nil, kindInhabited, Fin.cases_zero, Fin.cases_succ,
      Bool.and_true, Bool.true_and, decide_eq_true_eq]
    show Nonempty (R.Perms × Fin (R.readerCount a)) ↔ _
    rw [nonempty_prod, ← Fin.pos_iff_nonempty]
    exact ⟨fun h => h.2, fun h => ⟨⟨1⟩, h⟩⟩
  | _, _, .comp f g => by
    have hf := nonempty_labels_iff f
    have hg := nonempty_labels_iff g
    simp only [Expr.kindIdx, List.all_cons, List.all_append, kindInhabited, Fin.cases_zero, Bool.true_and,
      Bool.and_eq_true] at hf hg ⊢
    rw [← hf, ← hg]
    show Nonempty (R.Perms × Expr.Labels R.Perms R.readerCount f × Expr.Labels R.Perms R.readerCount g) ↔ _
    rw [nonempty_prod, nonempty_prod]
    exact ⟨fun h => h.2, fun h => ⟨⟨1⟩, h⟩⟩
  | _, _, .tensor f g => by
    have hf := nonempty_labels_iff f
    have hg := nonempty_labels_iff g
    simp only [Expr.kindIdx, List.all_cons, List.all_append, kindInhabited, Fin.cases_zero, Bool.true_and,
      Bool.and_eq_true] at hf hg ⊢
    rw [← hf, ← hg]
    show Nonempty (R.Perms × Expr.Labels R.Perms R.readerCount f × Expr.Labels R.Perms R.readerCount g) ↔ _
    rw [nonempty_prod, nonempty_prod]
    exact ⟨fun h => h.2, fun h => ⟨⟨1⟩, h⟩⟩

/-- **The number of legs is the sum of the widths of the kinds.** -/
theorem legArity_eq_sum (e : Expr R.signature [] []) :
    R.legArity laws CL e = ((Expr.kindIdx e).map CL.kindWidth).sum := by
  rw [← Expr.ofFn_kindAt e, List.map_ofFn, List.sum_ofFn]
  rfl

end RecordDatum

/-! ## The programs of the tree steps -/

variable {p : ℕ} {P : Presentation p p} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  (I : OddRecordInputs D period)

/-- **The number of the steps of the tree** as a program: the tokens up to the number of steps. -/
def treeCountProgram (C : ReadRecordCompilationProgram (period := period) I.ι I.datum I.root) :
    Program (OddContext D period I.ι) (List Unit) (oddContextBits D period I.ι) (listBitEncoding unitBitEncoding) :=
  (mapFramedList (constant TKB unitBitEncoding ())).comp ((takeFramedList TKB).comp
    (((pSteps seFoldProgram).fanout tokensAsList).comp C.exprProgram))

/-- Running `treeCountProgram` gives one unit per step. -/
theorem treeCountProgram_run (C : ReadRecordCompilationProgram (period := period) I.ι I.datum I.root)
    (x : OddContext D period I.ι) :
    (treeCountProgram I C).run x =
      ((C.exprProgram.run x).take (seSteps (seFoldProgram.run (C.exprProgram.run x)))).map fun _ => () := rfl

/-- **The markers of the legs** as a program: a marker for every leg of every kind. -/
def treeLegsProgram (C : ReadRecordCompilationProgram (period := period) I.ι I.datum I.root) {q : ℕ}
    (CL : RecordCodeLegs I.datum I.laws q) :
    Program (OddContext D period I.ι) (List Unit) (oddContextBits D period I.ι) (listBitEncoding unitBitEncoding) :=
  (flattenFramedList unitBitEncoding).comp ((mapFramedList (ofFiniteDomain (finBitEncoding (I.datum.letters + 1))
    (listBitEncoding unitBitEncoding) (fun κ => List.replicate (CL.kindWidth κ) ()))).comp
    ((kindTokensProgram I.datum.letters).comp C.exprProgram))

/-- Running `treeLegsProgram` gives one unit per leg. -/
theorem treeLegsProgram_run (C : ReadRecordCompilationProgram (period := period) I.ι I.datum I.root) {q : ℕ}
    (CL : RecordCodeLegs I.datum I.laws q) (x : OddContext D period I.ι) :
    (treeLegsProgram I C CL).run x =
      (((kindTokensProgram I.datum.letters).run (C.exprProgram.run x)).map
        fun κ => List.replicate (CL.kindWidth κ) ()).flatten := rfl

/-- **The test that the expression has labels** as a program. -/
def treeLabelledProgram (C : ReadRecordCompilationProgram (period := period) I.ι I.datum I.root) :
    Program (OddContext D period I.ι) Bool (oddContextBits D period I.ι) boolBitEncoding :=
  (allOf (ofFiniteDomain (finBitEncoding (I.datum.letters + 1)) BB I.datum.kindInhabited)).comp
    ((kindTokensProgram I.datum.letters).comp C.exprProgram)

/-- Running `treeLabelledProgram` tests that every kind is inhabited. -/
theorem treeLabelledProgram_run (C : ReadRecordCompilationProgram (period := period) I.ι I.datum I.root)
    (x : OddContext D period I.ι) :
    (treeLabelledProgram I C).run x =
      ((kindTokensProgram I.datum.letters).run (C.exprProgram.run x)).all I.datum.kindInhabited := rfl

/-- **The keep tests of the tree steps** as a program on the step, the input and the legs. -/
def treeKeepProgram (C : ReadRecordCompilationProgram (period := period) I.ι I.datum I.root) {q : ℕ}
    (CL : RecordCodeLegs I.datum I.laws q) {T : PTables} {M₀ B : ℕ} (hT : PTBound T M₀ B)
    (i₀ : Fin (I.datum.keepWidth I.laws I.code)) :
    Program ((ℕ × OddContext D period I.ι) × List (Fin q)) Bool
      (prodBitEncoding (prodBitEncoding natBitEncoding (oddContextBits D period I.ι)) (wordBits q)) boolBitEncoding :=
  (I.datum.keepTestProgram I.laws I.code CL hT I.hd i₀).comp
    ((((projectFirst NB (oddContextBits D period I.ι)).comp
      (projectFirst (prodBitEncoding NB (oddContextBits D period I.ι)) (wordBits q))).fanout
      (C.exprProgram.comp ((projectSecond NB (oddContextBits D period I.ι)).comp
        (projectFirst (prodBitEncoding NB (oddContextBits D period I.ι)) (wordBits q))))).fanout
      (projectSecond (prodBitEncoding NB (oddContextBits D period I.ι)) (wordBits q)))

/-- Running `treeKeepProgram` computes the keep test of the expression. -/
theorem treeKeepProgram_run (C : ReadRecordCompilationProgram (period := period) I.ι I.datum I.root) {q : ℕ}
    (CL : RecordCodeLegs I.datum I.laws q) {T : PTables} {M₀ B : ℕ} (hT : PTBound T M₀ B)
    (i₀ : Fin (I.datum.keepWidth I.laws I.code)) (j : ℕ) (x : OddContext D period I.ι) (legs : List (Fin q)) :
    (treeKeepProgram I C CL hT i₀).run ((j, x), legs) =
      I.datum.keepSem I.laws I.code CL T I.hd i₀ (C.exprProgram.run x) legs j := rfl

/-- **The kernel tests of the tree steps** as a program on the step, the input and two tuples of legs. -/
def treeSameProgram (C : ReadRecordCompilationProgram (period := period) I.ι I.datum I.root) {q : ℕ}
    (CL : RecordCodeLegs I.datum I.laws q) {T : PTables} {M₀ B : ℕ} (hT : PTBound T M₀ B)
    (i₀ : Fin (I.datum.sameWidth I.laws I.code)) :
    Program ((ℕ × OddContext D period I.ι) × (List (Fin q) × List (Fin q))) Bool
      (prodBitEncoding (prodBitEncoding natBitEncoding (oddContextBits D period I.ι))
        (prodBitEncoding (wordBits q) (wordBits q))) boolBitEncoding :=
  (I.datum.sameTestProgram I.laws I.code CL hT I.hd i₀).comp
    ((((projectFirst NB (oddContextBits D period I.ι)).comp
      (projectFirst (prodBitEncoding NB (oddContextBits D period I.ι))
        (prodBitEncoding (wordBits q) (wordBits q)))).fanout
      (C.exprProgram.comp ((projectSecond NB (oddContextBits D period I.ι)).comp
        (projectFirst (prodBitEncoding NB (oddContextBits D period I.ι))
          (prodBitEncoding (wordBits q) (wordBits q)))))).fanout
      (projectSecond (prodBitEncoding NB (oddContextBits D period I.ι)) (prodBitEncoding (wordBits q) (wordBits q))))

/-- Running `treeSameProgram` computes the same test of the expression. -/
theorem treeSameProgram_run (C : ReadRecordCompilationProgram (period := period) I.ι I.datum I.root) {q : ℕ}
    (CL : RecordCodeLegs I.datum I.laws q) {T : PTables} {M₀ B : ℕ} (hT : PTBound T M₀ B)
    (i₀ : Fin (I.datum.sameWidth I.laws I.code)) (j : ℕ) (x : OddContext D period I.ι) (la lb : List (Fin q)) :
    (treeSameProgram I C CL hT i₀).run ((j, x), (la, lb)) =
      I.datum.sameSem I.laws I.code CL T I.hd i₀ (C.exprProgram.run x) la lb j := rfl

/-- **The programs of the tree steps** (Lemmas 12.7, 12.8, 15.23 and 15.24): the number of the
steps from the stack reading of the token word, the markers of the legs, the test that the expression has labels, and
the keep and kernel tests of the steps computed from the token word and the legs. -/
theorem treeStepPrograms (C : ReadRecordCompilationProgram (period := period) I.ι I.datum I.root) {q : ℕ}
    (CL : RecordCodeLegs I.datum I.laws q) : TreeStepPrograms I C CL := by
  obtain ⟨T, M₀, B, -, -, hS, hT, -⟩ := I.datum.exists_printTables I.code
  have r0 : I.datum.Reg := ⟨0, I.datum.rdim_pos I.laws⟩
  have b0 : Fin (I.datum.bondN I.laws I.code) := ⟨0, I.datum.bondN_pos I.laws I.code⟩
  obtain ⟨i₀⟩ : Nonempty (Fin (I.datum.keepWidth I.laws I.code)) :=
    Fin.pos_iff_nonempty.mp (Fintype.card_pos_iff.mpr ⟨(b0, r0, r0)⟩)
  obtain ⟨i₁⟩ : Nonempty (Fin (I.datum.sameWidth I.laws I.code)) :=
    Fin.pos_iff_nonempty.mp (Fintype.card_pos_iff.mpr ⟨(b0, (r0, r0, none), (r0, r0, none))⟩)
  refine ⟨treeCountProgram I C, treeLegsProgram I C CL, treeLabelledProgram I C, treeKeepProgram I C CL hT i₀,
    treeSameProgram I C CL hT i₁, fun x => ?_, fun x => ?_, fun x w t c hx ht _ => ⟨?_, ?_, ?_⟩⟩
  · rw [treeLegsProgram_run, C.exprProgram_eq, kindTokensProgram_tokens, I.datum.legArity_eq_sum I.laws CL]
    simp [List.length_flatten, List.map_map, Function.comp_def]
  · rw [treeLabelledProgram_run, C.exprProgram_eq, kindTokensProgram_tokens, I.datum.nonempty_labels_iff]
  · rw [treeCountProgram_run, C.exprProgram_eq, seFoldProgram_tokens, List.length_map, List.length_take,
      min_eq_left (seSteps_le_length (C.expr x)), hx, I.datum.seSteps_root]
  · intro j hj a ha
    rw [treeKeepProgram_run, C.exprProgram_eq, hx]
    exact I.datum.keepSem_iff I.laws I.code I.hr CL (Bend.readAll t) c hS I.hd (Bend.readAll_flat ht) hj a ha i₀
  · intro j hj a b ha hb
    rw [treeSameProgram_run, C.exprProgram_eq, hx]
    exact I.datum.sameSem_iff I.laws I.code I.hr CL (Bend.readAll t) c hS I.hd (Bend.readAll_flat ht) hj a b ha hb i₁

end SymPlGH.Evaluation.Odd.Record
