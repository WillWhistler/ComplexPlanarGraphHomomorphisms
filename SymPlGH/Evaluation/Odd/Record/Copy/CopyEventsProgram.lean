module

public import SymPlGH.Evaluation.Odd.Record.Copy.CopyEvents
public import SymPlGH.Evaluation.Odd.Record.CombChainProgram
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.NaturalDivision
public import SymPlGH.Complexity.Structured.NaturalListSum
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.FramedListCons
public import SymPlGH.Complexity.Structured.FramedListSplitAt
public import SymPlGH.Complexity.Structured.FramedListPrefixRange
public import SymPlGH.Complexity.Structured.FixedNaturalPolynomialEval
public import SymPlGH.Complexity.Structured.UnaryBoundedConversion
public import SymPlGH.Complexity.Structured.EncodeAsBits
public import SymPlGH.Complexity.Structured.BitListFrame

/-!
# The coordinates of the generator copies as a program

Lemma 15.24 (a list of generator states is joined in its given order by the corner tables).

The two events of the fold of the copies as programs (`copyInitProgram`, `copyStepLP`, `evStepProgram`), the events read from the
record of the comb and the list of copies (`copyEventsProgram`), and their capped fold (`copiesFoldProgram`). The program
`copiesP` computes the cap from the encoded size of its input by a fixed polynomial and returns the coordinates of the
copies (`copiesProgram_run`): every state of the fold fits the cap, for every input (`copiesCap_le`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Statement
open JoinProg
open scoped BigOperators

namespace CChain

variable {dP : ℕ} (P : Presentation dP) (d : ℕ)

local notation "KB" => P.bitEncoding
local notation "KL" => listBitEncoding P.bitEncoding
local notation "KLL" => listBitEncoding (listBitEncoding P.bitEncoding)
local notation "NB" => natBitEncoding
local notation "NL" => listBitEncoding natBitEncoding
local notation "BB" => boolBitEncoding

/-- The encoding of an entry of the record. -/
abbrev recEntryBits : BitEncoding (Entry P.K) := prodBitEncoding NL KLL

/-- The encoding of an event of the fold of the copies. -/
abbrev copyEvBits : BitEncoding (CopyEv P.K) := prodBitEncoding (prodBitEncoding BB KL) (recEntryBits P)

/-- The encoding of a copy: the letters of its word and its expansion. -/
abbrev copyBits : BitEncoding (List ℕ × List P.K) := prodBitEncoding NL KL

/-- The encoding of the input of the copies: the record and the copies. -/
abbrev copiesInBits : BitEncoding (List (Entry P.K) × List (List ℕ × List P.K)) :=
  prodBitEncoding (listBitEncoding (recEntryBits P)) (listBitEncoding (copyBits P))

/-! ## The events as programs -/

/-- **The start of a copy** as a program. -/
def copyInitProgram : Program (List (List P.K) × CopyEv P.K) (List (List P.K)) (prodBitEncoding KLL (copyEvBits P)) KLL :=
  let E0 := prodBitEncoding KLL (copyEvBits P)
  let E1 := prodBitEncoding KB E0
  let E2 := prodBitEncoding KB E1
  let β0 : Program _ (List P.K) E0 KL := (projectSecond BB KL).comp
    ((projectFirst (prodBitEncoding BB KL) (recEntryBits P)).comp (projectSecond KLL (copyEvBits P)))
  let ζ0 : Program _ (List P.K) E0 KL :=
    (getAt KL []).comp ((constant E0 NB 0).fanout (projectFirst KLL (copyEvBits P)))
  let b2 : Program _ P.K E2 KB := (projectFirst KB E0).comp (projectSecond KB E1)
  let c2 : Program _ P.K E2 KB := projectFirst KB E1
  let inner1 : Program _ (List P.K) E1 KL :=
    mapOver (ζ0.comp (projectSecond KB E0)) (P.multiplicationProgram.comp (b2.fanout c2))
  mapOver β0 inner1

/-- The copy initialization program computes the initial copy state of the event from the first row
    of `Y`. -/
theorem copyInitProgram_run (Y : List (List P.K)) (e : CopyEv P.K) :
    (copyInitProgram P).run (Y, e) = copyInit e.1.2 (Y.getD 0 []) := by
  simp [copyInitProgram, copyInit, List.getD_eq_getElem?_getD]

/-- **One letter of a copy** as a program. -/
def copyStepLP : Program (List (List P.K) × CopyEv P.K) (List (List P.K)) (prodBitEncoding KLL (copyEvBits P)) KLL :=
  let E0 := prodBitEncoding KLL (copyEvBits P)
  let E1 := prodBitEncoding NB E0
  let E2 := prodBitEncoding NB E1
  let E3 := prodBitEncoding NB E2
  let E4 := prodBitEncoding NB E3
  let Y0 : Program _ (List (List P.K)) E0 KLL := projectFirst KLL (copyEvBits P)
  let en0 : Program _ (Entry P.K) E0 (recEntryBits P) :=
    (projectSecond (prodBitEncoding BB KL) (recEntryBits P)).comp (projectSecond KLL (copyEvBits P))
  let σ0 : Program _ (List ℕ) E0 NL := (projectFirst NL KLL).comp en0
  let Γ0 : Program _ (List (List P.K)) E0 KLL := (projectSecond NL KLL).comp en0
  let q0 : Program _ ℕ E0 NB := (projectFirst NB NB).comp
    (naturalDivMod.comp (((lengthFramedList KL).comp Y0).fanout (constant E0 NB d)))
  let sList : Program _ (List ℕ) E0 NL := (framedPrefixRange KL).comp (q0.fanout Y0)
  let s1 : Program _ ℕ E1 NB := projectFirst NB E0
  let x1 : Program _ _ E1 E0 := projectSecond NB E0
  let c2 : Program _ ℕ E2 NB := projectFirst NB E1
  let x2 : Program _ _ E2 E1 := projectSecond NB E1
  let g3 : Program _ ℕ E3 NB := projectFirst NB E2
  let x3 : Program _ _ E3 E2 := projectSecond NB E2
  let v3 : Program _ (List P.K) E3 KL := (getAt KL []).comp
    ((add.comp (g3.fanout (multiplication.comp ((constant E3 NB d).fanout (s1.comp (x2.comp x3)))))).fanout
      (Y0.comp (x1.comp (x2.comp x3))))
  let e4 : Program _ ℕ E4 NB := projectFirst NB E3
  let x4 : Program _ _ E4 E3 := projectSecond NB E3
  let cand4 : Program _ ℕ E4 NB := add.comp ((constant E4 NB 1).fanout (add.comp
    ((multiplication.comp (e4.fanout (constant E4 NB d))).fanout (g3.comp x4))))
  let row4 : Program _ (List P.K) E4 KL :=
    (getAt KL []).comp (cand4.fanout (Γ0.comp (x1.comp (x2.comp (x3.comp x4)))))
  let Γec : Program _ P.K E4 KB := (getAt KB 0).comp ((c2.comp (x3.comp x4)).fanout row4)
  let ve : Program _ P.K E4 KB := (getAt KB 0).comp (e4.fanout (v3.comp x4))
  let term4 : Program _ P.K E4 KB := P.multiplicationProgram.comp (ve.fanout Γec)
  let inner3 : Program _ P.K E3 KB := P.fieldListSum.comp (mapOver ((rangeLen KB).comp v3) term4)
  let sum2 : Program _ P.K E2 KB := P.fieldListSum.comp (mapOver (constant E2 NL (List.range d)) inner3)
  let vec1 : Program _ (List P.K) E1 KL := mapOver ((rangeLen NB).comp (σ0.comp x1)) sum2
  mapOver sList vec1

/-- `copyStepL` as nested sums. -/
theorem copyStepL_eq_sums (σ : List ℕ) (Γ : List (List P.K)) (Y : List (List P.K)) :
    copyStepL d σ Γ Y = (List.range (Y.length / d)).map fun s => (List.range σ.length).map fun c =>
      ((List.range d).map fun g => ((List.range (Y.getD (g + d * s) []).length).map fun e =>
        (Y.getD (g + d * s) []).getD e 0 * (Γ.getD (candIdx d e g) []).getD c 0).sum).sum := by
  unfold copyStepL vadd
  refine List.map_congr_left fun s _ => List.map_congr_left fun c hc => ?_
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun g _ => ?_
  simp only [Function.comp]
  rw [getD_lcomb _ _ (List.mem_range.mp hc), list_sum_range]

/-- The list copy step program computes the list copy step of the event on `Y`. -/
theorem copyStepLP_run (Y : List (List P.K)) (e : CopyEv P.K) :
    (copyStepLP P d).run (Y, e) = copyStepL d e.2.1 e.2.2 Y := by
  rw [copyStepL_eq_sums]
  simp [copyStepLP, candIdx, List.getD_eq_getElem?_getD, Nat.min_eq_left (Nat.div_le_self _ _)]

/-- **One event of the fold of the copies** as a program. -/
def evStepProgram : Program (List (List P.K) × CopyEv P.K) (List (List P.K)) (prodBitEncoding KLL (copyEvBits P)) KLL :=
  let E0 := prodBitEncoding KLL (copyEvBits P)
  let tag : Program _ Bool E0 BB := (projectFirst BB KL).comp
    ((projectFirst (prodBitEncoding BB KL) (recEntryBits P)).comp (projectSecond KLL (copyEvBits P)))
  (selectByBool KLL).comp (tag.fanout ((copyInitProgram P).fanout (copyStepLP P d)))

/-- The event step program computes the step of the event on `Y`. -/
theorem evStepProgram_run (Y : List (List P.K)) (e : CopyEv P.K) : (evStepProgram P d).run (Y, e) = evStep d e Y := by
  simp only [evStepProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, selectByBool_run,
    copyInitProgram_run, copyStepLP_run, evStep]

/-! ## The events from the record and the copies -/

/-- The level of the start of the copy `i`: the total length of the words of the earlier copies. -/
def copyLvl (cs : List (List ℕ × List P.K)) (i : ℕ) : ℕ := ((cs.take i).map fun c => c.1.length).sum

/-- The levels are the copy levels. -/
theorem lvl_eq_copyLvl (cs : List (List ℕ × List P.K)) :
    ∀ i ≤ cs.length, lvl (fun i => (cs.getD i ([], [])).1.length) 0 i = copyLvl P cs i
  | 0, _ => rfl
  | i + 1, hi => by
    rw [lvl, lvl_eq_copyLvl cs i (by omega), copyLvl, copyLvl, List.take_add_one,
      List.getElem?_eq_getElem (by omega : i < cs.length), Option.toList_some, List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton, List.getD_eq_getElem _ _ (by omega : i < cs.length)]

/-- **The events of the copies** as a program, from the record and the copies. -/
def copyEventsProgram : Program (List (Entry P.K) × List (List ℕ × List P.K)) (List (CopyEv P.K)) (copiesInBits P)
    (listBitEncoding (copyEvBits P)) :=
  let E0 := copiesInBits P
  let E1 := prodBitEncoding NB E0
  let E2 := prodBitEncoding NB E1
  let hist0 : Program _ (List (Entry P.K)) E0 (listBitEncoding (recEntryBits P)) :=
    projectFirst (listBitEncoding (recEntryBits P)) (listBitEncoding (copyBits P))
  let cs0 : Program _ (List (List ℕ × List P.K)) E0 (listBitEncoding (copyBits P)) :=
    projectSecond (listBitEncoding (recEntryBits P)) (listBitEncoding (copyBits P))
  let i1 : Program _ ℕ E1 NB := projectFirst NB E0
  let x1 : Program _ _ E1 E0 := projectSecond NB E0
  let cp1 : Program _ (List ℕ × List P.K) E1 (copyBits P) := (getAt (copyBits P) ([], [])).comp (i1.fanout (cs0.comp x1))
  let lvl1 : Program _ ℕ E1 NB := naturalListSum.comp ((mapFramedList ((lengthFramedList NB).comp
    (projectFirst NL KL))).comp ((takeFramedList (copyBits P)).comp (i1.fanout (cs0.comp x1))))
  let j2 : Program _ ℕ E2 NB := projectFirst NB E1
  let x2 : Program _ _ E2 E1 := projectSecond NB E1
  let lev2 : Program _ (CopyEv P.K) E2 (copyEvBits P) :=
    (constant E2 (prodBitEncoding BB KL) (false, [])).fanout ((getAt (recEntryBits P) ([], [])).comp
      ((add.comp ((lvl1.comp x2).fanout j2)).fanout (hist0.comp (x1.comp x2))))
  let init1 : Program _ (CopyEv P.K) E1 (copyEvBits P) :=
    ((constant E1 BB true).fanout ((projectSecond NL KL).comp cp1)).fanout (constant E1 (recEntryBits P) ([], []))
  let evs1 : Program _ (List (CopyEv P.K)) E1 (listBitEncoding (copyEvBits P)) :=
    (consFramedList (copyEvBits P)).comp (init1.fanout
      (mapOver ((rangeLen NB).comp ((projectFirst NL KL).comp cp1)) lev2))
  (flattenFramedList (copyEvBits P)).comp (mapOver ((rangeLen (copyBits P)).comp cs0) evs1)

/-- The copy events program computes the events. -/
theorem copyEventsProgram_run (hist : List (Entry P.K)) (cs : List (List ℕ × List P.K)) :
    (copyEventsProgram P).run (hist, cs) =
      copyEvents hist (fun i => (cs.getD i ([], [])).1.length) (fun i => (cs.getD i ([], [])).2) cs.length := by
  have hlen : ((lengthFramedList NB).comp (projectFirst NL KL)).run = fun c : List ℕ × List P.K => c.1.length := by
    funext c
    simp
  simp only [copyEventsProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, constant_run,
    mapOver_run, rangeLen_run, flattenFramedList_run, consFramedList_run, selectFramedListGetD_run, add_run,
    naturalListSum_run, mapFramedList_run, takeFramedList_run, copyEvents, List.flatMap, hlen]
  congr 1
  refine List.map_congr_left fun i hi => ?_
  rw [← List.getD_eq_getElem?_getD]
  congr 2
  funext j
  rw [← List.getD_eq_getElem?_getD, lvl_eq_copyLvl P cs i (List.mem_range.mp hi).le, copyLvl]

/-! ## The capped fold of the events -/

/-- **The capped fold of the events of the copies.** -/
def copiesFoldProgram : Program ((ℕ × List (List P.K)) × List (CopyEv P.K)) (ℕ × List (List P.K))
    (TM2ThreadedListFold.inputEncoding (cappedThreadStateEncoding KLL) (copyEvBits P))
    (cappedThreadStateEncoding KLL) :=
  cappedThreadFold KLL (copyEvBits P) (evStepProgram P d) []

/-- The copies fold program computes the fold. -/
theorem copiesFoldProgram_run (cap : ℕ) (Y₀ : List (List P.K)) (evs : List (CopyEv P.K))
    (hcap : ∀ m ≤ evs.length, (listBitEncoding (listBitEncoding P.bitEncoding)).size
      ((evs.take m).foldl (fun Y e => evStep d e Y) Y₀) ≤ cap) :
    (copiesFoldProgram P d).run ((cap, Y₀), evs) = (cap, evs.foldl (fun Y e => evStep d e Y) Y₀) := by
  have hstep : (fun state entry => (evStepProgram P d).run (state, entry)) =
      fun (Y : List (List P.K)) (e : CopyEv P.K) => evStep d e Y := by
    funext Y e
    exact evStepProgram_run P d Y e
  rw [copiesFoldProgram, cappedThreadFold_run_of_prefixBound _ _ _ _ _ _ _ fun consumed remaining h => by
    have hc : consumed = evs.take consumed.length := by rw [h, List.take_left]
    have := hcap consumed.length (by rw [h, List.length_append]; omega)
    rw [← hc] at this
    unfold TM2ThreadedListFold.stateAfter
    rw [hstep]
    exact this]
  unfold TM2ThreadedListFold.foldWords
  rw [hstep]

end CChain

end SymPlGH.Evaluation.Odd.Record
