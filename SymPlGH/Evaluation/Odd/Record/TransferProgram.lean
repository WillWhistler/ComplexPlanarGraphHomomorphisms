module

public import SymPlGH.Evaluation.Odd.Record.MonoTabProgram
public import SymPlGH.Complexity.Structured.FramedList

/-!
# One bounded exchange as a program

See Section 12.

The coordinates after one bounded exchange (`trStep`, the transfer `transferL`) as a program (`trStepP`,
`trStepProgram_run`): the codes of the flagged members of the old record (`monoTabProgram`), their exchanged codes
(`exchCodesProgram`), the chains of the terms in the new record as the coordinates of their one-letter copies (`chainP`,
through `copiesP`), the rows of the exchange (`rowP`) and their combination with the coordinates.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Statement
open JoinProg
open scoped BigOperators

namespace CChain

local notation "NB" => natBitEncoding
local notation "NL" => listBitEncoding natBitEncoding
local notation "NLL" => listBitEncoding (listBitEncoding natBitEncoding)
local notation "BB" => boolBitEncoding

/-! ## The number of flagged members at the length of a record -/

/-- The flags of the last level of a record, or one flag at the empty record. -/
def lastFlags {K : Type} (hist : List (Entry K)) : List ℕ := ((hist.reverse.map Prod.fst) ++ [[0]]).getD 0 []

/-- The number of entries at the end of a history is the number of last flags. -/
theorem nAt_length_eq {K : Type} (hist : List (Entry K)) : nAt hist hist.length = (lastFlags hist).length := by
  rcases List.eq_nil_or_concat hist with rfl | ⟨l, e, rfl⟩
  · rfl
  · rw [List.concat_eq_append, List.length_append, List.length_singleton]
    show ((l ++ [e]).getD l.length ([], [])).1.length = _
    rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
    simp [lastFlags]

variable {dP : ℕ} (P : Presentation dP) (d : ℕ)

local notation "KB" => P.bitEncoding
local notation "KL" => listBitEncoding P.bitEncoding
local notation "KLL" => listBitEncoding (listBitEncoding P.bitEncoding)

/-- The flags of the last level of a record as a program. -/
def lastFlagsProgram : Program (List (Entry P.K)) (List ℕ) (listBitEncoding (recEntryBits P)) NL :=
  let E0 := listBitEncoding (recEntryBits P)
  (getAt NL []).comp ((constant E0 NB 0).fanout ((appendFramedList NL).comp
    (((mapFramedList (projectFirst NL KLL)).comp (reverseFramedList (recEntryBits P))).fanout
      (constant E0 NLL [[0]]))))

/-- Running `lastFlagsProgram` computes the last flags. -/
theorem lastFlagsProgram_run (hist : List (Entry P.K)) : (lastFlagsProgram P).run hist = lastFlags hist := by
  simp only [lastFlagsProgram, lastFlags, Program.comp_run, Program.fanout_run, constant_run, appendFramedList_run,
    mapFramedList_run, reverseFramedList_run, selectFramedListGetD_run, List.getD_eq_getElem?_getD]
  rfl

/-! ## The weights and the one-letter copies of a chain -/

/-- **The weights of a letter code** as a program: the unit expansion for `0`, the indicator of `y − 1` else. -/
def letterWP : Program (List P.K × ℕ) (List P.K) (prodBitEncoding KL NB) KL :=
  let E0 := prodBitEncoding KL NB
  let E1 := prodBitEncoding NB E0
  let y0 : Program _ ℕ E0 NB := projectSecond KL NB
  let ind1 : Program _ P.K E1 KB := (selectByBool KB).comp ((equal.comp ((add.comp ((projectFirst NB E0).fanout
    (constant E1 NB 1))).fanout (y0.comp (projectSecond NB E0)))).fanout
      ((constant E1 KB 1).fanout (constant E1 KB 0)))
  (selectByBool KL).comp ((equal.comp (y0.fanout (constant E0 NB 0))).fanout
    ((projectFirst KL NB).fanout (mapOver (constant E0 NL (List.range d)) ind1)))

/-- Running `letterWP` computes the letter vector. -/
theorem letterWP_run (u : List P.K) (y : ℕ) : (letterWP P d).run (u, y) = letterW d u y := by
  simp only [letterWP, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, constant_run,
    equal_run, add_run, selectByBool_run, mapOver_run, letterW, ind]
  by_cases hy : y = 0
  · simp [hy]
  · simp only [hy, decide_false, Bool.false_eq_true, ↓reduceIte]
    refine List.map_congr_left fun g' _ => ?_
    by_cases hg : g' = y - 1
    · simp [hg, show y - 1 + 1 = y by omega]
    · simp [hg, show g' + 1 ≠ y by omega]

/-- **The one-letter copies of a chain** as a program. -/
def chainCopiesProgram : Program (List (List P.K) × List ℕ) (List (List ℕ × List P.K)) (prodBitEncoding (listBitEncoding KL) NL)
    (listBitEncoding (copyBits P)) :=
  let E0 := prodBitEncoding (listBitEncoding KL) NL
  let E1 := prodBitEncoding NB E0
  let k1 : Program _ ℕ E1 NB := projectFirst NB E0
  let x1 : Program _ _ E1 E0 := projectSecond NB E0
  let u1 : Program _ (List P.K) E1 KL := (getAt KL []).comp (k1.fanout ((projectFirst (listBitEncoding KL) NL).comp x1))
  let y1 : Program _ ℕ E1 NB := (getAt NB 0).comp (k1.fanout ((projectSecond (listBitEncoding KL) NL).comp x1))
  mapOver ((rangeLen NB).comp (projectSecond (listBitEncoding KL) NL))
    ((constant E1 NL [0]).fanout ((letterWP P d).comp (u1.fanout y1)))

/-- Running `chainCopiesProgram` computes the chain copies. -/
theorem chainCopiesProgram_run (ues : List (List P.K)) (cd : List ℕ) :
    (chainCopiesProgram P d).run (ues, cd) = chainCopies d ues cd := by
  simp only [chainCopiesProgram, chainCopies, mapOver_run, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, constant_run, rangeLen_run, selectFramedListGetD_run, letterWP_run,
    List.getD_eq_getElem?_getD]

/-- **The chain along codes in a record** as a program, through the coordinates of its one-letter copies. -/
def chainP : Program (List (Entry P.K) × (List (List P.K) × List ℕ)) (List P.K)
    (prodBitEncoding (listBitEncoding (recEntryBits P)) (prodBitEncoding (listBitEncoding KL) NL)) KL :=
  (copiesP P d).comp ((projectFirst (listBitEncoding (recEntryBits P)) (prodBitEncoding (listBitEncoding KL) NL)).fanout
    ((chainCopiesProgram P d).comp (projectSecond (listBitEncoding (recEntryBits P)) (prodBitEncoding (listBitEncoding KL) NL))))

/-- Running `chainP` computes the chain. -/
theorem chainP_run (hist : List (Entry P.K)) (ues : List (List P.K)) (cd : List ℕ) :
    (chainP P d).run (hist, (ues, cd)) = chainOf d hist ues cd := by
  rw [chainP, Program.comp_run, Program.fanout_run, projectFirst_run, Program.comp_run, projectSecond_run,
    chainCopiesProgram_run, copiesProgram_run]
  rfl

/-! ## The exchange on codes -/

/-- **The bounded exchange on codes** as a program, with the exchange table read at the codes of the two members. -/
def exchCodesProgram : Program ((List P.K × ℕ) × List ℕ) (List (P.K × List ℕ)) (prodBitEncoding (prodBitEncoding KL NB) NL)
    (listBitEncoding (prodBitEncoding KB NL)) :=
  let E0 := prodBitEncoding (prodBitEncoding KL NB) NL
  let E1 := prodBitEncoding NB E0
  let E2 := prodBitEncoding NB E1
  let Et0 : Program _ (List P.K) E0 KL := (projectFirst KL NB).comp (projectFirst (prodBitEncoding KL NB) NL)
  let j0 : Program _ ℕ E0 NB := (projectSecond KL NB).comp (projectFirst (prodBitEncoding KL NB) NL)
  let cd0 : Program _ (List ℕ) E0 NL := projectSecond (prodBitEncoding KL NB) NL
  let j10 : Program _ ℕ E0 NB := add.comp (j0.fanout (constant E0 NB 1))
  let c0 : Program _ ℕ E0 NB := (getAt NB 0).comp (j0.fanout cd0)
  let c10 : Program _ ℕ E0 NB := (getAt NB 0).comp (j10.fanout cd0)
  let isA : Program _ Bool E0 BB := equal.comp ((multiplication.comp (c0.fanout c10)).fanout (constant E0 NB 0))
  let swapped : Program _ (List ℕ) E0 NL := (setFramedList NB).comp ((j10.fanout c0).fanout
    ((setFramedList NB).comp ((j0.fanout c10).fanout cd0)))
  let brA : Program _ (List (P.K × List ℕ)) E0 (listBitEncoding (prodBitEncoding KB NL)) :=
    (singletonFramedList (prodBitEncoding KB NL)).comp ((constant E0 KB 1).fanout swapped)
  let h2 : Program _ ℕ E2 NB := (projectFirst NB E0).comp (projectSecond NB E1)
  let g2 : Program _ ℕ E2 NB := projectFirst NB E1
  let x2 : Program _ _ E2 E0 := (projectSecond NB E0).comp (projectSecond NB E1)
  let idx2 : Program _ ℕ E2 NB := add.comp ((multiplication.comp ((add.comp ((multiplication.comp
    ((add.comp ((multiplication.comp ((c0.comp x2).fanout (constant E2 NB (d + 1)))).fanout (c10.comp x2))).fanout
      (constant E2 NB d))).fanout h2)).fanout (constant E2 NB d))).fanout g2)
  let val2 : Program _ P.K E2 KB := (getAt KB 0).comp (idx2.fanout (Et0.comp x2))
  let cd2 : Program _ (List ℕ) E2 NL := (setFramedList NB).comp (((j10.comp x2).fanout
    (add.comp (g2.fanout (constant E2 NB 1)))).fanout ((setFramedList NB).comp (((j0.comp x2).fanout
      (add.comp (h2.fanout (constant E2 NB 1)))).fanout (cd0.comp x2))))
  let row1 : Program _ (List (P.K × List ℕ)) E1 (listBitEncoding (prodBitEncoding KB NL)) :=
    mapOver (constant E1 NL (List.range d)) (val2.fanout cd2)
  let brB : Program _ (List (P.K × List ℕ)) E0 (listBitEncoding (prodBitEncoding KB NL)) :=
    (flattenFramedList (prodBitEncoding KB NL)).comp (mapOver (constant E0 NL (List.range d)) row1)
  (selectByBool (listBitEncoding (prodBitEncoding KB NL))).comp (isA.fanout (brA.fanout brB))

/-- Running `exchCodesProgram` computes the exchange codes. -/
theorem exchCodesProgram_run (Et : List P.K) (j : ℕ) (cd : List ℕ) :
    (exchCodesProgram P d).run ((Et, j), cd) = exchCodes d (fun g h h' g' => tabEC d Et (g + 1) (h + 1) h' g') j cd := by
  simp only [exchCodesProgram, exchCodes, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    constant_run, selectFramedListGetD_run, equal_run, selectByBool_run, add_run, multiplication_run,
    setFramedList_run, singletonFramedList_run, mapOver_run, flattenFramedList_run, ← List.getD_eq_getElem?_getD]
  simp only [decide_eq_true_eq]
  split_ifs with h
  · rfl
  · have h0 : cd.getD j 0 ≠ 0 := fun h0 => h (by rw [h0, Nat.zero_mul])
    have h1 : cd.getD (j + 1) 0 ≠ 0 := fun h1 => h (by rw [h1, Nat.mul_zero])
    rw [List.flatMap_def]
    congr 1
    refine List.map_congr_left fun h' _ => List.map_congr_left fun g' _ => ?_
    rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero h0), Nat.sub_add_cancel (Nat.pos_of_ne_zero h1), tabEC]

/-! ## The combinations -/

/-- **A combination `∑_t t.1 • t.2` of vectors** as a program, the length read from a list. -/
def vsumProgram : Program (List ℕ × List (P.K × List P.K)) (List P.K)
    (prodBitEncoding NL (listBitEncoding (prodBitEncoding KB KL))) KL :=
  let E0 := prodBitEncoding NL (listBitEncoding (prodBitEncoding KB KL))
  let E1 := prodBitEncoding NB E0
  let E2 := prodBitEncoding (prodBitEncoding KB KL) E1
  let t2 : Program _ (P.K × List P.K) E2 (prodBitEncoding KB KL) := projectFirst (prodBitEncoding KB KL) E1
  let c2 : Program _ ℕ E2 NB := (projectFirst NB E0).comp (projectSecond (prodBitEncoding KB KL) E1)
  let term2 : Program _ P.K E2 KB := P.multiplicationProgram.comp (((projectFirst KB KL).comp t2).fanout
    ((getAt KB 0).comp (c2.fanout ((projectSecond KB KL).comp t2))))
  mapOver ((rangeLen NB).comp (projectFirst NL (listBitEncoding (prodBitEncoding KB KL))))
    (P.fieldListSum.comp (mapOver ((projectSecond NL (listBitEncoding (prodBitEncoding KB KL))).comp
      (projectSecond NB E0)) term2))

/-- Running `vsumProgram` computes the vector sum. -/
theorem vsumProgram_run (fl : List ℕ) (ts : List (P.K × List P.K)) : (vsumProgram P).run (fl, ts) = vsum fl.length ts := by
  simp only [vsumProgram, vsum, mapOver_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    rangeLen_run, Presentation.fieldListSum_run, Presentation.multiplicationProgram_run, selectFramedListGetD_run,
    List.getD_eq_getElem?_getD]

/-- **A combination of rows** as a program, the length read from a list. -/
def lcombProgram : Program (List ℕ × (List P.K × List (List P.K))) (List P.K) (prodBitEncoding NL (prodBitEncoding KL KLL))
    KL :=
  let E0 := prodBitEncoding NL (prodBitEncoding KL KLL)
  let E1 := prodBitEncoding NB E0
  let E2 := prodBitEncoding NB E1
  let ζ0 : Program _ (List P.K) E0 KL := (projectFirst KL KLL).comp (projectSecond NL (prodBitEncoding KL KLL))
  let rows0 : Program _ (List (List P.K)) E0 KLL := (projectSecond KL KLL).comp (projectSecond NL (prodBitEncoding KL KLL))
  let e2 : Program _ ℕ E2 NB := projectFirst NB E1
  let c2 : Program _ ℕ E2 NB := (projectFirst NB E0).comp (projectSecond NB E1)
  let x2 : Program _ _ E2 E0 := (projectSecond NB E0).comp (projectSecond NB E1)
  let term2 : Program _ P.K E2 KB := P.multiplicationProgram.comp (((getAt KB 0).comp (e2.fanout (ζ0.comp x2))).fanout
    ((getAt KB 0).comp (c2.fanout ((getAt KL []).comp (e2.fanout (rows0.comp x2))))))
  mapOver ((rangeLen NB).comp (projectFirst NL (prodBitEncoding KL KLL)))
    (P.fieldListSum.comp (mapOver ((rangeLen KB).comp (ζ0.comp (projectSecond NB E0))) term2))

/-- Running `lcombProgram` computes the linear combination. -/
theorem lcombProgram_run (fl : List ℕ) (ζ : List P.K) (rows : List (List P.K)) :
    (lcombProgram P).run (fl, (ζ, rows)) = lcomb fl.length ζ fun e => rows.getD e [] := by
  simp only [lcombProgram, lcomb, mapOver_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    rangeLen_run, Presentation.fieldListSum_run, Presentation.multiplicationProgram_run, selectFramedListGetD_run,
    List.getD_eq_getElem?_getD]

/-- The linear combination depends only on the rows used. -/
theorem lcomb_congr_rows {K : Type} [CommRing K] (n : ℕ) (v : List K) {row row' : ℕ → List K}
    (h : ∀ e < v.length, row e = row' e) : lcomb n v row = lcomb n v row' := by
  unfold lcomb
  refine List.map_congr_left fun c _ => congrArg List.sum (List.map_congr_left fun e he => ?_)
  rw [h e (List.mem_range.mp he)]

/-! ## One exchange -/

/-- The encoding of an event of a list of exchanges. -/
abbrev trEvBits : BitEncoding (TrEv P.K) :=
  prodBitEncoding (recPairBits P) (prodBitEncoding (listBitEncoding KL) (prodBitEncoding KL NB))

/-- The encoding of the context of an exchange: the coordinates, the event, the codes of the flagged members of the
old record and the flags of the last level of the new record. -/
abbrev trCtxBits : BitEncoding ((List P.K × TrEv P.K) × (List (List ℕ) × List ℕ)) :=
  prodBitEncoding (prodBitEncoding KL (trEvBits P)) (prodBitEncoding NLL NL)

/-- The context of an exchange as a program. -/
def trCtxProgram : Program (List P.K × TrEv P.K) ((List P.K × TrEv P.K) × (List (List ℕ) × List ℕ))
    (prodBitEncoding KL (trEvBits P)) (trCtxBits P) :=
  let E0 := prodBitEncoding KL (trEvBits P)
  let recs : Program _ _ E0 (recPairBits P) :=
    (projectFirst (recPairBits P) (prodBitEncoding (listBitEncoding KL) (prodBitEncoding KL NB))).comp
      (projectSecond KL (trEvBits P))
  (Program.identity E0).fanout (((monoTabProgram P d).comp recs).fanout ((lastFlagsProgram P).comp
    ((projectSecond (listBitEncoding (recEntryBits P)) (listBitEncoding (recEntryBits P))).comp recs)))

/-- Running `trCtxProgram` computes the transfer context. -/
theorem trCtxProgram_run (hd : 0 < d) (ζ : List P.K) (ev : TrEv P.K) :
    (trCtxProgram P d).run (ζ, ev) = ((ζ, ev), (monoTab d ev.1.1 ev.1.2.length, lastFlags ev.1.2)) := by
  simp only [trCtxProgram, Program.fanout_run, Program.comp_run, Program.identity_run, projectFirst_run, projectSecond_run,
    monoTabProgram_run P d hd, lastFlagsProgram_run]

/-- **The row of a flagged member of the old word** as a program: the combination of the chains of its exchanged codes
with their coefficients. -/
def rowP : Program (ℕ × ((List P.K × TrEv P.K) × (List (List ℕ) × List ℕ))) (List P.K)
    (prodBitEncoding NB (trCtxBits P)) KL :=
  let E0 := trCtxBits P
  let E1 := prodBitEncoding NB E0
  let E2 := prodBitEncoding (prodBitEncoding KB NL) E1
  let x1 : Program _ _ E1 E0 := projectSecond NB E0
  let ev1 : Program _ (TrEv P.K) E1 (trEvBits P) :=
    (projectSecond KL (trEvBits P)).comp ((projectFirst (prodBitEncoding KL (trEvBits P)) (prodBitEncoding NLL NL)).comp x1)
  let tail1 : Program _ (List (List P.K) × (List P.K × ℕ)) E1 (prodBitEncoding (listBitEncoding KL) (prodBitEncoding KL NB)) :=
    (projectSecond (recPairBits P) (prodBitEncoding (listBitEncoding KL) (prodBitEncoding KL NB))).comp ev1
  let hist1 : Program _ (List (Entry P.K)) E1 (listBitEncoding (recEntryBits P)) :=
    (projectSecond (listBitEncoding (recEntryBits P)) (listBitEncoding (recEntryBits P))).comp
      ((projectFirst (recPairBits P) (prodBitEncoding (listBitEncoding KL) (prodBitEncoding KL NB))).comp ev1)
  let ues1 : Program _ (List (List P.K)) E1 (listBitEncoding KL) :=
    (projectFirst (listBitEncoding KL) (prodBitEncoding KL NB)).comp tail1
  let Etj1 : Program _ (List P.K × ℕ) E1 (prodBitEncoding KL NB) :=
    (projectSecond (listBitEncoding KL) (prodBitEncoding KL NB)).comp tail1
  let tab1 : Program _ (List (List ℕ)) E1 NLL :=
    (projectFirst NLL NL).comp ((projectSecond (prodBitEncoding KL (trEvBits P)) (prodBitEncoding NLL NL)).comp x1)
  let fl1 : Program _ (List ℕ) E1 NL :=
    (projectSecond NLL NL).comp ((projectSecond (prodBitEncoding KL (trEvBits P)) (prodBitEncoding NLL NL)).comp x1)
  let cd1 : Program _ (List ℕ) E1 NL := (getAt NL []).comp ((projectFirst NB E0).fanout tab1)
  let t2 : Program _ (P.K × List ℕ) E2 (prodBitEncoding KB NL) := projectFirst (prodBitEncoding KB NL) E1
  let x2 : Program _ _ E2 E1 := projectSecond (prodBitEncoding KB NL) E1
  let ch2 : Program _ (List P.K) E2 KL := (chainP P d).comp ((hist1.comp x2).fanout ((ues1.comp x2).fanout
    ((projectSecond KB NL).comp t2)))
  let terms1 : Program _ (List (P.K × List P.K)) E1 (listBitEncoding (prodBitEncoding KB KL)) :=
    mapOver ((exchCodesProgram P d).comp (Etj1.fanout cd1)) (((projectFirst KB NL).comp t2).fanout ch2)
  (vsumProgram P).comp (fl1.fanout terms1)

/-- **One exchange** as a program. -/
def trStepP : Program (List P.K × TrEv P.K) (List P.K) (prodBitEncoding KL (trEvBits P)) KL :=
  let E0 := trCtxBits P
  let ζ0 : Program _ (List P.K) E0 KL :=
    (projectFirst KL (trEvBits P)).comp (projectFirst (prodBitEncoding KL (trEvBits P)) (prodBitEncoding NLL NL))
  let fl0 : Program _ (List ℕ) E0 NL :=
    (projectSecond NLL NL).comp (projectSecond (prodBitEncoding KL (trEvBits P)) (prodBitEncoding NLL NL))
  (lcombProgram P).comp ((fl0.fanout (ζ0.fanout (mapOver ((rangeLen KB).comp ζ0) (rowP P d)))).comp (trCtxProgram P d))

/-- **The program of one exchange computes the exchange.** -/
theorem trStepProgram_run (hd : 0 < d) (ζ : List P.K) (ev : TrEv P.K) : (trStepP P d).run (ζ, ev) = trStep d ζ ev := by
  first | rw [trStepP, Program.comp_run, Program.comp_run, trCtxProgram_run P d hd] | (rw [trStepP]; dsimp only; rw [Program.comp_run, Program.comp_run, trCtxProgram_run P d hd])
  simp only [Program.fanout_run, Program.comp_run, projectFirst_run, projectSecond_run, mapOver_run, rangeLen_run,
    lcombProgram_run]
  rw [trStep, transferL, ← nAt_length_eq]
  refine lcomb_congr_rows _ _ fun e he => ?_
  rw [List.getD_eq_getElem _ _ (by simpa using he), List.getElem_map, List.getElem_range]
  simp only [rowP, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, mapOver_run,
    selectFramedListGetD_run, vsumProgram_run, chainP_run, ← List.getD_eq_getElem?_getD, ← nAt_length_eq]
  rw [show ev.2.2 = (ev.2.2.1, ev.2.2.2) from rfl, exchCodesProgram_run]

end CChain

end SymPlGH.Evaluation.Odd.Record
