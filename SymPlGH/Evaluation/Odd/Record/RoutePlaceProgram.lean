module

public import SymPlGH.Evaluation.Odd.Record.RoutePlace
public import SymPlGH.Evaluation.Odd.Phase.CheckEntriesProgram
public import SymPlGH.Evaluation.Odd.Record.JoinCandProgram

/-!
# The placement data of a member as a program

Lemma 15.24 (the stable placement; at most `O(N²)` exchanges suffice for each sorting or
repositioning).

The exchange of two adjacent letters cuts the word (`swapAtP`). The word after a list of exchanges is a capped fold
whose cap is the encoded size of its input, since exchanges permute the letters and so keep the encoded size
(`swapsP`, `swapsP_run`); the words along the exchanges are the words after their prefixes (`routeWordsProgram`). The
exchanges of a routing are computed from its source positions (`routeJsProgram`). With the class counts, the source
positions and the tables of the generators of the checking entries (`CheckProgram`) they give the placement data of
a member (`placeProgram`, `placeProgram_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

namespace PlaceProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open JoinProg CheckProgram

local notation "NB" => natBitEncoding
local notation "NL" => listBitEncoding natBitEncoding
local notation "BB" => boolBitEncoding
local notation "PB" => prodBitEncoding natBitEncoding natBitEncoding

/-! ## The encoded size of a permuted list -/

/-- The token count of a list encoding is the sum of the element sizes plus one each, plus one. -/
theorem listEncodingTokenCount_eq_sum {α : Type} (E : BitEncoding α) : ∀ l : List α,
    listEncodingTokenCount E l = (l.map fun x => E.size x + 1).sum + 1
  | [] => rfl
  | x :: l => by
    rw [listEncodingTokenCount, listEncodingTokenCount_eq_sum E l, List.map_cons, List.sum_cons]
    omega

/-- **A permuted list has the encoded size of the list.** -/
theorem listBitEncoding_size_perm {α : Type} (E : BitEncoding α) {l l' : List α} (h : l.Perm l') :
    (listBitEncoding E).size l = (listBitEncoding E).size l' := by
  rw [listBitEncoding_size, listBitEncoding_size, listEncodingTokenCount_eq_sum, listEncodingTokenCount_eq_sum,
    (h.map _).sum_eq]

/-! ## Exchanges -/

section Swap

variable {α : Type} (E : BitEncoding α) (d₀ : α)

/-- **The exchange of the letters at the positions `j, j + 1`** as a program. -/
def swapAtP : Program (List α × ℕ) (List α) (prodBitEncoding (listBitEncoding E) NB) (listBitEncoding E) :=
  let I := prodBitEncoding (listBitEncoding E) NB
  let w : Program (List α × ℕ) (List α) I (listBitEncoding E) := projectFirst (listBitEncoding E) NB
  let j : Program (List α × ℕ) ℕ I NB := projectSecond (listBitEncoding E) NB
  let j1 : Program (List α × ℕ) ℕ I NB := add.comp (j.fanout (constant I NB 1))
  let j2 : Program (List α × ℕ) ℕ I NB := add.comp (j.fanout (constant I NB 2))
  let cond : Program (List α × ℕ) Bool I BB := lessThan.comp (j1.fanout ((lengthFramedList E).comp w))
  let pre : Program (List α × ℕ) (List α) I (listBitEncoding E) := (takeFramedList E).comp (j.fanout w)
  let x1 : Program (List α × ℕ) α I E := (selectFramedListGetD E d₀).comp (j1.fanout w)
  let x0 : Program (List α × ℕ) α I E := (selectFramedListGetD E d₀).comp (j.fanout w)
  let post : Program (List α × ℕ) (List α) I (listBitEncoding E) := (dropVariableFramedList E).comp (j2.fanout w)
  let cut : Program (List α × ℕ) (List α) I (listBitEncoding E) :=
    (appendFramedList E).comp (pre.fanout ((consFramedList E).comp (x1.fanout ((consFramedList E).comp
      (x0.fanout post)))))
  (selectByBool (listBitEncoding E)).comp (cond.fanout (cut.fanout w))

/-- Running `swapAtP` swaps at the position. -/
theorem swapAtP_run (w : List α) (j : ℕ) : (swapAtP E d₀).run (w, j) = CombExt.swapAt w j := by
  rw [CombExt.swapAt_eq d₀]
  simp only [swapAtP, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, add_run,
    constant_run, lessThan_run, lengthFramedList_run, takeFramedList_run, selectFramedListGetD_run,
    dropVariableFramedList_run, consFramedList_run, appendFramedList_run, selectByBool_run,
    ← List.getD_eq_getElem?_getD]
  by_cases h : j + 1 < w.length
  · simp only [h, decide_true, ↓reduceIte]
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]

/-- The capped fold of a list of exchanges. -/
def swapsFoldProgram : Program ((ℕ × List α) × List ℕ) (ℕ × List α)
    (TM2ThreadedListFold.inputEncoding (cappedThreadStateEncoding (listBitEncoding E)) NB)
    (cappedThreadStateEncoding (listBitEncoding E)) :=
  cappedThreadFold (listBitEncoding E) NB (swapAtP E d₀) []

/-- Running `swapsFoldProgram` with a cap bounding the intermediate sizes performs the sequence of swaps.
-/
theorem swapsFoldProgram_run (cap : ℕ) (w : List α) (js : List ℕ) (hcap : (listBitEncoding E).size w ≤ cap) :
    (swapsFoldProgram E d₀).run ((cap, w), js) = (cap, CombExt.swapsWord w js) := by
  have hstep : (fun state entry => (swapAtP E d₀).run (state, entry)) = CombExt.swapAt := by
    funext v j
    exact swapAtP_run E d₀ v j
  rw [swapsFoldProgram, cappedThreadFold_run_of_prefixBound _ _ _ _ _ _ _ fun consumed remaining _ => by
    unfold TM2ThreadedListFold.stateAfter
    rw [hstep, ← CombExt.swapsWord_eq_foldl, listBitEncoding_size_perm E (CombExt.swapsWord_perm w consumed)]
    exact hcap]
  unfold TM2ThreadedListFold.foldWords
  rw [hstep, CombExt.swapsWord_eq_foldl]

/-- The encoded size of a word and a list of exchanges, in unary. -/
def swapsSizeProgram : Program (List α × List ℕ) ℕ (prodBitEncoding (listBitEncoding E) NL) unaryNatBitEncoding :=
  (framedListLengthUnary boolBitEncoding).comp (frameBoolList.comp
    (encodeAsBits (prodBitEncoding (listBitEncoding E) NL)))

/-- Running `swapsSizeProgram` gives the encoded size of the input. -/
theorem swapsSizeProgram_run (x : List α × List ℕ) :
    (swapsSizeProgram E).run x = (prodBitEncoding (listBitEncoding E) NL).size x := by
  simp [swapsSizeProgram, BitEncoding.size]

/-- The input of the capped fold of a list of exchanges: the cap from the encoded size, the word, the exchanges. -/
def swapsInProgram : Program (List α × List ℕ) ((ℕ × List α) × List ℕ) (prodBitEncoding (listBitEncoding E) NL)
    (TM2ThreadedListFold.inputEncoding (cappedThreadStateEncoding (listBitEncoding E)) NB) :=
  ((swapsSizeProgram E).fanout (projectFirst (listBitEncoding E) NL)).fanout (projectSecond (listBitEncoding E) NL)

/-- Running `swapsInProgram` pairs the input with its size. -/
theorem swapsInProgram_run (w : List α) (js : List ℕ) :
    (swapsInProgram E).run (w, js) = (((prodBitEncoding (listBitEncoding E) NL).size (w, js), w), js) := by
  simp only [swapsInProgram, Program.fanout_run, swapsSizeProgram_run, projectFirst_run, projectSecond_run]

/-- The capped fold of a list of exchanges on its input. -/
def swapsCoreProgram : Program (List α × List ℕ) (ℕ × List α) (prodBitEncoding (listBitEncoding E) NL)
    (prodBitEncoding unaryNatBitEncoding (listBitEncoding E)) :=
  (swapsFoldProgram E d₀).comp (swapsInProgram E)

/-- Running `swapsCoreProgram` gives the cap and the swapped word. -/
theorem swapsCoreProgram_run (w : List α) (js : List ℕ) :
    (swapsCoreProgram E d₀).run (w, js) =
      ((prodBitEncoding (listBitEncoding E) NL).size (w, js), CombExt.swapsWord w js) := by
  rw [swapsCoreProgram, Program.comp_run, swapsInProgram_run]
  exact swapsFoldProgram_run E d₀ _ w js (by simp only [prodBitEncoding_size]; omega)

/-- **The word after a list of exchanges** as a program, capped by the encoded size of its input. -/
def swapsP : Program (List α × List ℕ) (List α) (prodBitEncoding (listBitEncoding E) NL) (listBitEncoding E) :=
  (projectSecond unaryNatBitEncoding (listBitEncoding E)).comp (swapsCoreProgram E d₀)

/-- Running `swapsP` performs the sequence of swaps. -/
theorem swapsP_run (w : List α) (js : List ℕ) : (swapsP E d₀).run (w, js) = CombExt.swapsWord w js := by
  rw [swapsP, Program.comp_run, swapsCoreProgram_run, projectSecond_run]

/-- **The words along a list of exchanges** as a program. -/
def routeWordsProgram : Program (List α × List ℕ) (List (List α)) (prodBitEncoding (listBitEncoding E) NL)
    (listBitEncoding (listBitEncoding E)) :=
  let I := prodBitEncoding (listBitEncoding E) NL
  let js : Program (List α × List ℕ) (List ℕ) I NL := projectSecond (listBitEncoding E) NL
  let ts : Program (List α × List ℕ) (List ℕ) I NL :=
    (framedPrefixRangeSucc NB).comp (((lengthFramedList NB).comp js).fanout js)
  mapOver ts ((swapsP E d₀).comp (((projectFirst (listBitEncoding E) NL).comp (projectSecond NB I)).fanout
    ((takeFramedList NB).comp ((projectFirst NB I).fanout (js.comp (projectSecond NB I))))))

/-- Running `routeWordsProgram` gives the route words. -/
theorem routeWordsProgram_run (w : List α) (js : List ℕ) :
    (routeWordsProgram E d₀).run (w, js) = CombExt.routeWords w js := by
  simp only [routeWordsProgram, mapOver_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    framedPrefixRangeSucc_run, lengthFramedList_run, min_self, takeFramedList_run, swapsP_run, CombExt.routeWords,
    ← List.range_succ]

end Swap

/-! ## The exchanges from the source positions -/

/-- `(k, (ord, i)) ↦ [ord_k < ord_i]`. -/
def lowerPred : Program (ℕ × (List ℕ × ℕ)) Bool (prodBitEncoding NB (prodBitEncoding NL NB)) BB :=
  let I := prodBitEncoding NB (prodBitEncoding NL NB)
  let k : Program (ℕ × (List ℕ × ℕ)) ℕ I NB := projectFirst NB (prodBitEncoding NL NB)
  let ord : Program (ℕ × (List ℕ × ℕ)) (List ℕ) I NL := (projectFirst NL NB).comp (projectSecond NB _)
  let i : Program (ℕ × (List ℕ × ℕ)) ℕ I NB := (projectSecond NL NB).comp (projectSecond NB _)
  lessThan.comp (((selectFramedListGetD NB 0).comp (k.fanout ord)).fanout
    ((selectFramedListGetD NB 0).comp (i.fanout ord)))

/-- Running `lowerPred` decides whether the `k`-th entry is below the `i`-th. -/
@[simp] theorem lowerPred_run (k : ℕ) (ord : List ℕ) (i : ℕ) :
    lowerPred.run (k, (ord, i)) = decide (ord.getD k 0 < ord.getD i 0) := by
  simp [lowerPred, selectFramedListGetD_run, List.getD_eq_getElem?_getD]

/-- **The position of the letter of a target position** in the remaining word, as a program on `(i, ord)`. -/
def relPosProgram : Program (ℕ × List ℕ) ℕ (prodBitEncoding NB NL) NB :=
  let I := prodBitEncoding NB NL
  let i : Program (ℕ × List ℕ) ℕ I NB := projectFirst NB NL
  let ord : Program (ℕ × List ℕ) (List ℕ) I NL := projectSecond NB NL
  let oi : Program (ℕ × List ℕ) ℕ I NB := (selectFramedListGetD NB 0).comp (i.fanout ord)
  let below : Program (ℕ × List ℕ) ℕ I NB :=
    (countWhere lowerPred).comp (((framedPrefixRange NB).comp (i.fanout ord)).fanout (ord.fanout i))
  subtract.comp (oi.fanout below)

/-- Running `relPosProgram` computes the relative position. -/
theorem relPosProgram_run (i : ℕ) (ord : List ℕ) (hi : i ≤ ord.length) :
    relPosProgram.run (i, ord) = CombExt.relPos ord i := by
  simp only [relPosProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    selectFramedListGetD_run, framedPrefixRange_run, countWhere_run, lowerPred_run, subtract_run,
    Nat.min_eq_left hi, ← List.getD_eq_getElem?_getD]
  rfl

/-- The exchanges carrying the letter of the target position `i` to the position `i`, as a program on `(i, ord)`. -/
def blockP : Program (ℕ × List ℕ) (List ℕ) (prodBitEncoding NB NL) NL :=
  let I := prodBitEncoding NB NL
  let r : Program (ℕ × List ℕ) (List ℕ) I NL := (framedPrefixRange NB).comp (relPosProgram.fanout (projectSecond NB NL))
  (reverseFramedList NB).comp (mapOver r (add.comp ((projectFirst NB I).fanout
    ((projectFirst NB NL).comp (projectSecond NB I)))))

/-- Running `blockP` computes the block of swaps for the `i`-th entry. -/
theorem blockP_run (i : ℕ) (ord : List ℕ) (hi : i ≤ ord.length) :
    blockP.run (i, ord) = ((List.range (min (CombExt.relPos ord i) ord.length)).map (· + i)).reverse := by
  simp only [blockP, Program.comp_run, Program.fanout_run, mapOver_run, projectFirst_run, projectSecond_run,
    framedPrefixRange_run, relPosProgram_run i ord hi, add_run, reverseFramedList_run]

/-- **The exchanges of a routing from its source positions** as a program. -/
def routeJsProgram : Program (List ℕ) (List ℕ) NL NL :=
  (flattenFramedList NB).comp (mapOver (rangeLen NB) blockP)

/-- Running `routeJsProgram` computes the bounded route swaps. -/
theorem routeJsProgram_run (ord : List ℕ) : routeJsProgram.run ord = CombExt.routeJsB ord := by
  simp only [routeJsProgram, Program.comp_run, mapOver_run, rangeLen_run, flattenFramedList_run, CombExt.routeJsB,
    List.flatMap_def]
  refine congrArg List.flatten (List.map_congr_left fun i hi => ?_)
  exact blockP_run i ord (List.mem_range.mp hi).le

/-! ## The placement data of a member -/

variable {K : Type} (T : CheckTables K) (sw : List ℕ)

/-- **The placement data of a member** as a program, on the exponent list, the word of pieces and its class codes:
the agreement of the class counts, the exchanges of the routing and the words along them. -/
def placeProgram : Program (List ℕ × (List ℕ × List ℕ)) (Bool × (List ℕ × List (List (ℕ × ℕ))))
    (prodBitEncoding NL (prodBitEncoding NL NL))
    (prodBitEncoding BB (prodBitEncoding NL (listBitEncoding (listBitEncoding PB)))) :=
  let I := prodBitEncoding NL (prodBitEncoding NL NL)
  let ks : Program (List ℕ × (List ℕ × List ℕ)) (List ℕ) I NL := projectFirst NL (prodBitEncoding NL NL)
  let u : Program (List ℕ × (List ℕ × List ℕ)) (List ℕ) I NL := (projectFirst NL NL).comp (projectSecond NL _)
  let cl : Program (List ℕ × (List ℕ × List ℕ)) (List ℕ) I NL := (projectSecond NL NL).comp (projectSecond NL _)
  let sq := seqProgram.comp (ks.fanout u)
  let col := (flatTable T.gCol).comp sq
  let wW := (flatTable T.gWord).comp sq
  let ok := (countsOkProgram T.codes).comp (col.fanout cl)
  let js := routeJsProgram.comp ((ordProgram sw).comp (col.fanout cl))
  let p₀ := (zipFramedListsWithDefault NB NB 0).comp (wW.fanout col)
  ok.fanout (js.fanout ((routeWordsProgram PB (0, 0)).comp (p₀.fanout js)))

/-- **The program prints the placement data** of a member, for exponents at most the length of the word, one for each
generator, and generator tables with class codes for every letter. -/
theorem placeProgram_run (ks u cl : List ℕ) (hks : ks.length = T.gWord.length) (hk : ∀ k ∈ ks, k ≤ u.length)
    (hgl : ∀ i, (T.gWord.getD i []).length ≤ (T.gCol.getD i []).length) :
    (placeProgram T sw).run (ks, (u, cl)) = T.placeData sw ks cl := by
  have hseq : seqProgram.run (ks, u) = T.seq ks := by rw [seqProgram_run _ _ hk, CheckTables.seq, hks]
  have hlen : (T.wordW ks).length ≤ (T.colW ks).length := by
    simp only [CheckTables.wordW, CheckTables.colW, List.length_flatMap]
    exact List.sum_le_sum fun i _ => hgl i
  simp only [placeProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, hseq,
    flatTable_run, countsOkProgram_run, ordProgram_run, routeJsProgram_run, zipFramedListsWithDefault_run,
    routeWordsProgram_run]
  rw [show ((T.seq ks).flatMap fun i => T.gWord.getD i []) = T.wordW ks from rfl,
    show ((T.seq ks).flatMap fun i => T.gCol.getD i []) = T.colW ks from rfl,
    mapIdx_getD_eq_zip_of_le 0 _ _ hlen]
  rfl

end PlaceProg

end SymPlGH.Evaluation.Odd.Record
