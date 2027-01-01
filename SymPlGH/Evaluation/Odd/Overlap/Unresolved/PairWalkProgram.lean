module

public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.PairWalkTable
public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.SplitProgram
public import SymPlGH.Complexity.Structured.FramedListCartesian
public import SymPlGH.Complexity.Structured.FramedListSingleton
public import SymPlGH.Complexity.Structured.FramedListAllBool
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.ThreadedListFold

/-!
# The alternating cycles as list programs

Theorem 15.22 (on the paired list the union of the two matchings is a disjoint
collection of alternating cycles, and the evaluation uses linearly many bounded matrix products).

* `blockAtProgram`: the block containing a position (`blockOf`), by the first index of a membership
  bit; `partnerProgram`, `partnerTableProgram`: the partner tables.
* `iterProgram`: the iterates of the step `p ↦ pB[pA[p]]`, by a threaded fold whose state keeps the
  two tables and one position (`step_envelope`: the state never exceeds twice the input).
* `cyclesProgram`: the walks from the least points (`cyclesProgram_run`: `cyclesPos`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold
open Doubling (blockBits)

abbrev PairWalkProgram.NB := natBitEncoding
open PairWalkProgram
abbrev PairWalkProgram.NL := listBitEncoding natBitEncoding
abbrev PairWalkProgram.BoB := boolBitEncoding

section Blocks

variable {m : ℕ}

abbrev PairWalkProgram.BB (m : ℕ) := blockBits m
abbrev BL_pairWalkProgram (m : ℕ) := listBitEncoding (blockBits m)

/-- Whether a position lies in a block. -/
def memProgram (m : ℕ) : Program (Block m × ℕ) Bool (prodBitEncoding (BB m) NB) BoB :=
  let pos := (projectSecond (finBitEncoding m) NL).comp (projectFirst (BB m) NB)
  let p := projectSecond (BB m) NB
  lessThan.comp (((firstIndexFramedList NB).comp (p.fanout pos)).fanout
    ((lengthFramedList NB).comp pos))

/-- The membership program decides membership of `p` in the block. -/
theorem memProgram_run (β : Block m) (p : ℕ) : (memProgram m).run (β, p) = decide (p ∈ β.2) := by
  change decide (β.2.idxOf p < β.2.length) = _
  simp only [List.idxOf_lt_length_iff]

/-- The index of the first block containing a position. -/
def blockIdxProgram (m : ℕ) : Program (List (Block m) × ℕ) ℕ (prodBitEncoding (BL_pairWalkProgram m) NB) NB :=
  (firstIndexFramedList BoB).comp ((constant _ BoB true).fanout
    ((mapFramedList (memProgram m)).comp (attachRetainedToFramedList (BB m) NB)))

/-- The block index program finds the block containing `p`. -/
theorem blockIdxProgram_run (bl : List (Block m)) (p : ℕ) :
    (blockIdxProgram m).run (bl, p) = bl.findIdx fun β => decide (p ∈ β.2) := by
  change ((bl.map fun β => (β, p)).map (memProgram m).run).idxOf true = _
  rw [List.map_map]
  unfold List.idxOf
  rw [List.findIdx_map]
  congr 1
  funext β
  simp [memProgram_run]

/-- The block containing a position: whether there is one, and the block (a default otherwise). -/
def blockAtProgram (β₀ : Block m) : Program (List (Block m) × ℕ) (Bool × Block m)
    (prodBitEncoding (BL_pairWalkProgram m) NB) (prodBitEncoding BoB (BB m)) :=
  let idx := blockIdxProgram m
  let bl := projectFirst (BL_pairWalkProgram m) NB
  (lessThan.comp (idx.fanout ((lengthFramedList (BB m)).comp bl))).fanout
    ((selectFramedListGetD (BB m) β₀).comp (idx.fanout bl))

/-- The block lookup program finds the block containing a position. -/
theorem blockAtProgram_run (β₀ : Block m) (bl : List (Block m)) (p : ℕ) :
    (blockAtProgram β₀).run (bl, p) =
      (decide (bl.findIdx (fun β => decide (p ∈ β.2)) < bl.length),
        bl[bl.findIdx fun β => decide (p ∈ β.2)]?.getD β₀) := by
  change (decide ((blockIdxProgram m).run (bl, p) < bl.length),
    bl[(blockIdxProgram m).run (bl, p)]?.getD β₀) = _
  rw [blockIdxProgram_run]

/-- The block of `p`, from the block-at program. -/
theorem blockOf_eq_blockAt (β₀ : Block m) (bl : List (Block m)) (p : ℕ) :
    blockOf bl p = if ((blockAtProgram β₀).run (bl, p)).1 then some ((blockAtProgram β₀).run (bl, p)).2
      else none := by
  rw [blockAtProgram_run]
  unfold blockOf
  rw [List.find?_eq_getElem?_findIdx]
  by_cases h : bl.findIdx (fun β => decide (p ∈ β.2)) < bl.length
  · simp [h]
  · simp [h]

/-- The partner of a position in a block list. -/
def partnerProgram (β₀ : Block m) : Program (List (Block m) × ℕ) ℕ (prodBitEncoding (BL_pairWalkProgram m) NB) NB :=
  let at_ := blockAtProgram β₀
  let found := (projectFirst BoB (BB m)).comp at_
  let pos := (projectSecond (finBitEncoding m) NL).comp ((projectSecond BoB (BB m)).comp at_)
  let first := (selectFramedListGetD NB 0).comp ((constant _ NB 0).fanout pos)
  let second := (selectFramedListGetD NB 0).comp ((constant _ NB 1).fanout pos)
  let p := projectSecond (BL_pairWalkProgram m) NB
  let isFirst := equal.comp (first.fanout p)
  (selectByBool NB).comp (found.fanout
    (((selectByBool NB).comp (isFirst.fanout (second.fanout first))).fanout p))

/-- The partner program returns the partner of a position. -/
theorem partnerProgram_run (β₀ : Block m) (bl : List (Block m)) (p : ℕ) :
    (partnerProgram β₀).run (bl, p) = partner bl p := by
  have h := blockOf_eq_blockAt β₀ bl p
  change (if ((blockAtProgram β₀).run (bl, p)).1 then
    (if decide (((blockAtProgram β₀).run (bl, p)).2.2[0]?.getD 0 = p) then
      ((blockAtProgram β₀).run (bl, p)).2.2[1]?.getD 0 else
      ((blockAtProgram β₀).run (bl, p)).2.2[0]?.getD 0) else p) = _
  unfold partner
  rw [h]
  cases ((blockAtProgram β₀).run (bl, p)).1
  · rfl
  · simp [List.getD_eq_getElem?_getD]

/-- The partner table of a block list over a list of positions. -/
def partnerTableProgram (β₀ : Block m) :
    Program (List (Block m) × List ℕ) (List ℕ) (prodBitEncoding (BL_pairWalkProgram m) NL) NL :=
  (mapFramedList ((partnerProgram β₀).comp (swapProduct NB (BL_pairWalkProgram m)))).comp
    ((attachRetainedToFramedList NB (BL_pairWalkProgram m)).comp (swapProduct (BL_pairWalkProgram m) NL))

/-- The partner table program outputs the partner table. -/
theorem partnerTableProgram_run (β₀ : Block m) (bl : List (Block m)) (N : ℕ) :
    (partnerTableProgram β₀).run (bl, List.range N) = partnerTable bl N := by
  unfold partnerTableProgram partnerTable
  simp only [Program.comp_run, mapFramedList_run, attachRetainedToFramedList_run, swapProduct_run,
    List.map_map]
  apply List.map_congr_left
  intro p _
  simp only [Function.comp_apply, Program.comp_run, swapProduct_run]
  exact partnerProgram_run β₀ bl p

end Blocks

/-! ### Iterating the step -/

abbrev PairWalkProgram.TT := prodBitEncoding NL NL
abbrev ST_pairWalkProgram := prodBitEncoding TT NB

/-- One step of the iteration on the state (tables, position). -/
def stepClient : Program (((List ℕ × List ℕ) × ℕ) × ℕ) ((List ℕ × List ℕ) × ℕ)
    (prodBitEncoding ST_pairWalkProgram NB) ST_pairWalkProgram :=
  let st := projectFirst ST_pairWalkProgram NB
  let tables := (projectFirst TT NB).comp st
  let cur := (projectSecond TT NB).comp st
  let pA := (projectFirst NL NL).comp tables
  let pB := (projectSecond NL NL).comp tables
  let a := (selectFramedListGetD NB 0).comp (cur.fanout pA)
  tables.fanout ((selectFramedListGetD NB 0).comp (a.fanout pB))

/-- The step client advances the walk position. -/
theorem stepClient_run (s : (List ℕ × List ℕ) × ℕ) (e : ℕ) :
    stepClient.run (s, e) = (s.1, stepPos s.1.1 s.1.2 s.2) := rfl

/-- Running the step client iterates the step on the position. -/
theorem stateAfter_stepClient (s : (List ℕ × List ℕ) × ℕ) (l : List ℕ) :
    stateAfter stepClient.run s l = (s.1, (stepPos s.1.1 s.1.2)^[l.length] s.2) := by
  induction l generalizing s with
  | nil => rfl
  | cons e l ih =>
    change stateAfter stepClient.run (stepClient.run (s, e)) l = _
    rw [ih, stepClient_run]
    simp [Function.iterate_succ_apply]

/-- The size of a stepped position is bounded by the size of the second table. -/
theorem natSize_stepPos (pA pB : List ℕ) (c : ℕ) : NB.size (stepPos pA pB c) ≤ NL.size pB := by
  unfold stepPos
  rcases h : pB[pA[c]?.getD 0]? with _ | v
  · simp
  · simp only [Option.getD_some]
    exact bitEncoding_size_le_listBitEncoding_size_of_mem NB pB v (List.mem_of_getElem? h)

/-- The size of an iterated position is bounded uniformly. -/
theorem natSize_iterate (pA pB : List ℕ) (x : ℕ) : ∀ j,
    NB.size ((stepPos pA pB)^[j] x) ≤ NB.size x + NL.size pB
  | 0 => by simp
  | j + 1 => by
    rw [Function.iterate_succ_apply']
    exact (natSize_stepPos pA pB _).trans (by omega)

/-- **The iteration state stays within twice the input.** -/
theorem step_envelope :
    IntermediateStateSizeBound ST_pairWalkProgram NB stepClient.run (monomialMajorant 2 1) := by
  intro s entries consumed remaining _
  rw [stateAfter_stepClient]
  simp only [monomialMajorant_eval, pow_one, inputEncoding, prodBitEncoding_size]
  have := natSize_iterate s.1.1 s.1.2 s.2 consumed.length
  change 2 * (2 * NL.size s.1.1 + 1 + NL.size s.1.2) + 1 + NB.size _ ≤
    2 * ((2 * (2 * (2 * NL.size s.1.1 + 1 + NL.size s.1.2) + 1 + NB.size s.2) + 1 +
      (listBitEncoding NB).size entries) + 1)
  omega

/-- **The iterates of the step**, one per entry of the list. -/
def iterProgram : Program (((List ℕ × List ℕ) × ℕ) × List ℕ) ℕ
    (prodBitEncoding ST_pairWalkProgram (listBitEncoding NB)) NB :=
  (projectSecond TT NB).comp (threadedListFold ST_pairWalkProgram NB stepClient 2 1 step_envelope)

/-- The iteration program iterates the step as many times as the list is long. -/
theorem iterProgram_run (pA pB : List ℕ) (x : ℕ) (l : List ℕ) :
    iterProgram.run (((pA, pB), x), l) = iterPos pA pB x l.length := by
  change (foldWords stepClient.run (((pA, pB), x), l)).2 = _
  rw [foldWords_eq_stateAfter, stateAfter_stepClient]
  rfl

/-! ### The walks -/

/-- The context of the walks: the two tables and the list of positions. -/
abbrev WalkCtx := (List ℕ × List ℕ) × List ℕ

abbrev PairWalkProgram.CB := prodBitEncoding TT NL

/-- The entries of a list below a bound. -/
def belowProgram : Program (List ℕ × ℕ) (List ℕ) (prodBitEncoding NL NB) NL :=
  (mapFramedList (projectFirst NB NB)).comp
    ((filterFramedList lessThan).comp (attachRetainedToFramedList NB NB))

/-- The below program filters the entries below `j`. -/
theorem belowProgram_run (l : List ℕ) (j : ℕ) :
    belowProgram.run (l, j) = l.filter fun i => decide (i < j) := by
  unfold belowProgram
  rw [Program.comp_run, Program.comp_run, mapFramedList_run, filterFramedList_run,
    attachRetainedToFramedList_run]
  induction l with
  | nil => rfl
  | cons i l ih =>
    by_cases h : i < j <;> simp_all

/-- The `j`-th iterate of `x`, with `j` read as the number of positions below it. -/
def iterAtProgram : Program ((WalkCtx × ℕ) × ℕ) ℕ (prodBitEncoding (prodBitEncoding CB NB) NB) NB :=
  let ctx := (projectFirst CB NB).comp (projectFirst (prodBitEncoding CB NB) NB)
  let x := (projectSecond CB NB).comp (projectFirst (prodBitEncoding CB NB) NB)
  let j := projectSecond (prodBitEncoding CB NB) NB
  let tables := (projectFirst TT NL).comp ctx
  let R := (projectSecond TT NL).comp ctx
  iterProgram.comp ((tables.fanout x).fanout (belowProgram.comp (R.fanout j)))

/-- The iteration program at `j` iterates the step for the earlier entries. -/
theorem iterAtProgram_run (ctx : WalkCtx) (x j : ℕ) :
    iterAtProgram.run ((ctx, x), j) =
      iterPos ctx.1.1 ctx.1.2 x (ctx.2.filter fun i => decide (i < j)).length := by
  change iterProgram.run (((ctx.1.1, ctx.1.2), x), belowProgram.run (ctx.2, j)) = _
  rw [iterProgram_run, belowProgram_run]

/-- The entries of `range N` below `j ≤ N` number `j`. -/
theorem length_range_filter_lt {N j : ℕ} (h : j ≤ N) :
    ((List.range N).filter fun i => decide (i < j)).length = j := by
  rw [range_filter_lt h, List.length_range]

/-- The iterates `x ↦ π^{j+s} x` over the positions `j`. -/
def iterListProgram (s : ℕ) : Program (WalkCtx × ℕ) (List ℕ) (prodBitEncoding CB NB) NL :=
  let R := (projectSecond TT NL).comp (projectFirst CB NB)
  (mapFramedList (iterAtProgram.comp ((projectSecond NB (prodBitEncoding CB NB)).fanout
    (add.comp ((projectFirst NB (prodBitEncoding CB NB)).fanout
      (constant _ NB s)))))).comp
    ((attachRetainedToFramedList NB (prodBitEncoding CB NB)).comp
      (R.fanout (Program.identity (prodBitEncoding CB NB))))

/-- The iteration program lists the iterated walk positions. -/
theorem iterListProgram_run (s : ℕ) (pA pB : List ℕ) (N x : ℕ) :
    (iterListProgram s).run ((((pA, pB), List.range N)), x) =
      (List.range N).map fun j =>
        iterPos pA pB x (((List.range N).filter fun i => decide (i < j + s)).length) := by
  unfold iterListProgram
  simp only [Program.comp_run, Program.fanout_run, mapFramedList_run, attachRetainedToFramedList_run,
    projectSecond_run, projectFirst_run, Program.identity_run, List.map_map]
  apply List.map_congr_left
  intro j _
  simp only [Function.comp_apply, Program.comp_run, Program.fanout_run, projectSecond_run,
    projectFirst_run, constant_run, add_run]
  rw [iterAtProgram_run]

/-- The period of `x`: the first return among the iterates, plus one. -/
def periodProgram : Program (WalkCtx × ℕ) ℕ (prodBitEncoding CB NB) NB :=
  successor.comp ((firstIndexFramedList NB).comp
    ((projectSecond CB NB).fanout (iterListProgram 1)))

/-- The period program computes the period of a position. -/
theorem periodProgram_run (pA pB : List ℕ) (N x : ℕ) :
    periodProgram.run ((((pA, pB), List.range N)), x) = periodPos pA pB N x := by
  change ((iterListProgram 1).run ((((pA, pB), List.range N)), x)).idxOf x + 1 = _
  rw [iterListProgram_run]
  unfold periodPos
  congr 2
  apply List.map_congr_left
  intro j hj
  rw [length_range_filter_lt (by have := List.mem_range.mp hj; omega)]

/-- The pair `[y, pA[y]]`. -/
def pairStepProgram : Program (ℕ × List ℕ) (List ℕ) (prodBitEncoding NB NL) NL :=
  (appendSingletonFramedList NB).comp (((singletonFramedList NB).comp (projectFirst NB NL)).fanout
    (selectFramedListGetD NB 0))

/-- The pair step program lists a position and its partner. -/
theorem pairStepProgram_run (y : ℕ) (pA : List ℕ) : pairStepProgram.run (y, pA) = [y, pA[y]?.getD 0] := rfl

/-- **The walk from `x`.** -/
def walkProgram : Program (WalkCtx × ℕ) (List ℕ) (prodBitEncoding CB NB) NL :=
  let R := (projectSecond TT NL).comp (projectFirst CB NB)
  let pA := (projectFirst NL NL).comp ((projectFirst TT NL).comp (projectFirst CB NB))
  let js := belowProgram.comp (R.fanout periodProgram)
  let ys := (mapFramedList (iterAtProgram.comp ((projectSecond NB (prodBitEncoding CB NB)).fanout
      (projectFirst NB (prodBitEncoding CB NB))))).comp
    ((attachRetainedToFramedList NB (prodBitEncoding CB NB)).comp
      (js.fanout (Program.identity (prodBitEncoding CB NB))))
  (flattenFramedList NB).comp ((mapFramedList pairStepProgram).comp
    ((attachRetainedToFramedList NB NL).comp (ys.fanout pA)))

/-- The walk program computes the walk. -/
theorem walkProgram_run (pA pB : List ℕ) (N x : ℕ) :
    walkProgram.run ((((pA, pB), List.range N)), x) = walkPos pA pB N x := by
  unfold walkProgram walkPos
  simp only [Program.comp_run, Program.fanout_run, flattenFramedList_run, mapFramedList_run,
    attachRetainedToFramedList_run, projectSecond_run, projectFirst_run, Program.identity_run,
    List.map_map]
  rw [periodProgram_run, belowProgram_run, List.flatMap]
  congr 1
  rw [List.map_map]
  apply List.map_congr_left
  intro j hj
  simp only [Function.comp_apply, Program.comp_run, Program.fanout_run, projectSecond_run,
    projectFirst_run]
  rw [iterAtProgram_run, pairStepProgram_run]
  have hj' := List.mem_range.mp (List.mem_filter.mp hj).1
  simp only
  rw [length_range_filter_lt (by omega)]

/-- Whether `x` is the least point of its walk. -/
def isStartProgram : Program (WalkCtx × ℕ) Bool (prodBitEncoding CB NB) BoB :=
  allBoolFramedListProgram.comp ((mapFramedList ((ofFiniteDomain BoB BoB fun b => !b).comp lessThan)).comp
    ((attachRetainedToFramedList NB NB).comp (walkProgram.fanout (projectSecond CB NB))))

/-- The start program decides whether a position starts its cycle. -/
theorem isStartProgram_run (pA pB : List ℕ) (N x : ℕ) :
    isStartProgram.run ((((pA, pB), List.range N)), x) = isStartPos pA pB N x := by
  unfold isStartProgram isStartPos
  simp only [Program.comp_run, Program.fanout_run, allBoolFramedListProgram_run, mapFramedList_run,
    attachRetainedToFramedList_run, projectSecond_run, List.map_map]
  rw [walkProgram_run]
  generalize walkPos pA pB N x = w
  have key : ∀ (acc : Bool) (w : List ℕ), (w.map fun y =>
      ((ofFiniteDomain BoB BoB fun b => !b).comp lessThan).run (y, x)).foldl
        (fun a b => a && b) acc = (acc && w.all fun y => decide (x ≤ y)) := by
    intro acc w
    induction w generalizing acc with
    | nil => simp
    | cons y w ih =>
      rw [List.map_cons, List.foldl_cons, ih]
      simp only [Program.comp_run, lessThan_run, ofFiniteDomain_run, List.all_cons,
        Bool.and_assoc]
      congr 2
      by_cases h : y < x
      · simp [h]
      · simp [h]; omega
  exact key true w

/-- **The walks from the least points.** -/
def cyclesProgram : Program WalkCtx (List (List ℕ)) CB (listBitEncoding NL) :=
  let R := projectSecond TT NL
  (mapFramedList walkProgram).comp ((filterFramedList isStartProgram).comp
    ((mapFramedList (swapProduct NB CB)).comp
      ((attachRetainedToFramedList NB CB).comp (R.fanout (Program.identity CB)))))

/-- The cycles program outputs the alternating cycles. -/
theorem cyclesProgram_run (pA pB : List ℕ) (N : ℕ) :
    cyclesProgram.run (((pA, pB), List.range N)) = cyclesPos pA pB N := by
  unfold cyclesProgram cyclesPos
  rw [Program.comp_run, Program.comp_run, mapFramedList_run, filterFramedList_run, Program.comp_run,
    mapFramedList_run]
  change ((((List.range N).map fun x => (x, (((pA, pB), List.range N) : WalkCtx))).map
      fun e => (e.2, e.1)).filter isStartProgram.run).map walkProgram.run = _
  rw [List.map_map, List.filter_map, List.map_map]
  have hf : (isStartProgram.run ∘ ((fun e : ℕ × WalkCtx => (e.2, e.1)) ∘
      fun x => (x, (((pA, pB), List.range N) : WalkCtx)))) = isStartPos pA pB N := by
    funext x; exact isStartProgram_run pA pB N x
  rw [hf]
  apply List.map_congr_left
  intro x _
  exact walkProgram_run pA pB N x

end SymPlGH.Evaluation.Odd.Overlap
