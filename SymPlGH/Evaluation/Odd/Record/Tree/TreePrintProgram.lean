module

public import SymPlGH.Evaluation.Odd.Record.Tree.TreePrintOps
public import SymPlGH.Evaluation.Odd.Record.Tree.TreeSelectionProgram
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.FramedListSplitAt
public import SymPlGH.Complexity.Structured.FramedListCons
public import SymPlGH.Complexity.Structured.NaturalMultiplication

/-!
# The steps of the coded trees as programs

Theorem 15.20 (the two trees are printed in polynomial time).

The closed forms of `TreePrintOps` are structured programs over framed lists: the leaf indices of a
word (`leafIdxProgram`), the rewriting of leaf tokens by their indices (`leafWrapProgram`), the step
of a tree at one position (`substProgram`), the position of a letter and of a gap
(`letterPosProgram`, `afterLetterProgram`) and the canonical position types of a word
(`canonProgram`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

namespace TreePrint

open SymPlGH.Complexity SymPlGH.Complexity.Structured

local notation "NB" => natBitEncoding
local notation "NL" => listBitEncoding natBitEncoding
local notation "BB" => boolBitEncoding
local notation "NN" => prodBitEncoding natBitEncoding natBitEncoding

/-- Even numbers. -/
def evenB : Program ℕ Bool NB BB :=
  (selectByBool BB).comp (parity.fanout ((constant NB BB false).fanout (constant NB BB true)))

/-- Running `evenB` tests evenness. -/
@[simp] theorem evenB_run (t : ℕ) : evenB.run t = decide (t % 2 = 0) := by
  simp only [evenB, Program.comp_run, Program.fanout_run, parity_run, constant_run, selectByBool_run]
  rcases Nat.mod_two_eq_zero_or_one t with h | h <;> simp [h]

/-- The number of leaf tokens. -/
def countEvenProgram : Program (List ℕ) ℕ NL NB :=
  (lengthFramedList NB).comp (filterFramedList evenB)

/-- Running `countEvenProgram` counts the even tokens. -/
@[simp] theorem countEvenProgram_run (l : List ℕ) : countEvenProgram.run l = countEven l := by
  have he : evenB.run = fun t => decide (t % 2 = 0) := funext evenB_run
  simp [countEvenProgram, lengthFramedList_run, countEven, List.countP_eq_length_filter, he]

/-- **The leaf indices of a word.** -/
def leafIdxProgram : Program (List ℕ) (List ℕ) NL NL := by
  let pairs := (attachRetainedToFramedList NN NL).comp ((enumerateFramedList NB).fanout (Program.identity NL))
  let j : Program ((ℕ × ℕ) × List ℕ) ℕ (prodBitEncoding NN NL) NB :=
    (projectFirst NB NB).comp (projectFirst NN NL)
  let l : Program ((ℕ × ℕ) × List ℕ) (List ℕ) (prodBitEncoding NN NL) NL := projectSecond NN NL
  exact (mapFramedList (countEvenProgram.comp ((takeFramedList NB).comp (j.fanout l)))).comp pairs

/-- Running `leafIdxProgram` gives the leaf indices. -/
@[simp] theorem leafIdxProgram_run (l : List ℕ) : leafIdxProgram.run l = leafIdxFrom 0 l := by
  simp only [leafIdxProgram, Program.comp_run, Program.fanout_run, Program.identity_run,
    enumerateFramedList_run, attachRetainedToFramedList_run, mapFramedList_run, List.map_map]
  apply List.ext_getElem
  · simp [leafIdxFrom]
  · intro i h1 h2
    simp [leafIdxFrom]

/-- **Rewrite the leaf tokens by their indices**: the client gives at a leaf index and a context a
flag and the replacement. -/
def leafWrapProgram {Ctx : Type} {CE : BitEncoding Ctx}
    (G : Program (ℕ × Ctx) (Bool × List ℕ) (prodBitEncoding NB CE) (prodBitEncoding BB NL)) :
    Program (List ℕ × Ctx) (List ℕ) (prodBitEncoding NL CE) NL := by
  let I := prodBitEncoding NL CE
  let l : Program (List ℕ × Ctx) (List ℕ) I NL := projectFirst NL CE
  let c : Program (List ℕ × Ctx) Ctx I CE := projectSecond NL CE
  let zipped := (zipFramedListsWithDefault NB NB 0).comp (l.fanout (leafIdxProgram.comp l))
  let attached := (attachRetainedToFramedList NN CE).comp (zipped.fanout c)
  let J := prodBitEncoding NN CE
  let t : Program ((ℕ × ℕ) × Ctx) ℕ J NB := (projectFirst NB NB).comp (projectFirst NN CE)
  let i : Program ((ℕ × ℕ) × Ctx) ℕ J NB := (projectSecond NB NB).comp (projectFirst NN CE)
  let ctx : Program ((ℕ × ℕ) × Ctx) Ctx J CE := projectSecond NN CE
  let g := G.comp (i.fanout ctx)
  let cond := andBoolProgram.comp ((evenB.comp t).fanout ((projectFirst BB NL).comp g))
  let client := (selectByBool NL).comp (cond.fanout (((projectSecond BB NL).comp g).fanout
    ((singletonFramedList NB).comp t)))
  exact (flattenFramedList NB).comp ((mapFramedList client).comp attached)

/-- The rewriting given by a flag and a replacement. -/
def flagged (g : ℕ → Bool × List ℕ) : ℕ → Option (List ℕ) := fun i => if (g i).1 then some (g i).2 else none

/-- Running `leafWrapProgram` wraps the flagged leaves. -/
theorem leafWrapProgram_run {Ctx : Type} {CE : BitEncoding Ctx}
    (G : Program (ℕ × Ctx) (Bool × List ℕ) (prodBitEncoding NB CE) (prodBitEncoding BB NL))
    (l : List ℕ) (c : Ctx) :
    (leafWrapProgram G).run (l, c) = leafWrap (flagged fun i => G.run (i, c)) l := by
  simp only [leafWrapProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    leafIdxProgram_run, attachRetainedToFramedList_run, mapFramedList_run, List.map_map,
    flattenFramedList_run]
  rw [zipFramedListsWithDefault_eq_zip_of_length_eq _ _ _ _ _ (by simp [leafIdxFrom]),
    leafWrap_eq_flatten]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  simp only [Function.comp_apply, wrapTok, flagged]
  by_cases h1 : p.1 % 2 = 0 <;> by_cases h2 : (G.run (p.2, c)).1 <;>
    simp [h1, h2, singletonFramedList_run, selectByBool_run, andBoolProgram_run, evenB_run,
      Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run]

/-! ## Arithmetic of the node numbers -/

/-- `x ↦ a + b x` for fixed `a`, `b`. -/
def affine {I : Type} {IE : BitEncoding I} (a b : ℕ) (x : Program I ℕ IE NB) : Program I ℕ IE NB :=
  add.comp ((constant IE NB a).fanout (multiplication.comp ((constant IE NB b).fanout x)))

/-- Running `affine` computes `a + b x`. -/
@[simp] theorem affine_run {I : Type} {IE : BitEncoding I} (a b : ℕ) (x : Program I ℕ IE NB) (v : I) :
    (affine a b x).run v = a + b * x.run v := by
  simp [affine, add_run, multiplication_run]

/-- `(x, y) ↦ x + b y` for fixed `b`. -/
def plusMul {I : Type} {IE : BitEncoding I} (b : ℕ) (x y : Program I ℕ IE NB) : Program I ℕ IE NB :=
  add.comp (x.fanout (multiplication.comp ((constant IE NB b).fanout y)))

/-- Running `plusMul` computes `x + b y`. -/
@[simp] theorem plusMul_run {I : Type} {IE : BitEncoding I} (b : ℕ) (x y : Program I ℕ IE NB) (v : I) :
    (plusMul b x y).run v = x.run v + b * y.run v := by
  simp [plusMul, add_run, multiplication_run]

/-! ## The step at one position -/

local notation "SC" => prodBitEncoding natBitEncoding (prodBitEncoding natBitEncoding
  (prodBitEncoding natBitEncoding (prodBitEncoding (listBitEncoding natBitEncoding)
    (listBitEncoding natBitEncoding))))

/-- The context of a step: the twist label code, the position, the node, the new types and the
position types. -/
abbrev SCtx := ℕ × (ℕ × (ℕ × (List ℕ × List ℕ)))

variable (nL : ℕ)

/-- The twist number `6 + 8 (o + (nL + 1) h)`. -/
def twistNum (h o : ℕ) : ℕ := 6 + 8 * (o + (nL + 1) * h)

/-- The flagged replacement of the step at one position. -/
def substFlag (c : SCtx) (i : ℕ) : Bool × List ℕ :=
  if i = c.2.1 then (true, (2 * c.2.2.1 + 1) :: c.2.2.2.1.map (2 * ·))
  else if i < c.2.1 ∧ i < c.2.2.2.2.length then
    (true, [2 * twistNum nL c.1 (c.2.2.2.2.getD i 0) + 1, 2 * c.2.2.2.2.getD i 0])
  else (false, [])

/-- The flags of the substitution flag are the substitution at the context. -/
theorem flagged_substFlag (c : SCtx) :
    flagged (substFlag nL c) = substAt (twistNum nL c.1) c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2 := by
  funext i
  simp only [flagged, substFlag, substAt]
  split_ifs <;> simp_all

/-- **The flagged replacement as a program.** -/
def substFlagProgram : Program (ℕ × SCtx) (Bool × List ℕ) (prodBitEncoding NB SC) (prodBitEncoding BB NL) := by
  let I := prodBitEncoding NB SC
  let i : Program (ℕ × SCtx) ℕ I NB := projectFirst NB SC
  let c : Program (ℕ × SCtx) SCtx I SC := projectSecond NB SC
  let h := (projectFirst NB _).comp c
  let p := (projectFirst NB _).comp ((projectSecond NB _).comp c)
  let ν := (projectFirst NB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp c))
  let N := (projectFirst NL NL).comp ((projectSecond NB _).comp ((projectSecond NB _).comp
    ((projectSecond NB _).comp c)))
  let ts := (projectSecond NL NL).comp ((projectSecond NB _).comp ((projectSecond NB _).comp
    ((projectSecond NB _).comp c)))
  let o := (selectFramedListGetD NB 0).comp (i.fanout ts)
  let atP := equal.comp (i.fanout p)
  let before := andBoolProgram.comp ((lessThan.comp (i.fanout p)).fanout
    (lessThan.comp (i.fanout ((lengthFramedList NB).comp ts))))
  let nodeList := (consFramedList NB).comp ((twoMulAddOne.comp ν).fanout
    ((mapFramedList (multiplication.comp ((constant NB NB 2).fanout (Program.identity NB)))).comp N))
  let tw := affine 6 8 (plusMul (nL + 1) o h)
  let twList := listFixedPrograms I NB [twoMulAddOne.comp tw,
    multiplication.comp ((constant I NB 2).fanout o)]
  let sel := selectByBool (prodBitEncoding BB NL)
  exact sel.comp (atP.fanout (((constant I BB true).fanout nodeList).fanout
    (sel.comp (before.fanout (((constant I BB true).fanout twList).fanout
      ((constant I BB false).fanout (constant I NL [])))))))

/-- Running `substFlagProgram` computes the substitution flag. -/
theorem substFlagProgram_run (i : ℕ) (c : SCtx) :
    (substFlagProgram nL).run (i, c) = substFlag nL c i := by
  obtain ⟨h, p, ν, N, ts⟩ := c
  have hm : (multiplication.comp ((constant NB NB 2).fanout (Program.identity NB))).run = fun x => 2 * x := by
    funext x
    simp [multiplication_run, Program.identity_run]
  simp only [substFlagProgram, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, selectFramedListGetD_run, equal_run, lessThan_run, lengthFramedList_run,
    andBoolProgram_run, consFramedList_run, twoMulAddOne_run, mapFramedList_run, multiplication_run,
    constant_run, affine_run, plusMul_run, listFixedPrograms_run, List.map_cons,
    List.map_nil, selectByBool_run, substFlag, twistNum, Bool.and_eq_true, decide_eq_true_eq, hm]
  simp [List.getD_eq_getElem?_getD]

/-- **The step of a coded tree at one position.** -/
def substProgram : Program (SCtx × List ℕ) (List ℕ × List ℕ) (prodBitEncoding SC NL)
    (prodBitEncoding NL NL) := by
  let I := prodBitEncoding SC NL
  let c : Program (SCtx × List ℕ) SCtx I SC := projectFirst SC NL
  let l : Program (SCtx × List ℕ) (List ℕ) I NL := projectSecond SC NL
  let p := (projectFirst NB _).comp ((projectSecond NB _).comp c)
  let N := (projectFirst NL NL).comp ((projectSecond NB _).comp ((projectSecond NB _).comp
    ((projectSecond NB _).comp c)))
  let ts := (projectSecond NL NL).comp ((projectSecond NB _).comp ((projectSecond NB _).comp
    ((projectSecond NB _).comp c)))
  let tree := (leafWrapProgram (substFlagProgram nL)).comp (l.fanout c)
  let types := (appendFramedList NB).comp (((appendFramedList NB).comp (((takeFramedList NB).comp
    (p.fanout ts)).fanout N)).fanout ((dropVariableFramedList NB).comp ((successor.comp p).fanout ts)))
  exact tree.fanout types

/-- Running `substProgram` computes the numeric substitution. -/
theorem substProgram_run (h p ν : ℕ) (N ts l : List ℕ) :
    (substProgram nL).run ((h, (p, (ν, (N, ts)))), l) = substFTN (twistNum nL h) p ν N (l, ts) := by
  simp only [substProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    leafWrapProgram_run, appendFramedList_run, takeFramedList_run, dropVariableFramedList_run,
    successor_run]
  refine Prod.ext ?_ ?_
  · rw [substFTN_fst]
    dsimp only
    congr 1
    funext i
    rw [← flagged_substFlag nL (h, (p, (ν, (N, ts))))]
    simp [flagged, substFlagProgram_run]
  · simp [substFTN]

/-! ## Positions of letters and gaps, canonical types -/

/-- **The position of the letter `n`.** -/
def letterPosProgram : Program (ℕ × List ℕ) ℕ (prodBitEncoding NB NL) NB := by
  let I := prodBitEncoding NB NL
  let n : Program (ℕ × List ℕ) ℕ I NB := projectFirst NB NL
  let ts : Program (ℕ × List ℕ) (List ℕ) I NL := projectSecond NB NL
  let nz : Program (ℕ × ℕ) Bool NN BB := lessThan.comp ((constant NN NB 0).fanout (projectSecond NB NB))
  let idx := (mapFramedList (projectFirst NB NB)).comp ((filterFramedList nz).comp
    ((enumerateFramedList NB).comp ts))
  exact (selectByBool NB).comp ((lessThan.comp (n.fanout ((lengthFramedList NB).comp idx))).fanout
    (((selectFramedListGetD NB 0).comp (n.fanout idx)).fanout ((lengthFramedList NB).comp ts)))

/-- The letter indices are the positions of the nonzero codes. -/
theorem letterIdx_eq (ts : List ℕ) :
    letterIdx ts = ((ts.mapIdx fun j t => (j, t)).filter fun p => decide (0 < p.2)).map Prod.fst := by
  unfold letterIdx
  have : ts.mapIdx (fun j t => (j, t)) = (ts.zipIdx).map Prod.swap := by
    apply List.ext_getElem <;> simp
  rw [this, List.filter_map, List.map_map]
  congr 2
  funext p
  simp [Nat.pos_iff_ne_zero]

/-- Running `letterPosProgram` computes the numeric letter position. -/
theorem letterPosProgram_run (n : ℕ) (ts : List ℕ) : letterPosProgram.run (n, ts) = letterPosN n ts := by
  have hnz : (lessThan.comp ((constant (prodBitEncoding NB NB) NB 0).fanout (projectSecond NB NB))).run =
      fun p : ℕ × ℕ => decide (0 < p.2) := by
    funext p
    simp [lessThan_run, constant_run]
  have hfst : (projectFirst NB NB).run = (Prod.fst : ℕ × ℕ → ℕ) := by
    funext p
    simp
  simp only [letterPosProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    lessThan_run, enumerateFramedList_run, filterFramedList_run, mapFramedList_run,
    lengthFramedList_run, selectFramedListGetD_run, selectByBool_run, hnz, hfst]
  rw [letterPosN_eq, letterIdx_eq]
  split_ifs with h
  · simp only [decide_eq_true_eq] at h
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
    rfl
  · simp only [decide_eq_true_eq, not_lt] at h
    rw [List.getD_eq_default _ _ h]

/-- **The position of the gap after `n` letters.** -/
def afterLetterProgram : Program (ℕ × List ℕ) ℕ (prodBitEncoding NB NL) NB := by
  let I := prodBitEncoding NB NL
  let n : Program (ℕ × List ℕ) ℕ I NB := projectFirst NB NL
  let ts : Program (ℕ × List ℕ) (List ℕ) I NL := projectSecond NB NL
  exact (selectByBool NB).comp ((equal.comp (n.fanout (constant I NB 0))).fanout ((constant I NB 0).fanout
    (successor.comp (letterPosProgram.comp ((subtract.comp (n.fanout (constant I NB 1))).fanout ts)))))

/-- Running `afterLetterProgram` computes the numeric position after a letter. -/
theorem afterLetterProgram_run (n : ℕ) (ts : List ℕ) :
    afterLetterProgram.run (n, ts) = afterLetterN n ts := by
  simp only [afterLetterProgram, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, constant_run, equal_run, subtract_run, letterPosProgram_run, successor_run,
    selectByBool_run]
  cases n <;> simp [afterLetterN]

/-- **The canonical position types of a word.** -/
def canonProgram : Program (List ℕ) (List ℕ) NL NL :=
  (consFramedList NB).comp ((constant NL NB 0).fanout ((flattenFramedList NB).comp
    (mapFramedList (listFixedPrograms NB NB [successor, constant NB NB 0]))))

/-- Running `canonProgram` computes the numeric canonical list. -/
@[simp] theorem canonProgram_run (V : List ℕ) : canonProgram.run V = canonN V := by
  have hc : (listFixedPrograms NB NB [successor, constant NB NB 0]).run = fun a => [a + 1, 0] := by
    funext a
    simp [listFixedPrograms_run, successor_run, constant_run]
  simp [canonProgram, canonN, flattenFramedList_run, mapFramedList_run, hc, List.flatMap]

end TreePrint

end SymPlGH.Evaluation.Odd.Record
