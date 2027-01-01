module

public import SymPlGH.Evaluation.Odd.Overlap.Programs.WitnessStart
public import SymPlGH.Evaluation.Odd.Overlap.Programs.TestLabels
public import SymPlGH.Complexity.Structured.FramedListSplitAt
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.NaturalMultiplication
public import SymPlGH.Complexity.Structured.NaturalDivision

/-!
# The test overlaps of the support witness as programs

Lemmas 12.7 and 12.8 and Theorem 15.22.

The norm and kernel test pairs (`Tests.normRaw`, `Tests.kernRaw`) are list programs: the test word
is cut from the word and concatenated (`normWordProgram`, `kernWordProgram`), and every block is
placed by an arithmetic program for its positions (`placeNProgram`, `placeKProgram`) and relabelled
to its twisted spinor by a fixed table (`tKeyProgram`). The labels of the test words
(`Tests.normLabels`, `Tests.kernLabels`) are read from the input labels at the original positions
(`origNProgram`, `origKProgram`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace WitnessProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured Resolved Tests Twist
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ### Arithmetic on a fixed input -/

section Arith

variable {α β : Type} {e : BitEncoding α}

/-- The sum of two natural programs. -/
def addP (f g : Program α ℕ e natBitEncoding) : Program α ℕ e natBitEncoding := add.comp (f.fanout g)

/-- The truncated difference of two natural programs. -/
def subP (f g : Program α ℕ e natBitEncoding) : Program α ℕ e natBitEncoding := subtract.comp (f.fanout g)

/-- The product of two natural programs. -/
def mulP (f g : Program α ℕ e natBitEncoding) : Program α ℕ e natBitEncoding :=
  multiplication.comp (f.fanout g)

/-- The quotient of two natural programs. -/
def divProgram (f g : Program α ℕ e natBitEncoding) : Program α ℕ e natBitEncoding :=
  (projectFirst natBitEncoding natBitEncoding).comp (naturalDivMod.comp (f.fanout g))

/-- The remainder of two natural programs. -/
def modP (f g : Program α ℕ e natBitEncoding) : Program α ℕ e natBitEncoding :=
  (projectSecond natBitEncoding natBitEncoding).comp (naturalDivMod.comp (f.fanout g))

/-- The comparison `f < g`. -/
def ltP (f g : Program α ℕ e natBitEncoding) : Program α Bool e boolBitEncoding := lessThan.comp (f.fanout g)

/-- The comparison `f = g`. -/
def eqP (f g : Program α ℕ e natBitEncoding) : Program α Bool e boolBitEncoding := equal.comp (f.fanout g)

/-- The disjunction of two Boolean programs. -/
def orP (f g : Program α Bool e boolBitEncoding) : Program α Bool e boolBitEncoding :=
  orBoolProgram.comp (f.fanout g)

/-- The branch on a Boolean program. -/
def iteProgram {eb : BitEncoding β} (c : Program α Bool e boolBitEncoding) (f g : Program α β e eb) :
    Program α β e eb :=
  (selectByBool eb).comp (c.fanout (f.fanout g))

/-- A natural constant. -/
def cst (e : BitEncoding α) (c : ℕ) : Program α ℕ e natBitEncoding := constant e natBitEncoding c

/-- The sum program adds the outputs. -/
@[simp] theorem addP_run (f g : Program α ℕ e natBitEncoding) (x : α) :
    (addP f g).run x = f.run x + g.run x := by simp [addP]
/-- The difference program subtracts the outputs. -/
@[simp] theorem subP_run (f g : Program α ℕ e natBitEncoding) (x : α) :
    (subP f g).run x = f.run x - g.run x := by simp [subP]
/-- The product program multiplies the outputs. -/
@[simp] theorem mulP_run (f g : Program α ℕ e natBitEncoding) (x : α) :
    (mulP f g).run x = f.run x * g.run x := rfl
/-- The division program divides. -/
@[simp] theorem divProgram_run (f g : Program α ℕ e natBitEncoding) (x : α) :
    (divProgram f g).run x = f.run x / g.run x := rfl
/-- The remainder program takes the remainder. -/
@[simp] theorem modProgram_run (f g : Program α ℕ e natBitEncoding) (x : α) :
    (modP f g).run x = f.run x % g.run x := rfl
/-- The comparison program decides `<`. -/
@[simp] theorem ltP_run (f g : Program α ℕ e natBitEncoding) (x : α) :
    (ltP f g).run x = decide (f.run x < g.run x) := rfl
/-- The equality program decides equality. -/
@[simp] theorem eqP_run (f g : Program α ℕ e natBitEncoding) (x : α) :
    (eqP f g).run x = decide (f.run x = g.run x) := rfl
/-- The disjunction program takes the disjunction. -/
@[simp] theorem orP_run (f g : Program α Bool e boolBitEncoding) (x : α) :
    (orP f g).run x = (f.run x || g.run x) := by simp [orP]
/-- The conditional program chooses by the condition. -/
@[simp] theorem iteProgram_run {eb : BitEncoding β} (c : Program α Bool e boolBitEncoding) (f g : Program α β e eb)
    (x : α) : (iteProgram c f g).run x = if c.run x then f.run x else g.run x := rfl
/-- The constant program outputs the constant. -/
@[simp] theorem cst_run (c : ℕ) (x : α) : (cst e c).run x = c := rfl

end Arith

/-! ### Positions in the test words -/

abbrev WitnessRaw.NB := natBitEncoding
open WitnessRaw
abbrev P2 := prodBitEncoding natBitEncoding natBitEncoding
abbrev QB := prodBitEncoding natBitEncoding (prodBitEncoding natBitEncoding natBitEncoding)

/-- The position `p`. -/
def pP : Program (ℕ × (ℕ × ℕ)) ℕ QB NB := projectFirst NB P2
/-- The cut `j`. -/
def jProgram : Program (ℕ × (ℕ × ℕ)) ℕ QB NB := (projectFirst NB NB).comp (projectSecond NB P2)
/-- The length `n`. -/
def nP : Program (ℕ × (ℕ × ℕ)) ℕ QB NB := (projectSecond NB NB).comp (projectSecond NB P2)

/-- The program projects to the position. -/
@[simp] theorem pProgram_run (q : ℕ × (ℕ × ℕ)) : pP.run q = q.1 := rfl
/-- The program projects to the step. -/
@[simp] theorem jProgram_run (q : ℕ × (ℕ × ℕ)) : jProgram.run q = q.2.1 := rfl
/-- The projection program outputs the last component. -/
@[simp] theorem nP_run (q : ℕ × (ℕ × ℕ)) : nP.run q = q.2.2 := rfl

/-- **`placeN`** as a program on `(p, (j, n))`. -/
def placeNProgram (cA cB : ℕ) : Program (ℕ × (ℕ × ℕ)) ℕ QB NB :=
  iteProgram (ltP pP jProgram) (addP (mulP (cst QB cA) jProgram) pP)
    (addP (addP (mulP (cst QB 2) jProgram) (mulP (cst QB cB) (subP nP jProgram))) (subP pP jProgram))

/-- The norm placement program places positions. -/
theorem placeNProgram_run (cA cB : ℕ) (q : ℕ × (ℕ × ℕ)) :
    (placeNProgram cA cB).run q = placeN q.2.1 q.2.2 cA cB q.1 := by
  by_cases h : q.1 < q.2.1 <;> simp [placeNProgram, placeN, h]

/-- **`placeK`** as a program on `(p, (j, n))`. -/
def placeKProgram (cA cJ cC : ℕ) : Program (ℕ × (ℕ × ℕ)) ℕ QB NB :=
  iteProgram (ltP pP jProgram) (addP (mulP (cst QB cA) jProgram) pP)
    (iteProgram (eqP pP jProgram) (addP (mulP (cst QB 4) jProgram) (cst QB cJ))
      (addP (addP (addP (mulP (cst QB 4) jProgram) (cst QB 4)) (mulP (cst QB cC) (subP (subP nP jProgram) (cst QB 1))))
        (subP (subP pP jProgram) (cst QB 1))))

/-- The kernel placement program places positions. -/
theorem placeKProgram_run (cA cJ cC : ℕ) (q : ℕ × (ℕ × ℕ)) :
    (placeKProgram cA cJ cC).run q = placeK q.2.1 q.2.2 cA cJ cC q.1 := by
  by_cases h1 : q.1 < q.2.1
  · simp [placeKProgram, placeK, h1]
  · by_cases h2 : q.1 = q.2.1 <;> simp [placeKProgram, placeK, h1, h2]

/-- The twist `p < j`. -/
def twLt : Program (ℕ × (ℕ × ℕ)) Bool QB boolBitEncoding := ltP pP jProgram
/-- The twist `p ≤ j`. -/
def twLe : Program (ℕ × (ℕ × ℕ)) Bool QB boolBitEncoding := ltP pP (addP jProgram (cst QB 1))
/-- The twist `p = j`. -/
def twEq : Program (ℕ × (ℕ × ℕ)) Bool QB boolBitEncoding := eqP pP jProgram
/-- No twist. -/
def twNo : Program (ℕ × (ℕ × ℕ)) Bool QB boolBitEncoding := constant QB boolBitEncoding false

/-- The twist program tests `p < j`. -/
theorem twLt_run (q : ℕ × (ℕ × ℕ)) : twLt.run q = decide (q.1 < q.2.1) := rfl
/-- The twist program tests `p ≤ j`. -/
theorem twLe_run (q : ℕ × (ℕ × ℕ)) : twLe.run q = decide (q.1 ≤ q.2.1) := by
  simp [twLe]
/-- The twist program tests `p = j`. -/
theorem twEq_run (q : ℕ × (ℕ × ℕ)) : twEq.run q = decide (q.1 = q.2.1) := rfl
/-- The twist program never twists. -/
theorem twNo_run (q : ℕ × (ℕ × ℕ)) : twNo.run q = false := rfl

/-! ### Placing the blocks -/

section Place

variable {L : ExactFieldPresentation} {S : SiteAlphabet} (spinors : SpinorList L S)

/-- The twisted spinor of a spinor and the twist bits on its slots. -/
def tKey (p : Fin spinors.size × List Bool) : Fin (twistSpinors spinors).size :=
  if h : p.2.length = (spinors.sites p.1).length then
    tIdx spinors p.1 fun j => p.2[j.val]'(lt_of_lt_of_eq j.2 h.symm)
  else tIdx spinors p.1 fun _ => false

/-- The fixed table of spinors with their twist bits. -/
def tKeys : List (Fin spinors.size × List Bool) :=
  (Finset.univ : Finset (TIndex spinors)).toList.map fun p => (p.1, List.ofFn p.2)

/-- The lookup of a twisted spinor. -/
def tKeyProgram :
    Program (Fin spinors.size × List Bool) (Fin (twistSpinors spinors).size)
      (prodBitEncoding (finBitEncoding spinors.size) (listBitEncoding boolBitEncoding))
      (finBitEncoding (twistSpinors spinors).size) :=
  if h : 0 < spinors.size then
    fixedFiniteValueTableProgram _ _ (tKeys spinors) (tKey spinors) (tKey spinors (⟨0, h⟩, []))
  else
    (ofFiniteDomain (finBitEncoding spinors.size) (finBitEncoding (twistSpinors spinors).size)
      (fun k => absurd k.2 (by omega))).comp
      (projectFirst (finBitEncoding spinors.size) (listBitEncoding boolBitEncoding))

/-- The twist key program outputs the twist key. -/
theorem tKeyProgram_run (k : Fin spinors.size) (bs : List Bool) (h : bs.length = (spinors.sites k).length) :
    (tKeyProgram spinors).run (k, bs) = tKey spinors (k, bs) := by
  unfold tKeyProgram
  split_ifs with hs
  · apply fixedFiniteValueTableProgram_mem
    unfold tKeys
    rw [List.mem_map]
    refine ⟨⟨k, fun j => bs[j.val]'(lt_of_lt_of_eq j.2 h.symm)⟩, Finset.mem_toList.mpr (Finset.mem_univ _), ?_⟩
    simp only [Prod.mk.injEq, true_and]
    apply List.ext_getElem
    · simp [h]
    · intro i h1 h2
      simp
  · exact absurd k.2 (by omega)

abbrev WitnessRaw.BB (n : ℕ) := Doubling.blockBits n

/-- The positions of a block with the cut and the length attached. -/
def posAttach :
    Program (Block spinors.size × (ℕ × ℕ)) (List (ℕ × (ℕ × ℕ))) (prodBitEncoding (BB spinors.size) P2)
      (listBitEncoding QB) :=
  (attachRetainedToFramedList NB P2).comp
    (((projectSecond (finBitEncoding spinors.size) (listBitEncoding NB)).comp
      (projectFirst (BB spinors.size) P2)).fanout (projectSecond (BB spinors.size) P2))

/-- **One block placed** by a position program and a twist program. -/
def placeOne (pos : Program (ℕ × (ℕ × ℕ)) ℕ QB NB) (tw : Program (ℕ × (ℕ × ℕ)) Bool QB boolBitEncoding) :
    Program (Block spinors.size × (ℕ × ℕ)) (Block (twistSpinors spinors).size)
      (prodBitEncoding (BB spinors.size) P2) (BB (twistSpinors spinors).size) :=
  let kOf := (projectFirst (finBitEncoding spinors.size) (listBitEncoding NB)).comp
    (projectFirst (BB spinors.size) P2)
  let bits := (mapFramedList tw).comp (posAttach spinors)
  ((tKeyProgram spinors).comp (kOf.fanout bits)).fanout ((mapFramedList pos).comp (posAttach spinors))

/-- The program places one block. -/
theorem placeOne_run (pos : Program (ℕ × (ℕ × ℕ)) ℕ QB NB) (tw : Program (ℕ × (ℕ × ℕ)) Bool QB boolBitEncoding)
    (β : Block spinors.size) (jn : ℕ × ℕ) (h : β.2.length = (spinors.sites β.1).length) :
    (placeOne spinors pos tw).run (β, jn) =
      placeBlock spinors (fun p => tw.run (p, jn)) (fun p => pos.run (p, jn)) β := by
  have e : (placeOne spinors pos tw).run (β, jn) =
      ((tKeyProgram spinors).run (β.1, (β.2.map fun p => (p, jn)).map tw.run),
        (β.2.map fun p => (p, jn)).map pos.run) := rfl
  rw [e, tKeyProgram_run spinors _ _ (by simpa using h)]
  unfold placeBlock tKey
  simp only [List.map_map, List.length_map, h, ↓reduceDIte, Function.comp_def, Prod.mk.injEq, and_true]
  congr 1
  funext j
  have hj : j.val < β.2.length := lt_of_lt_of_eq j.2 h.symm
  simp [List.getElem?_eq_getElem hj]

/-- **A block list placed** by a position program and a twist program. -/
def placeList (pos : Program (ℕ × (ℕ × ℕ)) ℕ QB NB) (tw : Program (ℕ × (ℕ × ℕ)) Bool QB boolBitEncoding) :
    Program (List (Block spinors.size) × (ℕ × ℕ)) (List (Block (twistSpinors spinors).size))
      (prodBitEncoding (listBitEncoding (BB spinors.size)) P2) (listBitEncoding (BB (twistSpinors spinors).size)) :=
  (mapFramedList (placeOne spinors pos tw)).comp (attachRetainedToFramedList (BB spinors.size) P2)

/-- The program places a list of blocks. -/
theorem placeList_run (pos : Program (ℕ × (ℕ × ℕ)) ℕ QB NB) (tw : Program (ℕ × (ℕ × ℕ)) Bool QB boolBitEncoding)
    (bl : List (Block spinors.size)) (jn : ℕ × ℕ)
    (h : ∀ β ∈ bl, β.2.length = (spinors.sites β.1).length) :
    (placeList spinors pos tw).run (bl, jn) =
      bl.map (placeBlock spinors (fun p => tw.run (p, jn)) (fun p => pos.run (p, jn))) := by
  have e : (placeList spinors pos tw).run (bl, jn) = (bl.map fun β => (β, jn)).map (placeOne spinors pos tw).run :=
    rfl
  rw [e, List.map_map]
  exact List.map_congr_left fun β hβ => placeOne_run spinors pos tw β jn (h β hβ)

end Place

/-! ### The test pairs -/

section Pairs

variable {L : ExactFieldPresentation} {S : SiteAlphabet} (spinors : SpinorList L S)

abbrev BB' (n : ℕ) := Doubling.blockBits n
abbrev BL_witnessRaw (n : ℕ) := listBitEncoding (Doubling.blockBits n)
abbrev WitnessRaw.WB (S : SiteAlphabet) := listBitEncoding (finBitEncoding S.types)
abbrev RJ (S : SiteAlphabet) (n : ℕ) := prodBitEncoding (rawProductPairBits S n) NB

/-- The raw pair of a pair with a cut. -/
def rawOf : Program (RawProductPair S spinors.size × ℕ) (RawProductPair S spinors.size) (RJ S spinors.size)
    (rawProductPairBits S spinors.size) := projectFirst _ _

/-- The cut of a pair with a cut. -/
def cutOf : Program (RawProductPair S spinors.size × ℕ) ℕ (RJ S spinors.size) NB := projectSecond _ _

/-- The cut and the length of the word. -/
def cutLen : Program (RawProductPair S spinors.size × ℕ) (ℕ × ℕ) (RJ S spinors.size) P2 :=
  (cutOf spinors).fanout ((lengthFramedList (finBitEncoding S.types)).comp ((wordOf spinors.size).comp (rawOf spinors)))

/-- A block list of the pair, placed. -/
def placed (ket : Bool) (pos : Program (ℕ × (ℕ × ℕ)) ℕ QB NB) (tw : Program (ℕ × (ℕ × ℕ)) Bool QB boolBitEncoding) :
    Program (RawProductPair S spinors.size × ℕ) (List (Block (twistSpinors spinors).size)) (RJ S spinors.size)
      (BL_witnessRaw (twistSpinors spinors).size) :=
  (placeList spinors pos tw).comp
    ((if ket then (ketOf spinors.size).comp (rawOf spinors) else (braOf spinors.size).comp (rawOf spinors)).fanout
      (cutLen spinors))

/-- The program places the ket or bra blocks. -/
theorem placed_run (ket : Bool) (pos : Program (ℕ × (ℕ × ℕ)) ℕ QB NB)
    (tw : Program (ℕ × (ℕ × ℕ)) Bool QB boolBitEncoding) (raw : RawProductPair S spinors.size) (j : ℕ)
    (h : ∀ β ∈ (if ket then raw.2.1 else raw.2.2), β.2.length = (spinors.sites β.1).length) :
    (placed spinors ket pos tw).run (raw, j) =
      (if ket then raw.2.1 else raw.2.2).map
        (placeBlock spinors (fun p => tw.run (p, (j, raw.1.length))) (fun p => pos.run (p, (j, raw.1.length)))) := by
  have e : (placed spinors ket pos tw).run (raw, j) =
      (placeList spinors pos tw).run ((if ket then raw.2.1 else raw.2.2), (j, raw.1.length)) := by
    cases ket <;> rfl
  rw [e, placeList_run spinors pos tw _ _ h]

/-- The program places the ket blocks. -/
theorem placed_true_run (pos : Program (ℕ × (ℕ × ℕ)) ℕ QB NB)
    (tw : Program (ℕ × (ℕ × ℕ)) Bool QB boolBitEncoding) (raw : RawProductPair S spinors.size) (j : ℕ)
    (h : ∀ β ∈ raw.2.1, β.2.length = (spinors.sites β.1).length) :
    (placed spinors true pos tw).run (raw, j) =
      raw.2.1.map (placeBlock spinors (fun p => tw.run (p, (j, raw.1.length))) (fun p => pos.run (p, (j, raw.1.length)))) :=
  placed_run spinors true pos tw raw j h

/-- The program places the bra blocks. -/
theorem placed_false_run (pos : Program (ℕ × (ℕ × ℕ)) ℕ QB NB)
    (tw : Program (ℕ × (ℕ × ℕ)) Bool QB boolBitEncoding) (raw : RawProductPair S spinors.size) (j : ℕ)
    (h : ∀ β ∈ raw.2.2, β.2.length = (spinors.sites β.1).length) :
    (placed spinors false pos tw).run (raw, j) =
      raw.2.2.map (placeBlock spinors (fun p => tw.run (p, (j, raw.1.length))) (fun p => pos.run (p, (j, raw.1.length)))) :=
  placed_run spinors false pos tw raw j h

/-- The word cut at `j`: the first `j` letters. -/
def takeW (k : ℕ) : Program (RawProductPair S spinors.size × ℕ) (List (Fin S.types)) (RJ S spinors.size) (WB S) :=
  (takeFramedList (finBitEncoding S.types)).comp
    ((addP (cutOf spinors) (cst _ k)).fanout ((wordOf spinors.size).comp (rawOf spinors)))

/-- The word from `j + k` on. -/
def dropW (k : ℕ) : Program (RawProductPair S spinors.size × ℕ) (List (Fin S.types)) (RJ S spinors.size) (WB S) :=
  (dropVariableFramedList (finBitEncoding S.types)).comp
    ((addP (cutOf spinors) (cst _ k)).fanout ((wordOf spinors.size).comp (rawOf spinors)))

/-- The letter at `j`, as a list of length at most one. -/
def atW : Program (RawProductPair S spinors.size × ℕ) (List (Fin S.types)) (RJ S spinors.size) (WB S) :=
  (takeFramedList (finBitEncoding S.types)).comp ((cst _ 1).fanout (dropW spinors 0))

/-- The program takes the first `j + k` letters. -/
theorem takeW_run (k : ℕ) (raw : RawProductPair S spinors.size) (j : ℕ) :
    (takeW spinors k).run (raw, j) = raw.1.take (j + k) := by
  simp [takeW, cutOf, rawOf, wordOf]
  rfl
/-- The program drops the first `j + k` letters. -/
theorem dropW_run (k : ℕ) (raw : RawProductPair S spinors.size) (j : ℕ) :
    (dropW spinors k).run (raw, j) = raw.1.drop (j + k) := by
  simp [dropW, cutOf, rawOf, wordOf]
  rfl
/-- The program returns the prefix of length at most one of the word after dropping `j` letters:
    the one-letter list of the letter at `j`, or `[]` past the end. -/
theorem atW_run (raw : RawProductPair S spinors.size) (j : ℕ) :
    (atW spinors).run (raw, j) = (raw.1.drop j).take 1 := by
  simp [atW, dropW_run]

/-- Concatenation of two word programs. -/
def appW (f g : Program (RawProductPair S spinors.size × ℕ) (List (Fin S.types)) (RJ S spinors.size) (WB S)) :
    Program (RawProductPair S spinors.size × ℕ) (List (Fin S.types)) (RJ S spinors.size) (WB S) :=
  (appendFramedList (finBitEncoding S.types)).comp (f.fanout g)

/-- Concatenation of two block programs. -/
def appB (f g : Program (RawProductPair S spinors.size × ℕ) (List (Block (twistSpinors spinors).size))
      (RJ S spinors.size) (BL_witnessRaw (twistSpinors spinors).size)) :
    Program (RawProductPair S spinors.size × ℕ) (List (Block (twistSpinors spinors).size)) (RJ S spinors.size)
      (BL_witnessRaw (twistSpinors spinors).size) :=
  (appendFramedList (BB' (twistSpinors spinors).size)).comp (f.fanout g)

/-- **The norm test pair** `A A B B` as a program. -/
def normRawProgram :
    Program (RawProductPair S spinors.size × ℕ) (RawProductPair S (twistSpinors spinors).size) (RJ S spinors.size)
      (rawProductPairBits S (twistSpinors spinors).size) :=
  let word := appW spinors (appW spinors (appW spinors (takeW spinors 0) (takeW spinors 0)) (dropW spinors 0))
    (dropW spinors 0)
  let ket := appB spinors (placed spinors true (placeNProgram 0 0) twNo) (placed spinors false (placeNProgram 1 1) twLt)
  let bra := appB spinors (placed spinors true (placeNProgram 1 0) twNo) (placed spinors false (placeNProgram 0 1) twNo)
  word.fanout (ket.fanout bra)

/-- The blocks of a pair have the lengths of their spinors. -/
def Lengths (raw : RawProductPair S spinors.size) : Prop :=
  (∀ β ∈ raw.2.1, β.2.length = (spinors.sites β.1).length) ∧
    ∀ β ∈ raw.2.2, β.2.length = (spinors.sites β.1).length

/-- A valid overlap instance has consistent lengths. -/
theorem lengths_of_valid {L' : ExactFieldPresentation} (ι : L.K →+* L'.K) (x : OverlapInstance (spinors.map ι)) :
    Lengths spinors x.val :=
  ⟨fun β hβ => by simpa using congrArg List.length (x.2.1.1.2 β hβ),
    fun β hβ => by simpa using congrArg List.length (x.2.2.1.2 β hβ)⟩

/-- The norm raw program outputs the norm test pair. -/
theorem normRawProgram_run (raw : RawProductPair S spinors.size) (j : ℕ) (h : Lengths spinors raw) :
    (normRawProgram spinors).run (raw, j) = normRaw spinors raw j := by
  have e : (normRawProgram spinors).run (raw, j) =
      ((takeW spinors 0).run (raw, j) ++ (takeW spinors 0).run (raw, j) ++ (dropW spinors 0).run (raw, j) ++
          (dropW spinors 0).run (raw, j),
        ((placed spinors true (placeNProgram 0 0) twNo).run (raw, j) ++
            (placed spinors false (placeNProgram 1 1) twLt).run (raw, j),
          (placed spinors true (placeNProgram 1 0) twNo).run (raw, j) ++
            (placed spinors false (placeNProgram 0 1) twNo).run (raw, j))) := rfl
  rw [e, takeW_run, dropW_run, placed_true_run _ _ _ _ _ h.1, placed_false_run _ _ _ _ _ h.2,
    placed_true_run _ _ _ _ _ h.1, placed_false_run _ _ _ _ _ h.2]
  simp only [add_zero, placeNProgram_run, twNo_run, twLt_run, normRaw, normWord]

/-- **The kernel test pair** `A⁴ J⁴ C⁴` of a pair with itself as a program. -/
def kernRawProgram :
    Program (RawProductPair S spinors.size × ℕ) (RawProductPair S (twistSpinors spinors).size) (RJ S spinors.size)
      (rawProductPairBits S (twistSpinors spinors).size) :=
  let A := takeW spinors 0
  let J := atW spinors
  let C := dropW spinors 1
  let word := appW spinors (appW spinors (appW spinors (appW spinors (appW spinors (appW spinors (appW spinors
    (appW spinors (appW spinors (appW spinors (appW spinors A A) A) A) J) J) J) J) C) C) C) C
  let ket := appB spinors (appB spinors (appB spinors (placed spinors true (placeKProgram 0 0 0) twLe)
    (placed spinors false (placeKProgram 1 1 1) twNo)) (placed spinors true (placeKProgram 2 2 2) twLt))
    (placed spinors false (placeKProgram 3 3 3) twEq)
  let bra := appB spinors (appB spinors (appB spinors (placed spinors true (placeKProgram 1 2 0) twNo)
    (placed spinors false (placeKProgram 0 3 1) twNo)) (placed spinors true (placeKProgram 3 0 2) twNo))
    (placed spinors false (placeKProgram 2 1 3) twNo)
  word.fanout (ket.fanout bra)

/-- The kernel raw program outputs the kernel test pair. -/
theorem kernRawProgram_run (raw : RawProductPair S spinors.size) (j : ℕ) (h : Lengths spinors raw) :
    (kernRawProgram spinors).run (raw, j) = kernRaw spinors raw raw j := by
  have hw : ((kernRawProgram spinors).run (raw, j)).1 = kernWord raw.1 raw.1 j := by
    change (takeW spinors 0).run (raw, j) ++ (takeW spinors 0).run (raw, j) ++ (takeW spinors 0).run (raw, j) ++
      (takeW spinors 0).run (raw, j) ++ (atW spinors).run (raw, j) ++ (atW spinors).run (raw, j) ++
      (atW spinors).run (raw, j) ++ (atW spinors).run (raw, j) ++ (dropW spinors 1).run (raw, j) ++
      (dropW spinors 1).run (raw, j) ++ (dropW spinors 1).run (raw, j) ++ (dropW spinors 1).run (raw, j) = _
    simp only [takeW_run, atW_run, dropW_run, add_zero, kernWord]
  have hb : ((kernRawProgram spinors).run (raw, j)).2 = (kernRaw spinors raw raw j).2 := by
    change ((placed spinors true (placeKProgram 0 0 0) twLe).run (raw, j) ++
        (placed spinors false (placeKProgram 1 1 1) twNo).run (raw, j) ++
        (placed spinors true (placeKProgram 2 2 2) twLt).run (raw, j) ++
        (placed spinors false (placeKProgram 3 3 3) twEq).run (raw, j),
      (placed spinors true (placeKProgram 1 2 0) twNo).run (raw, j) ++
        (placed spinors false (placeKProgram 0 3 1) twNo).run (raw, j) ++
        (placed spinors true (placeKProgram 3 0 2) twNo).run (raw, j) ++
        (placed spinors false (placeKProgram 2 1 3) twNo).run (raw, j)) = _
    simp only [placed_true_run _ _ _ _ _ h.1, placed_false_run _ _ _ _ _ h.2,
      placeKProgram_run, twNo_run, twLt_run, twLe_run, twEq_run, kernRaw]
  exact Prod.ext hw hb

end Pairs

/-! ### The labels of the test words -/

section Labels

variable {S : SiteAlphabet} {m : Fin S.types → ℕ}

/-- **`origN`** as a program on `(q, (j, n))`. -/
def origNProgram : Program (ℕ × (ℕ × ℕ)) ℕ QB NB :=
  iteProgram (ltP pP jProgram) pP
    (iteProgram (ltP pP (mulP (cst QB 2) jProgram)) (subP pP jProgram) (iteProgram (ltP pP (addP nP jProgram)) (subP pP jProgram) (subP pP nP)))

/-- The program computes the original norm position. -/
theorem origNProgram_run (q : ℕ × (ℕ × ℕ)) : origNProgram.run q = origN q.2.1 q.2.2 q.1 := by
  by_cases h1 : q.1 < q.2.1 <;> by_cases h2 : q.1 < 2 * q.2.1 <;> simp [origNProgram, origN, h1, h2]

/-- **`origK`** as a program on `(q, (j, n))`. -/
def origKProgram : Program (ℕ × (ℕ × ℕ)) (ℕ × ℕ) QB P2 :=
  let r := subP (subP pP (mulP (cst QB 4) jProgram)) (cst QB 4)
  let w := subP (subP nP jProgram) (cst QB 1)
  -- `r = q - 4j - 4`, `w = n - j - 1`
  iteProgram (ltP pP (mulP (cst QB 4) jProgram)) ((modP pP jProgram).fanout (divProgram pP jProgram))
    (iteProgram (ltP pP (addP (mulP (cst QB 4) jProgram) (cst QB 4))) (jProgram.fanout (subP pP (mulP (cst QB 4) jProgram)))
      ((addP (addP jProgram (cst QB 1)) (modP r w)).fanout (divProgram r w)))

/-- The program computes the original kernel position. -/
theorem origKProgram_run (q : ℕ × (ℕ × ℕ)) : origKProgram.run q = origK q.2.1 q.2.2 q.1 := by
  simp only [origKProgram, iteProgram_run, ltP_run, addP_run, mulP_run, cst_run, subP_run, modProgram_run, divProgram_run,
    pProgram_run, jProgram_run, nP_run, Program.fanout_run, origK]
  split_ifs <;> simp_all [Nat.sub_sub]

abbrev WitnessRaw.ZB (d : ℕ) := listBitEncoding (finBitEncoding d)

/-- The label of the norm word at `q`. -/
def normLabelEntry :
    Program ((ℕ × (ℕ × ℕ)) × List (Fin (labelCount m))) (Fin (labelCount m))
      (prodBitEncoding QB (ZB (labelCount m))) (finBitEncoding (labelCount m)) :=
  (selectFramedListGetD (finBitEncoding (labelCount m)) (label0 m)).comp
    ((origNProgram.comp (projectFirst QB (ZB (labelCount m)))).fanout (projectSecond QB (ZB (labelCount m))))

/-- **The labels of a test word**: from the length `N` of the test word, the cut, the length of the
word and the labels, the label of every position of the test word. -/
def labelList (entry : Program ((ℕ × (ℕ × ℕ)) × List (Fin (labelCount m))) (Fin (labelCount m))
      (prodBitEncoding QB (ZB (labelCount m))) (finBitEncoding (labelCount m))) :
    Program ((List Unit × (ℕ × ℕ)) × List (Fin (labelCount m))) (List (Fin (labelCount m)))
      (prodBitEncoding (prodBitEncoding (listBitEncoding unitBitEncoding) P2) (ZB (labelCount m)))
      (ZB (labelCount m)) :=
  let I := prodBitEncoding (prodBitEncoding (listBitEncoding unitBitEncoding) P2) (ZB (labelCount m))
  let marks := (projectFirst (listBitEncoding unitBitEncoding) P2).comp (projectFirst _ (ZB (labelCount m)))
  let jn := (projectSecond (listBitEncoding unitBitEncoding) P2).comp (projectFirst _ (ZB (labelCount m)))
  let zs := projectSecond (prodBitEncoding (listBitEncoding unitBitEncoding) P2) (ZB (labelCount m))
  let qs := (attachRetainedToFramedList NB P2).comp ((rangeOf.comp marks).fanout jn)
  (mapFramedList entry).comp ((attachRetainedToFramedList QB (ZB (labelCount m))).comp (qs.fanout zs))
    |>.transport (fun x => (List.range x.1.1.length).map fun q => entry.run ((q, x.1.2), x.2)) (fun x => by
      change ((((rangeOf.run x.1.1).map fun q => (q, x.1.2)).map fun e => (e, x.2)).map entry.run) = _
      rw [rangeOf_run, List.map_map, List.map_map]
      rfl)

/-- The norm label entry program outputs the label at the original position. -/
theorem normLabelEntry_run (q : ℕ) (j n : ℕ) (zs : List (Fin (labelCount m))) :
    (normLabelEntry (m := m)).run ((q, (j, n)), zs) = zs[origN j n q]?.getD (label0 m) := by
  simp [normLabelEntry, origNProgram_run]

/-- The labels of the norm test word, read from the original labels. -/
theorem ofFn_normLabels {n : ℕ} (j : ℕ) (z : Fin n → Fin (labelCount m)) (N : ℕ) :
    List.ofFn (normLabels j z N) = (List.range N).map fun q => (List.ofFn z)[origN j n q]?.getD (label0 m) := by
  apply List.ext_getElem (by simp)
  intro q h1 h2
  simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range, normLabels]
  split_ifs with h
  · simp [h]
  · simp [h, label0]

/-- The label of the kernel word at `q`, from the two label lists. -/
def kernLabelEntry :
    Program ((ℕ × (ℕ × ℕ)) × (List (Fin (labelCount m)) × List (Fin (labelCount m)))) (Fin (labelCount m))
      (prodBitEncoding QB (prodBitEncoding (ZB (labelCount m)) (ZB (labelCount m))))
      (finBitEncoding (labelCount m)) :=
  let Z := ZB (labelCount m)
  let ZZ := prodBitEncoding Z Z
  let oc := origKProgram.comp (projectFirst QB ZZ)
  let o := (projectFirst NB NB).comp oc
  let c := (projectSecond NB NB).comp oc
  let jj := jProgram.comp (projectFirst QB ZZ)
  let first := orP (eqP o jj) (ltP c (cst _ 2))
  let a := (selectFramedListGetD (finBitEncoding (labelCount m)) (label0 m)).comp
    (o.fanout ((projectFirst Z Z).comp (projectSecond QB ZZ)))
  let b := (selectFramedListGetD (finBitEncoding (labelCount m)) (label0 m)).comp
    (o.fanout ((projectSecond Z Z).comp (projectSecond QB ZZ)))
  iteProgram first a b

/-- The kernel label entry program outputs the label from the appropriate copy. -/
theorem kernLabelEntry_run (q j n : ℕ) (zs zs' : List (Fin (labelCount m))) :
    (kernLabelEntry (m := m)).run ((q, (j, n)), (zs, zs')) =
      if (origK j n q).1 = j ∨ (origK j n q).2 < 2 then zs[(origK j n q).1]?.getD (label0 m)
      else zs'[(origK j n q).1]?.getD (label0 m) := by
  have e : (kernLabelEntry (m := m)).run ((q, (j, n)), (zs, zs')) =
      if ((origKProgram.run (q, (j, n))).1 = j ∨ (origKProgram.run (q, (j, n))).2 < 2) then
        zs[(origKProgram.run (q, (j, n))).1]?.getD (label0 m)
      else zs'[(origKProgram.run (q, (j, n))).1]?.getD (label0 m) := by
    by_cases hc : (origKProgram.run (q, (j, n))).1 = j <;> simp [kernLabelEntry, hc]
  rw [e, origKProgram_run]

/-- The kernel labels from the two label lists. -/
def kernLabelList :
    Program ((List Unit × (ℕ × ℕ)) × (List (Fin (labelCount m)) × List (Fin (labelCount m))))
      (List (Fin (labelCount m)))
      (prodBitEncoding (prodBitEncoding (listBitEncoding unitBitEncoding) P2)
        (prodBitEncoding (ZB (labelCount m)) (ZB (labelCount m))))
      (ZB (labelCount m)) :=
  let ZZ := prodBitEncoding (ZB (labelCount m)) (ZB (labelCount m))
  let marks := (projectFirst (listBitEncoding unitBitEncoding) P2).comp (projectFirst _ ZZ)
  let jn := (projectSecond (listBitEncoding unitBitEncoding) P2).comp (projectFirst _ ZZ)
  let zz := projectSecond (prodBitEncoding (listBitEncoding unitBitEncoding) P2) ZZ
  let qs := (attachRetainedToFramedList NB P2).comp ((rangeOf.comp marks).fanout jn)
  (mapFramedList (kernLabelEntry (m := m))).comp ((attachRetainedToFramedList QB ZZ).comp (qs.fanout zz))
    |>.transport (fun x => (List.range x.1.1.length).map fun q => (kernLabelEntry (m := m)).run ((q, x.1.2), x.2))
      (fun x => by
        change ((((rangeOf.run x.1.1).map fun q => (q, x.1.2)).map fun e => (e, x.2)).map
          (kernLabelEntry (m := m)).run) = _
        rw [rangeOf_run, List.map_map, List.map_map]
        rfl)

/-- The labels of the kernel test word, read from the two label tuples. -/
theorem ofFn_kernLabels {n : ℕ} (j : ℕ) (z z' : Fin n → Fin (labelCount m)) (N : ℕ) :
    List.ofFn (kernLabels j z z' N) = (List.range N).map fun q =>
      if (origK j n q).1 = j ∨ (origK j n q).2 < 2 then (List.ofFn z)[(origK j n q).1]?.getD (label0 m)
      else (List.ofFn z')[(origK j n q).1]?.getD (label0 m) := by
  apply List.ext_getElem (by simp)
  intro q h1 h2
  simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range, kernLabels]
  split_ifs with h hc hc <;> simp_all [List.getElem?_ofFn, label0]

end Labels

end WitnessProg

end SymPlGH.Evaluation.Odd.Overlap
