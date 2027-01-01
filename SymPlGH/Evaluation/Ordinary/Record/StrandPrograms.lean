module

public import SymPlGH.Evaluation.Ordinary.Record.StrandStep
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.FramedListCons
public import SymPlGH.Complexity.Structured.FramedListSingleton
public import SymPlGH.Complexity.Structured.FramedListSet
public import SymPlGH.Complexity.Structured.FramedList
public import SymPlGH.Complexity.Structured.RetainedWordRow

@[expose] public section

attribute [local simp] Function.swap

/-!
# Programs for one list step

Lemma 17.27: costed programs of the structured interface for the list step
`CState.stepL`. A move is given by its code (`MoveCode`: kind, slot, table letter, parity shift).
The step reads finitely many entries of the stored lists (`slotAt`, `arcAt`, `partnerAt`) and
applies one list edit per move; the client computes the four candidate results and selects the
one of the move's kind (`stepClient`, `stepClient_run`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Complexity.Structured SymPlGH.Algorithm.ListEdit

namespace Strand

variable {m : ℕ}

/-! ## Encodings -/

/-- Bits of a parity. -/
abbrev zBits : BitEncoding (ZMod 2) := finBitEncoding 2

/-- Bits of a letter. -/
abbrev letterBits (m : ℕ) : BitEncoding (Letter m) :=
  optionBitEncoding (prodBitEncoding (finBitEncoding m) boolBitEncoding)

/-- Bits of a word. -/
abbrev wordBits (m : ℕ) : BitEncoding (List (Letter m)) := listBitEncoding (letterBits m)

/-- Bits of a slot. -/
abbrev slotBits : BitEncoding (ℕ × ZMod 2) := prodBitEncoding natBitEncoding zBits

/-- Bits of an arc or a curve. -/
abbrev arcBits (m : ℕ) : BitEncoding (List (Letter m) × ZMod 2) := prodBitEncoding (wordBits m) zBits

/-- Bits of a list state. -/
abbrev cstateBits (m : ℕ) : BitEncoding (CState m) :=
  prodBitEncoding (listBitEncoding slotBits)
    (prodBitEncoding (listBitEncoding (arcBits m)) (prodBitEncoding (listBitEncoding (arcBits m)) zBits))

/-- The code of a move: kind (`0` crossing, `1` matrix, `2` cup, `3` cap), slot, table letter, and
parity shift. -/
abbrev MoveCode (m : ℕ) := Fin 4 × ℕ × Fin m × ZMod 2

/-- Bits of a move code. -/
abbrev moveCodeBits (m : ℕ) : BitEncoding (MoveCode m) :=
  prodBitEncoding (finBitEncoding 4) (prodBitEncoding natBitEncoding
    (prodBitEncoding (finBitEncoding m) zBits))

/-- The move of a code. -/
def MoveCode.decode (μ : MoveCode m) : SMove m × ZMod 2 :=
  (if μ.1 = 0 then .cross μ.2.1 else if μ.1 = 1 then .mat μ.2.1 μ.2.2.1
    else if μ.1 = 2 then .cup μ.2.1 μ.2.2.1 else .cap μ.2.1 μ.2.2.1, μ.2.2.2)

/-- Bits of the input of one step. -/
abbrev stepBits (m : ℕ) : BitEncoding (CState m × MoveCode m) :=
  prodBitEncoding (cstateBits m) (moveCodeBits m)

/-! ## Arithmetic on parities and positions -/

/-- Sum of two parities. -/
def zAdd : Program (ZMod 2 × ZMod 2) (ZMod 2) (prodBitEncoding zBits zBits) zBits :=
  ofFiniteDomain _ _ fun p => p.1 + p.2

/-- Product of two parities. -/
def zMul : Program (ZMod 2 × ZMod 2) (ZMod 2) (prodBitEncoding zBits zBits) zBits :=
  ofFiniteDomain _ _ fun p => p.1 * p.2

/-- The parity of a Boolean. -/
def zOfBool : Program Bool (ZMod 2) boolBitEncoding zBits :=
  ofFiniteDomain _ _ fun b => if b then 1 else 0

/-- Test of a parity for one. -/
def zIsOne : Program (ZMod 2) Bool zBits boolBitEncoding :=
  ofFiniteDomain _ _ fun z => decide (z = 1)

/-- The addition program adds in `ZMod 2`. -/
@[simp] theorem zAdd_run (a b : ZMod 2) : zAdd.run (a, b) = a + b := rfl
/-- The multiplication program multiplies in `ZMod 2`. -/
@[simp] theorem zMul_run (a b : ZMod 2) : zMul.run (a, b) = a * b := rfl
/-- The conversion program sends `true` to `1` and `false` to `0`. -/
@[simp] theorem zOfBool_run (b : Bool) : zOfBool.run b = if b then 1 else 0 := rfl
/-- The test program decides whether an element of `ZMod 2` is `1`. -/
@[simp] theorem zIsOne_run (z : ZMod 2) : zIsOne.run z = decide (z = 1) := rfl

/-- The coefficient of an ordered pair: `[y < X ∧ idy < idX] + [X < y ∧ idX < idy]`. -/
def posCoefProgram : Program ((ℕ × ℕ) × (ℕ × ℕ)) (ZMod 2)
    (prodBitEncoding (prodBitEncoding natBitEncoding natBitEncoding)
      (prodBitEncoding natBitEncoding natBitEncoding)) zBits := by
  let NN := prodBitEncoding natBitEncoding natBitEncoding
  let X := (projectFirst natBitEncoding natBitEncoding).comp (projectFirst NN NN)
  let idX := (projectSecond natBitEncoding natBitEncoding).comp (projectFirst NN NN)
  let y := (projectFirst natBitEncoding natBitEncoding).comp (projectSecond NN NN)
  let idy := (projectSecond natBitEncoding natBitEncoding).comp (projectSecond NN NN)
  let B := boolBitEncoding
  exact (ofFiniteDomain (prodBitEncoding (prodBitEncoding B B) (prodBitEncoding B B)) zBits
    (fun p : (Bool × Bool) × (Bool × Bool) =>
      (if p.1.1 && p.1.2 then 1 else 0) + (if p.2.1 && p.2.2 then 1 else 0))).comp
    (((lessThan.comp (y.fanout X)).fanout (lessThan.comp (idy.fanout idX))).fanout
      ((lessThan.comp (X.fanout y)).fanout (lessThan.comp (idX.fanout idy))))

/-- The position coefficient program computes the position coefficient. -/
theorem posCoefProgram_run (X idX x idx : ℕ) :
    posCoefProgram.run ((X, idX), (x, idx)) = posCoef X idX x idx := by
  simp only [posCoefProgram, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, lessThan_run, ofFiniteDomain_run, posCoef, Bool.and_eq_true,
    decide_eq_true_eq]

/-- `ins2 i k`. -/
def ins2Program : Program (ℕ × ℕ) ℕ (prodBitEncoding natBitEncoding natBitEncoding) natBitEncoding := by
  let i := projectFirst natBitEncoding natBitEncoding
  let k := projectSecond natBitEncoding natBitEncoding
  exact (selectByBool natBitEncoding).comp ((lessThan.comp (k.fanout i)).fanout
    (k.fanout (successor.comp (successor.comp k))))

/-- The skip program computes `ins2 i k`. -/
theorem ins2Program_run (i k : ℕ) : ins2Program.run (i, k) = ins2 i k := by
  simp [ins2Program, ins2]

/-- `del2 i q`. -/
def del2Program : Program (ℕ × ℕ) ℕ (prodBitEncoding natBitEncoding natBitEncoding) natBitEncoding := by
  let i := projectFirst natBitEncoding natBitEncoding
  let q := projectSecond natBitEncoding natBitEncoding
  exact (selectByBool natBitEncoding).comp ((lessThan.comp (q.fanout i)).fanout
    (q.fanout (subtract.comp (q.fanout (constant _ natBitEncoding 2)))))

/-- The delete program computes `del2 i q`. -/
theorem del2Program_run (i q : ℕ) : del2Program.run (i, q) = del2 i q := by
  simp [del2Program, del2]

/-! ## Reading the input of a step -/

section Read

variable (m)

private abbrev XB := stepBits m

/-- The slots. -/
def pSlots : Program (CState m × MoveCode m) (List (ℕ × ZMod 2)) (stepBits m) (listBitEncoding slotBits) :=
  (projectFirst _ _).comp (projectFirst (cstateBits m) (moveCodeBits m))

/-- The arcs. -/
def pArcs : Program (CState m × MoveCode m) (List (List (Letter m) × ZMod 2)) (stepBits m)
    (listBitEncoding (arcBits m)) :=
  (projectFirst _ _).comp ((projectSecond _ _).comp (projectFirst (cstateBits m) (moveCodeBits m)))

/-- The curves. -/
def pCurves : Program (CState m × MoveCode m) (List (List (Letter m) × ZMod 2)) (stepBits m)
    (listBitEncoding (arcBits m)) :=
  (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp
    (projectFirst (cstateBits m) (moveCodeBits m))))

/-- The constant. -/
def pConst : Program (CState m × MoveCode m) (ZMod 2) (stepBits m) zBits :=
  (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp
    (projectFirst (cstateBits m) (moveCodeBits m))))

/-- The kind of the move. -/
def pKind : Program (CState m × MoveCode m) (Fin 4) (stepBits m) (finBitEncoding 4) :=
  (projectFirst _ _).comp (projectSecond (cstateBits m) (moveCodeBits m))

/-- The slot of the move. -/
def pPos : Program (CState m × MoveCode m) ℕ (stepBits m) natBitEncoding :=
  (projectFirst _ _).comp ((projectSecond _ _).comp (projectSecond (cstateBits m) (moveCodeBits m)))

/-- The letter of the move. -/
def pLetter : Program (CState m × MoveCode m) (Fin m) (stepBits m) (finBitEncoding m) :=
  (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp
    (projectSecond (cstateBits m) (moveCodeBits m))))

/-- The parity shift of the move. -/
def pShiftA : Program (CState m × MoveCode m) (ZMod 2) (stepBits m) zBits :=
  (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp
    (projectSecond (cstateBits m) (moveCodeBits m))))

/-- The slots projection of the step input. -/
@[simp] theorem pSlots_run (c : CState m) (μ : MoveCode m) : (pSlots m).run (c, μ) = c.1 := rfl
/-- The arcs projection of the step input. -/
@[simp] theorem pArcs_run (c : CState m) (μ : MoveCode m) : (pArcs m).run (c, μ) = c.2.1 := rfl
/-- The curves projection of the step input. -/
@[simp] theorem pCurves_run (c : CState m) (μ : MoveCode m) : (pCurves m).run (c, μ) = c.2.2.1 := rfl
/-- The constant projection of the step input. -/
@[simp] theorem pConst_run (c : CState m) (μ : MoveCode m) : (pConst m).run (c, μ) = c.2.2.2 := rfl
/-- The kind projection of the move code. -/
@[simp] theorem pKind_run (c : CState m) (μ : MoveCode m) : (pKind m).run (c, μ) = μ.1 := rfl
/-- The position projection of the move code. -/
@[simp] theorem pPos_run (c : CState m) (μ : MoveCode m) : (pPos m).run (c, μ) = μ.2.1 := rfl
/-- The letter projection of the move code. -/
@[simp] theorem pLetter_run (c : CState m) (μ : MoveCode m) : (pLetter m).run (c, μ) = μ.2.2.1 := rfl
/-- The shift projection of the move code. -/
@[simp] theorem pShiftA_run (c : CState m) (μ : MoveCode m) : (pShiftA m).run (c, μ) = μ.2.2.2 := rfl

variable {m}

/-- The slot at a computed position. -/
def slotAt (j : Program (CState m × MoveCode m) ℕ (stepBits m) natBitEncoding) :
    Program (CState m × MoveCode m) (ℕ × ZMod 2) (stepBits m) slotBits :=
  (selectFramedListGetD slotBits (0, 0)).comp (j.fanout (pSlots m))

/-- The arc at a computed identifier. -/
def arcAt (a : Program (CState m × MoveCode m) ℕ (stepBits m) natBitEncoding) :
    Program (CState m × MoveCode m) (List (Letter m) × ZMod 2) (stepBits m) (arcBits m) :=
  (selectFramedListGetD (arcBits m) ([], 0)).comp (a.fanout (pArcs m))

/-- The partner of a computed position. -/
def partnerAt (j : Program (CState m × MoveCode m) ℕ (stepBits m) natBitEncoding) :
    Program (CState m × MoveCode m) ℕ (stepBits m) natBitEncoding :=
  firstOtherIndexProgram.comp (j.fanout ((mapFramedList (projectFirst natBitEncoding zBits)).comp
    (pSlots m)))

/-- The slot program reads the slot at a position. -/
theorem slotAt_run (j : Program (CState m × MoveCode m) ℕ (stepBits m) natBitEncoding)
    (c : CState m) (μ : MoveCode m) : (slotAt j).run (c, μ) = c.1.getD (j.run (c, μ)) (0, 0) := by
  simp [slotAt, List.getD_eq_getElem?_getD]

/-- The arc program reads the arc at an index. -/
theorem arcAt_run (a : Program (CState m × MoveCode m) ℕ (stepBits m) natBitEncoding)
    (c : CState m) (μ : MoveCode m) : (arcAt a).run (c, μ) = c.2.1.getD (a.run (c, μ)) ([], 0) := by
  simp [arcAt, List.getD_eq_getElem?_getD]

/-- The partner program reads the partner of a position. -/
theorem partnerAt_run (j : Program (CState m × MoveCode m) ℕ (stepBits m) natBitEncoding)
    (c : CState m) (μ : MoveCode m) : (partnerAt j).run (c, μ) = partnerOf c.1 (j.run (c, μ)) := by
  simp [partnerAt, firstOtherIndexProgram_run, partnerOf]
  rfl

end Read

/-! ## Common reads -/

section Common

/-- The swap of the list step is the swap of `ListEdit`. -/
theorem swapList_eq {α : Type} (w : List α) (i : ℕ) (z : α) : swapList w i = swapAtDefault w i z := by
  apply List.ext_getElem?
  intro k
  by_cases hi : i + 1 < w.length
  · rw [getElem?_swapList w hi, swapAtDefault, List.getElem?_mapIdx]
    rcases eq_or_ne k i with rfl | h0
    · simp [Equiv.swap_apply_left, hi, show k < w.length by omega, List.getD_eq_getElem?_getD]
    · rcases eq_or_ne k (i + 1) with rfl | h1
      · simp [Equiv.swap_apply_right, hi, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (show i < w.length by omega)]
      · rw [Equiv.swap_apply_of_ne_of_ne h0 h1]
        cases w[k]? <;> simp [hi, h0, h1]
  · have hs : swapList w i = w := by
      unfold swapList
      split
      · rename_i x y hx hy
        exact absurd (List.getElem?_eq_some_iff.mp hy).1 hi
      · rfl
    rw [hs, swapAtDefault, List.getElem?_mapIdx]
    cases w[k]? <;> simp [hi]

/-- The slot `i` of the move. -/
def pPos1 : Program (CState m × MoveCode m) ℕ (stepBits m) natBitEncoding := successor.comp (pPos m)

/-- The polynomial-time program sending `(c, μ)` to `(c.1.getD (j.run (c, μ)) (0, 0)).1`. -/
def idAt (j : Program (CState m × MoveCode m) ℕ (stepBits m) natBitEncoding) :
    Program (CState m × MoveCode m) ℕ (stepBits m) natBitEncoding :=
  (projectFirst natBitEncoding zBits).comp (slotAt j)

/-- The polynomial-time program sending `(c, μ)` to `(c.1.getD (j.run (c, μ)) (0, 0)).2`. -/
def linAt (j : Program (CState m × MoveCode m) ℕ (stepBits m) natBitEncoding) :
    Program (CState m × MoveCode m) (ZMod 2) (stepBits m) zBits :=
  (projectSecond natBitEncoding zBits).comp (slotAt j)

/-- The polynomial-time program sending `(c, μ)` to `(c.2.1.getD (a.run (c, μ)) ([], 0)).1`. -/
def wordAt (a : Program (CState m × MoveCode m) ℕ (stepBits m) natBitEncoding) :
    Program (CState m × MoveCode m) (List (Letter m)) (stepBits m) (wordBits m) :=
  (projectFirst (wordBits m) zBits).comp (arcAt a)

/-- The polynomial-time program sending `(c, μ)` to `(c.2.1.getD (a.run (c, μ)) ([], 0)).2`. -/
def shiftAt (a : Program (CState m × MoveCode m) ℕ (stepBits m) natBitEncoding) :
    Program (CState m × MoveCode m) (ZMod 2) (stepBits m) zBits :=
  (projectSecond (wordBits m) zBits).comp (arcAt a)

/-- The letter of the table matrix of the move, transposed or not. -/
def pLetterAs (b : Bool) : Program (CState m × MoveCode m) (Letter m) (stepBits m) (letterBits m) :=
  (ofFiniteDomain (finBitEncoding m) (letterBits m) fun a => some (a, b)).comp (pLetter m)

/-- The word of the transpose. -/
def flipWordProgram : Program (List (Letter m)) (List (Letter m)) (wordBits m) (wordBits m) :=
  (reverseFramedList (letterBits m)).comp (mapFramedList (ofFiniteDomain (letterBits m) (letterBits m)
    flipLetter))

/-- A list state from its four parts. -/
def mkState (S : Program (CState m × MoveCode m) (List (ℕ × ZMod 2)) (stepBits m) (listBitEncoding slotBits))
    (A C : Program (CState m × MoveCode m) (List (List (Letter m) × ZMod 2)) (stepBits m)
      (listBitEncoding (arcBits m)))
    (k : Program (CState m × MoveCode m) (ZMod 2) (stepBits m) zBits) :
    Program (CState m × MoveCode m) (CState m) (stepBits m) (cstateBits m) :=
  S.fanout (A.fanout (C.fanout k))

/-- Running `pPos1` returns the move position plus one. -/
@[simp] theorem pPos1_run (c : CState m) (μ : MoveCode m) : pPos1.run (c, μ) = μ.2.1 + 1 := by
  simp [pPos1]

/-- The identifier program reads the arc identifier at a position. -/
@[simp] theorem idAt_run (j : Program (CState m × MoveCode m) ℕ (stepBits m) natBitEncoding)
    (c : CState m) (μ : MoveCode m) : (idAt j).run (c, μ) = (c.1.getD (j.run (c, μ)) (0, 0)).1 := by
  simp [idAt, slotAt_run]

/-- The linear coefficient program reads the coefficient at a position. -/
@[simp] theorem linAt_run (j : Program (CState m × MoveCode m) ℕ (stepBits m) natBitEncoding)
    (c : CState m) (μ : MoveCode m) : (linAt j).run (c, μ) = (c.1.getD (j.run (c, μ)) (0, 0)).2 := by
  simp [linAt, slotAt_run]

/-- The word program reads the word of an arc. -/
@[simp] theorem wordAt_run (a : Program (CState m × MoveCode m) ℕ (stepBits m) natBitEncoding)
    (c : CState m) (μ : MoveCode m) : (wordAt a).run (c, μ) = (c.2.1.getD (a.run (c, μ)) ([], 0)).1 := by
  simp [wordAt, arcAt_run]

/-- The shift program reads the shift of an arc. -/
@[simp] theorem shiftAt_run (a : Program (CState m × MoveCode m) ℕ (stepBits m) natBitEncoding)
    (c : CState m) (μ : MoveCode m) : (shiftAt a).run (c, μ) = (c.2.1.getD (a.run (c, μ)) ([], 0)).2 := by
  simp [shiftAt, arcAt_run]

/-- The letter program with orientation. -/
@[simp] theorem pLetterAs_run (b : Bool) (c : CState m) (μ : MoveCode m) :
    (pLetterAs b).run (c, μ) = some (μ.2.2.1, b) := rfl

/-- The flip program flips a word. -/
@[simp] theorem flipWordProgram_run (w : List (Letter m)) : flipWordProgram.run w = flipWord w := by
  simp [flipWordProgram, flipWord, reverseFramedList_run]

/-- The state constructor program assembles its components. -/
@[simp] theorem mkState_run (S A C k) (c : CState m) (μ : MoveCode m) :
    (mkState S A C k).run (c, μ) = (S.run (c, μ), A.run (c, μ), C.run (c, μ), k.run (c, μ)) := rfl

end Common

/-! ## The four candidates -/

section Candidates

/-- Crossing of two distinct arcs. -/
def crossNeProgram : Program (CState m × MoveCode m) (CState m) (stepBits m) (cstateBits m) :=
  mkState ((swapAtProgram slotBits (0, 0)).comp ((pPos m).fanout (pSlots m))) (pArcs m) (pCurves m)
    (pConst m)

/-- The crossing program for non-partner legs swaps the slots at the move position and leaves the
    arcs, curves and constant unchanged. -/
theorem crossNeProgram_run (c : CState m) (μ : MoveCode m) :
    crossNeProgram.run (c, μ) = (swapList c.1 μ.2.1, c.2.1, c.2.2.1, c.2.2.2) := by
  simp [crossNeProgram, swapAtProgram_run, swapList_eq _ _ ((0 : ℕ), (0 : ZMod 2))]

/-- Crossing of the two ends of one arc. -/
def crossSameProgram : Program (CState m × MoveCode m) (CState m) (stepBits m) (cstateBits m) := by
  let X := stepBits m
  let swapped := (swapAtProgram slotBits (0, 0)).comp ((pPos m).fanout (pSlots m))
  let one := constant X zBits 1
  let newSlot := (idAt pPos1).fanout (zAdd.comp ((linAt pPos1).fanout
    (zAdd.comp (one.fanout (shiftAt (idAt (pPos m)))))))
  let S := (setFramedList slotBits).comp (((pPos m).fanout newSlot).fanout swapped)
  let A := (setFramedList (arcBits m)).comp (((idAt (pPos m)).fanout
    ((flipWordProgram.comp (wordAt (idAt (pPos m)))).fanout (shiftAt (idAt (pPos m))))).fanout
      (pArcs m))
  exact mkState S A (pCurves m) (pConst m)

/-- The crossing program for partner legs. -/
theorem crossSameProgram_run (c : CState m) (μ : MoveCode m) :
    crossSameProgram.run (c, μ) =
      ((swapList c.1 μ.2.1).set μ.2.1 ((c.1.getD (μ.2.1 + 1) (0, 0)).1,
          (c.1.getD (μ.2.1 + 1) (0, 0)).2 + (1 + c.view.shift (c.view.ids μ.2.1))),
        c.2.1.set (c.view.ids μ.2.1) (flipWord (c.view.mat (c.view.ids μ.2.1)),
          c.view.shift (c.view.ids μ.2.1)), c.2.2.1, c.2.2.2) := by
  simp [crossSameProgram, swapAtProgram_run, swapList_eq _ _ ((0 : ℕ), (0 : ZMod 2)), CState.view]

/-- The client of the matrix move on one slot. -/
def matClient : Program ((ℕ × (ℕ × ZMod 2)) × (ℕ × (ℕ × ZMod 2))) (ℕ × ZMod 2)
    (prodBitEncoding (prodBitEncoding natBitEncoding (prodBitEncoding natBitEncoding zBits))
      (prodBitEncoding natBitEncoding slotBits)) slotBits := by
  let R := prodBitEncoding natBitEncoding (prodBitEncoding natBitEncoding zBits)
  let E := prodBitEncoding natBitEncoding slotBits
  let i := (projectFirst _ _).comp (projectFirst R E)
  let I := (projectFirst _ _).comp ((projectSecond _ _).comp (projectFirst R E))
  let sA := (projectSecond _ _).comp ((projectSecond _ _).comp (projectFirst R E))
  let j := (projectFirst _ _).comp (projectSecond R E)
  let e := (projectSecond _ _).comp (projectSecond R E)
  let x := (projectFirst natBitEncoding zBits).comp e
  let l := (projectSecond natBitEncoding zBits).comp e
  let pc := posCoefProgram.comp ((j.fanout x).fanout (i.fanout I))
  let changed := x.fanout (zAdd.comp (l.fanout (zMul.comp (sA.fanout pc))))
  exact (selectByBool slotBits).comp ((equal.comp (j.fanout i)).fanout (e.fanout changed))

/-- The matrix move client updates one slot. -/
theorem matClient_run (i I : ℕ) (sA : ZMod 2) (j : ℕ) (e : ℕ × ZMod 2) :
    matClient.run ((i, (I, sA)), (j, e)) =
      if j = i then e else (e.1, e.2 + sA * pairCoefL i I j e.1) := by
  simp [matClient, posCoefProgram_run, posCoef, pairCoefL]

/-- A table matrix on one slot. -/
def matProgram : Program (CState m × MoveCode m) (CState m) (stepBits m) (cstateBits m) := by
  let X := stepBits m
  let I := idAt (pPos m)
  let S := (indexedRetainedWordRow matClient).comp (((pPos m).fanout (I.fanout (pShiftA m))).fanout
    (pSlots m))
  let w := wordAt I
  let late := (appendFramedList (letterBits m)).comp (w.fanout
    ((singletonFramedList (letterBits m)).comp (pLetterAs true)))
  let early := (consFramedList (letterBits m)).comp ((pLetterAs false).fanout w)
  let word := (selectByBool (wordBits m)).comp ((lessThan.comp ((pPos m).fanout (partnerAt (pPos m)))).fanout
    (late.fanout early))
  let A := (setFramedList (arcBits m)).comp ((I.fanout (word.fanout (zAdd.comp ((shiftAt I).fanout
    (pShiftA m))))).fanout (pArcs m))
  let k := zAdd.comp ((pConst m).fanout (zMul.comp ((linAt (pPos m)).fanout (pShiftA m))))
  exact mkState S A (pCurves m) k

/-- The matrix move program performs the list step. -/
theorem matProgram_run (c : CState m) (μ : MoveCode m) :
    matProgram.run (c, μ) = c.stepL (d := 1) (.mat μ.2.1 μ.2.2.1, μ.2.2.2) := by
  simp [matProgram, CState.stepL, matClient_run, partnerAt_run, CState.view]

/-- The client of the cup on the slots before it. -/
def cupClient : Program (ZMod 2 × (ℕ × ZMod 2)) (ℕ × ZMod 2) (prodBitEncoding zBits slotBits) slotBits :=
  ((projectFirst natBitEncoding zBits).comp (projectSecond zBits slotBits)).fanout
    (zAdd.comp (((projectSecond natBitEncoding zBits).comp (projectSecond zBits slotBits)).fanout
      (projectFirst zBits slotBits)))

/-- A cup with a table matrix. -/
def cupProgram : Program (CState m × MoveCode m) (CState m) (stepBits m) (cstateBits m) := by
  let X := stepBits m
  let F := (lengthFramedList (arcBits m)).comp (pArcs m)
  let fresh := F.fanout (constant X zBits 0)
  let pre := (retainedWordRow cupClient).comp ((pShiftA m).fanout
    ((takeFramedList slotBits).comp ((pPos m).fanout (pSlots m))))
  let post := (consFramedList slotBits).comp (fresh.fanout ((consFramedList slotBits).comp
    (fresh.fanout ((dropVariableFramedList slotBits).comp ((pPos m).fanout (pSlots m))))))
  let S := (appendFramedList slotBits).comp (pre.fanout post)
  let newArc := ((singletonFramedList (letterBits m)).comp (pLetterAs false)).fanout (pShiftA m)
  let A := (appendFramedList (arcBits m)).comp ((pArcs m).fanout
    ((singletonFramedList (arcBits m)).comp newArc))
  exact mkState S A (pCurves m) (pConst m)

/-- The cup program performs the list step. -/
theorem cupProgram_run (c : CState m) (μ : MoveCode m) :
    cupProgram.run (c, μ) = c.stepL (d := 1) (.cup μ.2.1 μ.2.2.1, μ.2.2.2) := by
  simp [cupProgram, CState.stepL, cupClient]

/-- The client of the cap closing an arc, on one remaining slot. -/
def closeClient : Program ((ℕ × (ℕ × ZMod 2)) × (ℕ × (ℕ × ZMod 2))) (ℕ × ZMod 2)
    (prodBitEncoding (prodBitEncoding natBitEncoding (prodBitEncoding natBitEncoding zBits))
      (prodBitEncoding natBitEncoding slotBits)) slotBits := by
  let R := prodBitEncoding natBitEncoding (prodBitEncoding natBitEncoding zBits)
  let E := prodBitEncoding natBitEncoding slotBits
  let B := boolBitEncoding
  let i := (projectFirst _ _).comp (projectFirst R E)
  let I := (projectFirst _ _).comp ((projectSecond _ _).comp (projectFirst R E))
  let sI := (projectSecond _ _).comp ((projectSecond _ _).comp (projectFirst R E))
  let k := (projectFirst _ _).comp (projectSecond R E)
  let e := (projectSecond _ _).comp (projectSecond R E)
  let x := (projectFirst natBitEncoding zBits).comp e
  let l := (projectSecond natBitEncoding zBits).comp e
  let ec := (ofFiniteDomain (prodBitEncoding B (prodBitEncoding B B)) zBits
    (fun p : Bool × (Bool × Bool) => (if p.1 && p.2.1 then 1 else 0) + (if !p.1 && p.2.2 then 1 else 0))).comp
    ((lessThan.comp (k.fanout i)).fanout ((lessThan.comp (x.fanout I)).fanout (lessThan.comp (I.fanout x))))
  exact x.fanout (zAdd.comp (l.fanout (zMul.comp (sI.fanout ec))))

/-- The close client updates one slot. -/
theorem closeClient_run (i I : ℕ) (sI : ZMod 2) (k : ℕ) (e : ℕ × ZMod 2) :
    closeClient.run ((i, (I, sI)), (k, e)) = (e.1, e.2 + sI * edgeCoefL i I k e.1) := by
  simp only [closeClient, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    lessThan_run, ofFiniteDomain_run, zAdd_run, zMul_run, edgeCoefL]
  by_cases h1 : k < i <;> by_cases h2 : e.1 < I <;> by_cases h3 : I < e.1 <;> simp [h1, h2, h3]

/-- A cap closing an arc. -/
def capCloseProgram : Program (CState m × MoveCode m) (CState m) (stepBits m) (cstateBits m) := by
  let X := stepBits m
  let I := idAt (pPos m)
  let sI := shiftAt I
  let S := (indexedRetainedWordRow closeClient).comp (((pPos m).fanout (I.fanout sI)).fanout
    ((eraseTwoProgram slotBits).comp ((pPos m).fanout (pSlots m))))
  let A := (setFramedList (arcBits m)).comp ((I.fanout (constant X (arcBits m) ([], 0))).fanout (pArcs m))
  let tail := (selectByBool (wordBits m)).comp ((zIsOne.comp (zAdd.comp ((linAt (pPos m)).fanout
    (linAt pPos1)))).fanout ((constant X (wordBits m) [none]).fanout (constant X (wordBits m) [])))
  let word := (appendFramedList (letterBits m)).comp (((consFramedList (letterBits m)).comp
    ((pLetterAs true).fanout (wordAt I))).fanout tail)
  let curve := word.fanout (zMul.comp ((linAt pPos1).fanout sI))
  let C := (appendFramedList (arcBits m)).comp ((pCurves m).fanout
    ((singletonFramedList (arcBits m)).comp curve))
  exact mkState S A C (pConst m)

/-- The cap close program performs the list step. -/
theorem capCloseProgram_run (c : CState m) (μ : MoveCode m) :
    capCloseProgram.run (c, μ) =
      ((eraseTwo c.1 μ.2.1).mapIdx (fun k e => (e.1, e.2 + c.view.shift (c.view.ids μ.2.1) *
          edgeCoefL μ.2.1 (c.view.ids μ.2.1) k e.1)),
        c.2.1.set (c.view.ids μ.2.1) ([], 0),
        c.2.2.1 ++ [(c.view.closeWord μ.2.1 μ.2.2.1, c.view.lin (μ.2.1 + 1) * c.view.shift (c.view.ids μ.2.1))],
        c.2.2.2) := by
  simp [capCloseProgram, closeClient_run, eraseTwoProgram_run, eraseTwo, CState.view,
    SymState.closeWord]

/-- `mergeD` of the joined arcs at the remaining slot `k'` with arc `x'`. -/
def mergeDL (i P Q b' k' x' : ℕ) : ZMod 2 :=
  posCoef i P (ins2 i k') x' + posCoef (i + 1) Q (ins2 i k') x' + (posCoef b' P k' x' + posCoef b' Q k' x')

/-- The linear coefficient moved to the near end of the joined arc. -/
def lamL (i P Q a' b' xa xb : ℕ) (sP sQ sA li li1 : ZMod 2) : ZMod 2 :=
  mergeDL i P Q b' a' xa + mergeDL i P Q b' b' xb * (1 + (sP + sA + sQ)) + li + li1 +
    (if P < Q then 1 + sA else 0)

/-- The merge coefficient of a symbolic state. -/
theorem mergeLam_eq {d : ℕ} [NeZero d] (v : SymState m) (i : ℕ) (sA : ZMod 2) :
    (v.skel (d := d)).mergeLam i sA =
      lamL i (v.ids i) (v.ids (i + 1)) (del2 i (v.partner i)) (del2 i (v.partner (i + 1)))
        (v.ids (ins2 i (del2 i (v.partner i)))) (v.ids (ins2 i (del2 i (v.partner (i + 1)))))
        (v.shift (v.ids i)) (v.shift (v.ids (i + 1))) sA (v.lin i) (v.lin (i + 1)) := by
  simp only [ArcState.mergeLam, ArcState.mergeD, ArcState.mergeG, SymState.skel, lamL, mergeDL]
  rfl

/-- The program of `mergeDL`. -/
def mergeDProgram : Program (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) (ZMod 2)
    (prodBitEncoding (prodBitEncoding (prodBitEncoding natBitEncoding natBitEncoding)
      (prodBitEncoding natBitEncoding natBitEncoding)) (prodBitEncoding natBitEncoding natBitEncoding))
    zBits := by
  let N := natBitEncoding
  let NN := prodBitEncoding N N
  let H := prodBitEncoding NN NN
  let i := (projectFirst N N).comp ((projectFirst NN NN).comp (projectFirst H NN))
  let P := (projectSecond N N).comp ((projectFirst NN NN).comp (projectFirst H NN))
  let Q := (projectFirst N N).comp ((projectSecond NN NN).comp (projectFirst H NN))
  let b' := (projectSecond N N).comp ((projectSecond NN NN).comp (projectFirst H NN))
  let k' := (projectFirst N N).comp (projectSecond H NN)
  let x' := (projectSecond N N).comp (projectSecond H NN)
  let y := ins2Program.comp (i.fanout k')
  let pc := fun (X idX z : Program _ ℕ _ N) => posCoefProgram.comp ((X.fanout idX).fanout (z.fanout x'))
  exact zAdd.comp ((zAdd.comp ((pc i P y).fanout (pc (successor.comp i) Q y))).fanout
    (zAdd.comp ((pc b' P k').fanout (pc b' Q k'))))

/-- The merge coefficient program computes `mergeDL i P Q b' k' x'`. -/
theorem mergeDProgram_run (i P Q b' k' x' : ℕ) :
    mergeDProgram.run (((i, P), (Q, b')), (k', x')) = mergeDL i P Q b' k' x' := by
  simp [mergeDProgram, posCoefProgram_run, ins2Program_run, mergeDL]

/-- The client of the cap joining two arcs, on one remaining slot. -/
def mergeClient : Program ((((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ((ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2)))) ×
      (ℕ × (ℕ × ZMod 2))) (ℕ × ZMod 2)
    (prodBitEncoding (prodBitEncoding (prodBitEncoding (prodBitEncoding natBitEncoding natBitEncoding)
      (prodBitEncoding natBitEncoding natBitEncoding)) (prodBitEncoding natBitEncoding
        (prodBitEncoding (prodBitEncoding zBits zBits) (prodBitEncoding zBits zBits))))
      (prodBitEncoding natBitEncoding slotBits)) slotBits := by
  let N := natBitEncoding
  let NN := prodBitEncoding N N
  let H := prodBitEncoding NN NN
  let ZZ := prodBitEncoding zBits zBits
  let T := prodBitEncoding N (prodBitEncoding ZZ ZZ)
  let R := prodBitEncoding H T
  let E := prodBitEncoding N slotBits
  let ret := projectFirst R E
  let h := (projectFirst H T).comp ret
  let t := (projectSecond H T).comp ret
  let i := (projectFirst N N).comp ((projectFirst NN NN).comp h)
  let P := (projectSecond N N).comp ((projectFirst NN NN).comp h)
  let Q := (projectFirst N N).comp ((projectSecond NN NN).comp h)
  let b' := (projectSecond N N).comp ((projectSecond NN NN).comp h)
  let a' := (projectFirst N _).comp t
  let zs := (projectSecond N _).comp t
  let sP := (projectFirst zBits zBits).comp ((projectFirst ZZ ZZ).comp zs)
  let sQ := (projectSecond zBits zBits).comp ((projectFirst ZZ ZZ).comp zs)
  let sA := (projectFirst zBits zBits).comp ((projectSecond ZZ ZZ).comp zs)
  let lam := (projectSecond zBits zBits).comp ((projectSecond ZZ ZZ).comp zs)
  let k := (projectFirst N slotBits).comp (projectSecond R E)
  let e := (projectSecond N slotBits).comp (projectSecond R E)
  let x := (projectFirst N zBits).comp e
  let l := (projectSecond N zBits).comp e
  let y := ins2Program.comp (i.fanout k)
  let pc := fun (X idX z : Program _ ℕ _ N) => posCoefProgram.comp ((X.fanout idX).fanout (z.fanout x))
  let sPA := zAdd.comp (sP.fanout sA)
  let coef := zAdd.comp ((zAdd.comp ((zMul.comp ((pc i P y).fanout sP)).fanout
      (zMul.comp ((pc (successor.comp i) Q y).fanout sPA)))).fanout
    (zMul.comp ((zAdd.comp ((pc b' P k).fanout (pc b' Q k))).fanout (zAdd.comp (sPA.fanout sQ)))))
  let extra := (selectByBool zBits).comp ((equal.comp (k.fanout a')).fanout
    (lam.fanout (constant _ zBits 0)))
  let newId := (selectByBool N).comp ((equal.comp (k.fanout b')).fanout (P.fanout x))
  exact newId.fanout (zAdd.comp ((zAdd.comp (l.fanout coef)).fanout extra))

/-- The merge client updates one slot. -/
theorem mergeClient_run (i P Q b' a' : ℕ) (sP sQ sA lam : ZMod 2) (k : ℕ) (e : ℕ × ZMod 2) :
    mergeClient.run ((((i, P), (Q, b')), (a', ((sP, sQ), (sA, lam)))), (k, e)) =
      (if k = b' then P else e.1, e.2 + mergeCoefL i P Q b' k e.1 sP sQ sA + (if k = a' then lam else 0)) := by
  simp [mergeClient, posCoefProgram_run, ins2Program_run, mergeCoefL]

/-- A cap joining two arcs. -/
def capMergeProgram : Program (CState m × MoveCode m) (CState m) (stepBits m) (cstateBits m) := by
  let X := stepBits m
  let i := pPos m
  let I := idAt i
  let Q := idAt (pPos1 (m := m))
  let pI := partnerAt i
  let pI1 := partnerAt (pPos1 (m := m))
  let a' := del2Program.comp (i.fanout pI)
  let b' := del2Program.comp (i.fanout pI1)
  let sP := shiftAt I
  let sQ := shiftAt Q
  let xa := idAt (ins2Program.comp (i.fanout a'))
  let xb := idAt (ins2Program.comp (i.fanout b'))
  let dA := mergeDProgram.comp (((i.fanout I).fanout (Q.fanout b')).fanout (a'.fanout xa))
  let dB := mergeDProgram.comp (((i.fanout I).fanout (Q.fanout b')).fanout (b'.fanout xb))
  let one := constant X zBits 1
  let sR := zAdd.comp ((zAdd.comp (sP.fanout (pShiftA m))).fanout sQ)
  let tailPQ := (selectByBool zBits).comp ((lessThan.comp (I.fanout Q)).fanout
    ((zAdd.comp (one.fanout (pShiftA m))).fanout (constant X zBits 0)))
  let lam := zAdd.comp ((zAdd.comp ((zAdd.comp ((zAdd.comp (dA.fanout (zMul.comp (dB.fanout
    (zAdd.comp (one.fanout sR)))))).fanout (linAt i))).fanout (linAt (pPos1 (m := m))))).fanout tailPQ)
  let ret := ((i.fanout I).fanout (Q.fanout b')).fanout (a'.fanout ((sP.fanout sQ).fanout
    ((pShiftA m).fanout lam)))
  let S := (indexedRetainedWordRow mergeClient).comp (ret.fanout
    ((eraseTwoProgram slotBits).comp (i.fanout (pSlots m))))
  let wI := wordAt I
  let wJ := wordAt Q
  let wP := (selectByBool (wordBits m)).comp ((lessThan.comp (pI.fanout i)).fanout
    (wI.fanout (flipWordProgram.comp wI)))
  let wQ := (selectByBool (wordBits m)).comp ((lessThan.comp ((pPos1 (m := m)).fanout pI1)).fanout
    (wJ.fanout (flipWordProgram.comp wJ)))
  let Cw := (appendFramedList (letterBits m)).comp (wQ.fanout ((consFramedList (letterBits m)).comp
    ((pLetterAs false).fanout wP)))
  let Cw' := (selectByBool (wordBits m)).comp ((lessThan.comp (pI.fanout pI1)).fanout
    (Cw.fanout (flipWordProgram.comp Cw)))
  let A1 := (setFramedList (arcBits m)).comp ((I.fanout (Cw'.fanout sR)).fanout (pArcs m))
  let A := (setFramedList (arcBits m)).comp ((Q.fanout (constant X (arcBits m) ([], 0))).fanout A1)
  let tailK := (selectByBool zBits).comp ((lessThan.comp (I.fanout Q)).fanout
    ((zAdd.comp (sP.fanout (zMul.comp (sP.fanout (pShiftA m))))).fanout (constant X zBits 0)))
  let k := zAdd.comp ((zAdd.comp ((zAdd.comp ((pConst m).fanout (zMul.comp ((linAt i).fanout sP)))).fanout
    (zMul.comp ((linAt (pPos1 (m := m))).fanout (zAdd.comp (sP.fanout (pShiftA m))))))).fanout tailK)
  exact mkState S A (pCurves m) k

/-- The cap merge program performs the list step for non-partner legs. -/
theorem capMergeProgram_run (c : CState m) (μ : MoveCode m) (hq : ¬ partnerOf c.1 μ.2.1 = μ.2.1 + 1) :
    capMergeProgram.run (c, μ) = c.stepL (d := 1) (.cap μ.2.1 μ.2.2.1, μ.2.2.2) := by
  have hq' : ¬ c.view.partner μ.2.1 = μ.2.1 + 1 := hq
  simp only [CState.stepL, hq', ↓reduceIte, mergeLam_eq]
  simp [capMergeProgram, mergeClient_run, mergeDProgram_run, ins2Program_run, del2Program_run,
    partnerAt_run, eraseTwoProgram_run, eraseTwo, CState.view, SymState.wordP, SymState.wordQ, lamL]

end Candidates

/-! ## The client of one step -/

section Client

/-- **The client of one step**: the candidate of the move's kind. -/
def stepClient : Program (CState m × MoveCode m) (CState m) (stepBits m) (cstateBits m) := by
  let B := boolBitEncoding
  let kindIs := fun (n : Fin 4) => (ofFiniteDomain (finBitEncoding 4) B fun k => decide (k = n)).comp (pKind m)
  let closed := equal.comp ((partnerAt (pPos m)).fanout (pPos1 (m := m)))
  let cross := (selectByBool (cstateBits m)).comp (closed.fanout (crossSameProgram.fanout crossNeProgram))
  let cap := (selectByBool (cstateBits m)).comp (closed.fanout (capCloseProgram.fanout capMergeProgram))
  exact (selectByBool (cstateBits m)).comp ((kindIs 0).fanout (cross.fanout
    ((selectByBool (cstateBits m)).comp ((kindIs 1).fanout (matProgram.fanout
      ((selectByBool (cstateBits m)).comp ((kindIs 2).fanout (cupProgram.fanout cap))))))))

/-- The step client performs one list step. -/
theorem stepClient_run (c : CState m) (μ : MoveCode m) :
    stepClient.run (c, μ) = c.stepL (d := 1) μ.decode := by
  obtain ⟨kind, i, a, sA⟩ := μ
  fin_cases kind
  · by_cases hq : partnerOf c.1 i = i + 1
    · have hv : c.view.partner i = i + 1 := hq
      simp [stepClient, MoveCode.decode, partnerAt_run, hq, crossSameProgram_run, CState.stepL, hv]
    · have hv : ¬ c.view.partner i = i + 1 := hq
      simp [stepClient, MoveCode.decode, partnerAt_run, hq, crossNeProgram_run, CState.stepL, hv]
  · simp [stepClient, MoveCode.decode, matProgram_run]
  · simp [stepClient, MoveCode.decode, cupProgram_run]
  · by_cases hq : partnerOf c.1 i = i + 1
    · have hv : c.view.partner i = i + 1 := hq
      simp [stepClient, MoveCode.decode, partnerAt_run, hq, capCloseProgram_run, CState.stepL, hv]
    · simp [stepClient, MoveCode.decode, partnerAt_run, hq, capMergeProgram_run c (3, i, a, sA) hq]

end Client


end Strand

end SymPlGH.Evaluation.Ordinary.TypedRecord
