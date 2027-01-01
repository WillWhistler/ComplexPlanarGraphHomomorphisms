module

public import SymPlGH.Bridge.Palette.PaletteMixedBoundarySwapLast

/-!
# Exact value of a physical adjacent swap on a mixed boundary

The two legal palette closures from `PaletteMixedBoundarySwapLast` are
aligned here with the rectangular middle fold, so its checked matrix
evaluation can be used without assuming any algebraic crossing is an
actual palette gadget.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget

variable {F : Type} [Field F] {d : ℕ}

private theorem gadget_relabelColour
    {palette : Palette F d} {n : ℕ}
    {word newWord : Fin n → Bool}
    (diagram : PaletteFormalBoundary palette word)
    (h : word = newWord) :
    (diagram.relabelColour h).gadget = diagram.gadget := by
  cases h
  rfl

private theorem gadget_castPortCount
    {palette : Palette F d} {m n : ℕ}
    {word : Fin m → Bool}
    (diagram : PaletteFormalBoundary palette word)
    (h : m = n) :
    (diagram.castPortCount h).gadget =
      diagram.gadget.castPortCount h := rfl

private theorem gadget_juxtapose
    {palette : Palette F d} {m n : ℕ}
    {firstWord : Fin m → Bool} {secondWord : Fin n → Bool}
    (first : PaletteFormalBoundary palette firstWord)
    (second : PaletteFormalBoundary palette secondWord) :
    (first.juxtapose second).gadget =
      first.gadget.juxtapose second.gadget := rfl

private theorem gadget_closeMiddleCanonical
    {palette : Palette F d} {a b : ℕ}
    {word : Fin ((a + b) + 2) → Bool}
    (diagram : PaletteFormalBoundary palette word)
    (ha : 0 < a)
    (hcolour : word (middlePairFirst a b) ≠
      word (middlePairSecond a b)) :
    (diagram.closeMiddleCanonical ha hcolour).gadget =
      diagram.gadget.closePair
        (middlePairFirst a b) (middlePairSecond a b)
        (middlePair_distinct a b) := by
  unfold PaletteFormalBoundary.closeMiddleCanonical
    PaletteFormalBoundary.closeAdjacentCanonical
  rw [gadget_relabelColour]
  rfl

theorem first_middle_colour
    {n : ℕ} (word : Fin (n + 2) → Bool) (side : Bool)
    (hlast : word ⟨n + 1, by omega⟩ = side)
    (hcount : ((n + 2) + (2 + 2)) = n + 2 + 2 + 2) :
    (Fin.append word (mixedSwapWord side) ∘ Fin.cast hcount.symm)
        (middlePairFirst (n + 1) 3) ≠
      (Fin.append word (mixedSwapWord side) ∘ Fin.cast hcount.symm)
        (middlePairSecond (n + 1) 3) := by
  have hidx1 : Fin.cast hcount.symm (middlePairFirst (n + 1) 3) =
      Fin.castAdd 4 (⟨n + 1, by omega⟩ : Fin (n + 2)) := Fin.ext rfl
  have hidx2 : Fin.cast hcount.symm (middlePairSecond (n + 1) 3) =
      Fin.natAdd (n + 2) (0 : Fin 4) := Fin.ext rfl
  simp only [Function.comp_apply, hidx1, hidx2,
    Fin.append_left, Fin.append_right]
  change word ⟨n + 1, by omega⟩ ≠ !side
  rw [hlast]
  cases side <;> decide

/-- Align the physical juxtaposition with the four-block arity used
by the rectangular middle fold. -/
def mixedSwapInitial
    {palette : Palette F d} {n : ℕ}
    {word : Fin (n + 2) → Bool}
    (host : PaletteFormalBoundary palette word)
    (side : Bool) (swap : ActualMixedUnitSwap palette side) :
    PaletteFormalBoundary palette
      (Fin.append word (mixedSwapWord side) ∘
        Fin.cast (show ((n + 2) + (2 + 2)) = n + 2 + 2 + 2 by omega).symm) :=
  (host.juxtapose swap.diagram).castPortCount (by omega)

def mixedSwapStepOne
    {palette : Palette F d} {n : ℕ}
    {word : Fin (n + 2) → Bool}
    (host : PaletteFormalBoundary palette word)
    (side : Bool) (swap : ActualMixedUnitSwap palette side)
    (hlast : word ⟨n + 1, by omega⟩ = side) :=
  ((mixedSwapInitial host side swap).closeMiddleCanonical
      (a := n + 1) (b := 3) (by omega)
      (first_middle_colour word side hlast (by omega))).castPortCount
        (show (n + 1) + 3 = n + 1 + 1 + 2 by omega)

theorem second_middle_colour
    {palette : Palette F d} {n : ℕ}
    {word : Fin (n + 2) → Bool}
    (host : PaletteFormalBoundary palette word)
    (side : Bool) (swap : ActualMixedUnitSwap palette side)
    (hfirst : word ⟨n, by omega⟩ = side)
    (hlast : word ⟨n + 1, by omega⟩ = side) :
    (mixedSwapStepOne host side swap hlast).cert.typedColour
        (middlePairFirst n 2) ≠
      (mixedSwapStepOne host side swap hlast).cert.typedColour
        (middlePairSecond n 2) := by
  let step1 := mixedSwapStepOne host side swap hlast
  rw [step1.word]
  simp only [Function.comp_apply]
  rw [deleteBoundaryWord_middlePair (n + 1) 3,
    deleteBoundaryWord_middlePair (n + 1) 3]
  let hc0 : ((n + 2) + (2 + 2)) = n + 2 + 2 + 2 := by omega
  let hc1 : (n + 1) + 3 = n + 1 + 1 + 2 := by omega
  have hidx1 : Fin.cast hc0.symm
      (middlePairExpanded (n + 1) 3
        (Fin.cast hc1.symm (middlePairFirst n 2))) =
      Fin.castAdd 4 (⟨n, by omega⟩ : Fin (n + 2)) := Fin.ext (by
    simp [middlePairExpanded, middlePairFirst])
  have hidx2 : Fin.cast hc0.symm
      (middlePairExpanded (n + 1) 3
        (Fin.cast hc1.symm (middlePairSecond n 2))) =
      Fin.natAdd (n + 2) (1 : Fin 4) := Fin.ext (by
    simp [middlePairExpanded, middlePairSecond])
  simp only [Function.comp_apply]
  rw [hidx1, hidx2, Fin.append_left, Fin.append_right]
  change word ⟨n, by omega⟩ ≠ !side
  rw [hfirst]
  cases side <;> decide

set_option backward.proofsInPublic true in
/-- The second nested physical closure and final arity cast are
definitionally aligned with the two-step rectangular middle fold. -/
def mixedSwapStepTwo
    {palette : Palette F d} {n : ℕ}
    {word : Fin (n + 2) → Bool}
    (host : PaletteFormalBoundary palette word)
    (hn : 0 < n) (side : Bool)
    (swap : ActualMixedUnitSwap palette side)
    (hfirst : word ⟨n, by omega⟩ = side)
    (hlast : word ⟨n + 1, by omega⟩ = side) := by
  let step1 := mixedSwapStepOne host side swap hlast
  have hcolour :
      (PaletteFormalBoundary.deleteBoundaryWord
          (Fin.append word (mixedSwapWord side) ∘
            Fin.cast (show ((n + 2) + (2 + 2)) = n + 2 + 2 + 2 by omega).symm)
          (middlePairFirst (n + 1) 3)
          (middlePairSecond (n + 1) 3)
          (middlePair_distinct (n + 1) 3) ∘
        Fin.cast (show (n + 1) + 3 = n + 1 + 1 + 2 by omega).symm)
          (middlePairFirst n 2) ≠
        (PaletteFormalBoundary.deleteBoundaryWord
          (Fin.append word (mixedSwapWord side) ∘
            Fin.cast (show ((n + 2) + (2 + 2)) = n + 2 + 2 + 2 by omega).symm)
          (middlePairFirst (n + 1) 3)
          (middlePairSecond (n + 1) 3)
          (middlePair_distinct (n + 1) 3) ∘
        Fin.cast (show (n + 1) + 3 = n + 1 + 1 + 2 by omega).symm)
          (middlePairSecond n 2) := by
    have h := second_middle_colour host side swap hfirst hlast
    rw [step1.word] at h
    exact h
  exact (step1.closeMiddleCanonical (a := n) (b := 2) hn hcolour).castPortCount
    (show n + 2 = n + 0 + 0 + 2 by omega)

private theorem mixedSwapStepTwo_gadget
    {palette : Palette F d} {n : ℕ}
    {word : Fin (n + 2) → Bool}
    (host : PaletteFormalBoundary palette word)
    (hn : 0 < n) (side : Bool)
    (swap : ActualMixedUnitSwap palette side)
    (hfirst : word ⟨n, by omega⟩ = side)
    (hlast : word ⟨n + 1, by omega⟩ = side) :
    (mixedSwapStepTwo host hn side swap hfirst hlast).gadget =
      host.gadget.rectangularVerticalCompose swap.diagram.gadget := by
  unfold mixedSwapStepTwo
  simp only [gadget_castPortCount, gadget_closeMiddleCanonical]
  unfold mixedSwapStepOne mixedSwapInitial
  simp only [gadget_castPortCount, gadget_closeMiddleCanonical,
    gadget_juxtapose]
  unfold OrderedGadget.rectangularVerticalCompose
    OrderedGadget.middleFold OrderedGadget.middleStep
  dsimp only [OrderedGadget.middleFold, OrderedGadget.middleStep]
  rfl

theorem mixedSwapStepTwo_word
    {palette : Palette F d} {n : ℕ}
    {word : Fin (n + 2) → Bool}
    (host : PaletteFormalBoundary palette word)
    (hn : 0 < n) (side : Bool)
    (swap : ActualMixedUnitSwap palette side)
    (hfirst : word ⟨n, by omega⟩ = side)
    (hlast : word ⟨n + 1, by omega⟩ = side) :
    (mixedSwapStepTwo host hn side swap hfirst hlast).cert.typedColour =
      word := by
  rw [(mixedSwapStepTwo host hn side swap hfirst hlast).word]
  funext i
  have hraw := congrFun
    (swapLast_deleted_word word side hfirst hlast) i
  rw [deleteBoundaryWord_middlePair n 2,
    deleteBoundaryWord_middlePair (n + 1) 3] at hraw
  simp only [Function.comp_apply]
  rw [deleteBoundaryWord_middlePair n 2]
  simp only [Function.comp_apply]
  rw [deleteBoundaryWord_middlePair (n + 1) 3]
  simp only [Function.comp_apply]
  have hidx :
      Fin.cast (show ((n + 2) + (2 + 2)) = n + 2 + 2 + 2 by omega).symm
        (middlePairExpanded (n + 1) 3
          (Fin.cast (show (n + 1) + 3 = n + 1 + 1 + 2 by omega).symm
            (middlePairExpanded n 2
              (Fin.cast (show n + 2 = n + 0 + 0 + 2 by omega).symm i)))) =
        middlePairExpanded (n + 1) 3 (middlePairExpanded n 2 i) := by
    apply Fin.ext
    by_cases hi : i.val < n
    · simp [middlePairExpanded, hi,
        show i.val < n + 1 by omega]
    · simp [middlePairExpanded, hi,
        show ¬ i.val + 2 < n + 1 by omega]
  rw [hidx]
  exact hraw

/-- Swap the final two numerical ports, leaving the initial `n`
assignment coordinates unchanged. -/
def swapLastAssignment (n : ℕ)
    (assignment : Fin (n + 2) → Domain d) :
    Fin (n + 2) → Domain d :=
  rectangularOperatorAssignment n 2
    (rectangularOperatorRow n 2 assignment ∘ Fin.revPerm)
    (rectangularOperatorColumn n 2 assignment)

/-- Swapping the last two entries of an assignment exchanges its values at `n` and `n + 1` and
    keeps the others. -/
theorem swapLastAssignment_apply
    (n : ℕ) (assignment : Fin (n + 2) → Domain d)
    (i : Fin (n + 2)) :
    swapLastAssignment n assignment i =
      if _h : i.val = n then assignment ⟨n + 1, by omega⟩
      else if i.val = n + 1 then assignment ⟨n, by omega⟩
      else assignment i := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · have h0 : (Fin.castAdd 2 j).val ≠ n := by
      simp only [Fin.val_castAdd]
      omega
    have h1 : (Fin.castAdd 2 j).val ≠ n + 1 := by
      simp only [Fin.val_castAdd]
      omega
    simp only [dite_eq_right h0, ite_eq_right h1]
    exact rectangularOperatorAssignment_column n 2
      (rectangularOperatorRow n 2 assignment ∘ Fin.revPerm)
      (rectangularOperatorColumn n 2 assignment) j
  · fin_cases j
    · have h0 : (Fin.natAdd n (0 : Fin 2)).val = n := rfl
      simp [swapLastAssignment, rectangularOperatorAssignment,
        rectangularOperatorRow, rectangularOperatorColumn]
      congr 1
    · have h0 : (Fin.natAdd n (1 : Fin 2)).val ≠ n := by simp
      have h1 : (Fin.natAdd n (1 : Fin 2)).val = n + 1 := rfl
      simp [swapLastAssignment, rectangularOperatorAssignment,
        rectangularOperatorRow, rectangularOperatorColumn]
      congr 1

/-- Read the supplied actual swap through the rectangular operator
convention: it forces the middle assignment to be the reversed output
row, with coefficient exactly one. -/
private theorem actualMixedUnitSwap_rectangular_table
    {palette : Palette F d} {side : Bool}
    (swap : ActualMixedUnitSwap palette side)
    (row middle : Fin 2 → Domain d) :
    swap.diagram.sourceValue
        (rectangularOperatorAssignment 2 2 row middle) =
      if middle = row ∘ Fin.revPerm then 1 else 0 := by
  rw [swap.table]
  have hA0 : (rectangularOperatorAssignment 2 2 row middle) 0 =
      middle 0 := by
    simpa using rectangularOperatorAssignment_column 2 2 row middle (0 : Fin 2)
  have hA1 : (rectangularOperatorAssignment 2 2 row middle) 1 =
      middle 1 := by
    simpa using rectangularOperatorAssignment_column 2 2 row middle (1 : Fin 2)
  have hA2 : (rectangularOperatorAssignment 2 2 row middle) 2 =
      row 1 := by
    simpa using rectangularOperatorAssignment_row 2 2 row middle (1 : Fin 2)
  have hA3 : (rectangularOperatorAssignment 2 2 row middle) 3 =
      row 0 := by
    simpa using rectangularOperatorAssignment_row 2 2 row middle (0 : Fin 2)
  rw [hA0, hA1, hA2, hA3]
  have hiff :
      middle 0 = row 1 ∧ middle 1 = row 0 ↔
      middle = row ∘ Fin.revPerm := by
    constructor
    · rintro ⟨h0, h1⟩
      funext i
      fin_cases i
      · simpa using h0
      · simpa using h1
    · intro h
      constructor
      · have h0 := congrFun h (0 : Fin 2)
        simpa using h0
      · have h1 := congrFun h (1 : Fin 2)
        simpa using h1
  simp only [hiff]

private theorem evaluate_middleFold_actual_swap
    {palette : Palette F d} {n : ℕ}
    {word : Fin (n + 2) → Bool}
    (host : PaletteFormalBoundary palette word)
    (side : Bool) (swap : ActualMixedUnitSwap palette side)
    (assignment : Fin (n + 2) → Domain d) :
    (host.gadget.rectangularVerticalCompose swap.diagram.gadget).evaluate
        assignment =
      host.sourceValue (swapLastAssignment n assignment) := by
  let row := rectangularOperatorRow n 2 assignment
  let column := rectangularOperatorColumn n 2 assignment
  have hsplit : rectangularOperatorAssignment n 2 row column =
      assignment := rectangularOperatorAssignment_split n 2 assignment
  conv_lhs => rw [← hsplit]
  rw [OrderedGadget.evaluate_rectangularVerticalCompose_operator]
  have hterm (middle : Fin 2 → Domain d) :
      swap.diagram.gadget.evaluate
          (rectangularOperatorAssignment 2 2 row middle) =
        if middle = row ∘ Fin.revPerm then 1 else 0 :=
    actualMixedUnitSwap_rectangular_table swap row middle
  simp_rw [hterm]
  simp [swapLastAssignment, row, column,
    PaletteFormalBoundary.sourceValue]

/-- The middle-fold realization is an actual mixed-colour palette
diagram, with precisely the source's original typed boundary word. -/
def PaletteFormalBoundary.swapLastAtWordExact
    {palette : Palette F d} {n : ℕ}
    {word : Fin (n + 2) → Bool}
    (host : PaletteFormalBoundary palette word)
    (hn : 0 < n) (side : Bool)
    (swap : ActualMixedUnitSwap palette side)
    (hfirst : word ⟨n, by omega⟩ = side)
    (hlast : word ⟨n + 1, by omega⟩ = side) :
    PaletteFormalBoundary palette word := by
  let step2 := mixedSwapStepTwo host hn side swap hfirst hlast
  have hword : step2.cert.typedColour = word :=
    mixedSwapStepTwo_word host hn side swap hfirst hlast
  exact step2.relabelColour (step2.word.symm.trans hword)

/-- The physical last-pair swap is the rectangular composition of
the host with the supplied actual swap gadget. -/
theorem swapLastAtWordExact_gadget
    {palette : Palette F d} {n : ℕ}
    {word : Fin (n + 2) → Bool}
    (host : PaletteFormalBoundary palette word)
    (hn : 0 < n) (side : Bool)
    (swap : ActualMixedUnitSwap palette side)
    (hfirst : word ⟨n, by omega⟩ = side)
    (hlast : word ⟨n + 1, by omega⟩ = side) :
    (host.swapLastAtWordExact hn side swap hfirst hlast).gadget =
      host.gadget.rectangularVerticalCompose swap.diagram.gadget := by
  unfold PaletteFormalBoundary.swapLastAtWordExact
  rw [gadget_relabelColour]
  exact mixedSwapStepTwo_gadget host hn side swap hfirst hlast

/-- Exact adjacent port-transposition law for an actual unit swap
attached to a mixed-colour host. The only geometric premises are the
same-shore selected pair and one earlier boundary port. -/
theorem PaletteFormalBoundary.sourceValue_swapLastAtWordExact
    {palette : Palette F d} {n : ℕ}
    {word : Fin (n + 2) → Bool}
    (host : PaletteFormalBoundary palette word)
    (hn : 0 < n) (side : Bool)
    (swap : ActualMixedUnitSwap palette side)
    (hfirst : word ⟨n, by omega⟩ = side)
    (hlast : word ⟨n + 1, by omega⟩ = side)
    (assignment : Fin (n + 2) → Domain d) :
    (host.swapLastAtWordExact hn side swap hfirst hlast).sourceValue
        assignment =
      host.sourceValue (swapLastAssignment n assignment) := by
  change (host.swapLastAtWordExact hn side swap hfirst hlast).gadget.evaluate
    assignment = _
  rw [swapLastAtWordExact_gadget]
  exact evaluate_middleFold_actual_swap host side swap assignment

end SymPlGH.Bridge
