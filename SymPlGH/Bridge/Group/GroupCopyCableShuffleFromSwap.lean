module

public import SymPlGH.Bridge.Group.GroupCopyCableShuffle
public import SymPlGH.Bridge.PaletteActual.PaletteActualSwapWordProgram
public import SymPlGH.Bridge.PaletteActual.PaletteActualSwapPermutationRoute
public import SymPlGH.Core.AdjacentTranspositionQuadraticWord

/-!
# A bounded actual cable shuffle from a constant-weight crossing

A physical two-wire crossing with a single known nonzero scalar gives
all adjacent placements. A finite adjacent word routes the interleaved
copy outputs into two blocks. The word's scalar is its crossing scalar
to the word length, and its physical item count has an explicit bound.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Core

variable {F : Type} [Field F] {d : ℕ}

omit [Field F] in
/-- A constant amplitude takes its constant value. -/
theorem AdjacentCableSlot.amplitude_constant
    {width : ℕ} (slot : AdjacentCableSlot width)
    (scalar : F) (input : Fin width → Domain d) :
    slot.amplitude (fun _ _ => scalar) input = scalar := by
  cases slot with
  | mk left right hwidth =>
      cases hwidth
      rfl

/-- With a constant scalar, the amplitude of an adjacent swap word is the scalar raised to the
    length of the word. -/
theorem adjacentWordAmplitude_constant
    {width : ℕ} (scalar : F)
    (word : List (AdjacentCableSlot width))
    (input : Fin width → Domain d) :
    adjacentWordAmplitude (fun _ _ => scalar) word input =
      scalar ^ word.length := by
  induction word generalizing input with
  | nil => simp [adjacentWordAmplitude]
  | cons slot rest ih =>
      change adjacentWordAmplitude (fun _ _ => scalar) rest
        (slot.assignment input) *
          slot.amplitude (fun _ _ => scalar) input = _
      rw [
        slot.amplitude_constant, ih, List.length_cons, pow_succ]

/-- At positive cable width, a single physical constant-weight swap
supplies an actual grouping route. The selected word is at most
quadratic, and the route's scalar and generator-size bound are retained.
The finite generator table is selected once for the fixed width. -/
theorem exists_actualCableCopyShuffle_succ
    (palette : Palette F d) (swapScalar : Fˣ)
    (hswap : weightedSwapMatrix (fun _ _ => (swapScalar : F)) ∈
      actualRectangularValues palette 2 2)
    (width : ℕ) :
    ∃ shuffle : ActualCableCopyShuffle palette (width + 1),
      ∃ wordLength generatorBound : ℕ,
        wordLength ≤ ((width + 1) + width + 1) *
          (2 * ((width + 1) + width) + 1) ∧
        shuffle.scalar = swapScalar ^ wordLength ∧
        shuffle.code.itemCount ≤
          4 * ((width + 1) + (width + 1)) +
            wordLength * generatorBound := by
  classical
  let n := (width + 1) + width
  let permutation := cableCopyOutputShuffle (width + 1)
  obtain ⟨word, hword, hlength⟩ :=
    exists_adjacentTranspositionQuadraticWord n permutation
  have hgenerator (i : Fin n) :
      ∃ gadget :
          {gadget : OrderedGadget F d ((n + 1) + (n + 1)) //
            gadget ∈ (paletteRectangularGadgetClass palette).allowed
              (n + 1) (n + 1)},
        gadget.val.rectangularOperatorMatrix =
          (adjacentSlotOfFin n i).matrix
            (fun _ _ => (swapScalar : F)) := by
    obtain ⟨gadget, hactual, hvalue⟩ :=
      (mem_actualRectangularValues_iff palette (n + 1) (n + 1) _).mp
        ((adjacentSlotOfFin n i).matrix_actual palette
          (fun _ _ => (swapScalar : F)) hswap)
    exact ⟨⟨gadget, hactual⟩, hvalue⟩
  let generator (i : Fin n) := Classical.choose (hgenerator i)
  let resources : ActualAdjacentSwapWordResources palette (n + 1)
      (Fin n) (fun _ _ => (swapScalar : F)) := {
    slot := adjacentSlotOfFin n
    generator := generator
    matrix := fun i => Classical.choose_spec (hgenerator i)
  }
  let route := resources.word word.reverse
  have hmatrix (row column : Fin (n + 1) → Domain d) :
      route.val.rectangularOperatorMatrix row column =
        if row = column ∘ permutation
        then (swapScalar : F) ^ word.length else 0 := by
    change (resources.word word.reverse).val.rectangularOperatorMatrix
      row column = _
    rw [resources.word_reverse_matrix,
      adjacentWordMatrix_apply,
      adjacentWordAssignment_fin_slots, hword,
      adjacentWordAmplitude_constant]
    simp
  let bound := Finset.univ.sup
    (fun i : Fin n => (generator i).val.itemCount)
  have hbound (i : Fin n) :
      (generator i).val.itemCount ≤ bound := by
    dsimp [bound]
    exact Finset.le_sup
      (f := fun j : Fin n => (generator j).val.itemCount)
      (Finset.mem_univ i)
  have hsize : route.val.itemCount ≤
      4 * (n + 1) + word.length * bound := by
    change ((paletteRectangularGadgetClass palette).positiveWordActual
      (n + 1) resources.generator word.reverse).val.itemCount ≤ _
    simpa only [List.length_reverse] using
      (paletteRectangularGadgetClass palette).positiveWordActual_itemCount_le_uniform
        (n + 1) resources.generator word.reverse bound hbound
  refine ⟨{
    code := route.val
    actual := route.property
    scalar := swapScalar ^ word.length
    table := hmatrix
  }, word.length, bound, hlength, rfl, ?_⟩
  exact hsize

/-- Empty cables need no crossings. -/
def actualCableCopyShuffleZero (palette : Palette F d) :
    ActualCableCopyShuffle palette 0 where
  code := OrderedGadget.identity F d 0
  actual := (paletteRectangularGadgetClass palette).identity_mem 0
  scalar := 1
  table := by
    intro row column
    have hrow : row = column ∘ cableCopyOutputShuffle 0 := by
      funext index
      exact Fin.elim0 index
    have hsame : row = column := by
      funext index
      exact Fin.elim0 index
    rw [OrderedGadget.rectangularOperatorMatrix_square,
      OrderedGadget.operatorMatrix_identity]
    rw [Matrix.one_apply, ite_eq_left hsame, ite_eq_left hrow]
    simp

/-- The cable shuffle of width zero has no items. -/
@[simp] theorem actualCableCopyShuffle_zero_itemCount
    (palette : Palette F d) :
    (actualCableCopyShuffleZero palette).code.itemCount = 0 := by
  simp [actualCableCopyShuffleZero]

/-- A physical constant-weight crossing yields a grouped output route
at every cable width, including width zero, with explicit quadratic word
length and a finite size bound for the chosen adjacent generators. -/
theorem exists_actualCableCopyShuffle
    (palette : Palette F d) (swapScalar : Fˣ)
    (hswap : weightedSwapMatrix (fun _ _ => (swapScalar : F)) ∈
      actualRectangularValues palette 2 2)
    (width : ℕ) :
    ∃ shuffle : ActualCableCopyShuffle palette width,
      ∃ wordLength generatorBound : ℕ,
        wordLength ≤ (width + width) * (2 * (width + width) + 1) ∧
        shuffle.scalar = swapScalar ^ wordLength ∧
        shuffle.code.itemCount ≤
          4 * (width + width) + wordLength * generatorBound := by
  cases width with
  | zero =>
      refine ⟨actualCableCopyShuffleZero palette, 0, 0, ?_,
        by simp [actualCableCopyShuffleZero], ?_⟩
      · simp
      · simp
  | succ width =>
      obtain ⟨shuffle, wordLength, generatorBound,
          hlength, hscalar, hsize⟩ :=
        exists_actualCableCopyShuffle_succ palette swapScalar
          hswap width
      have hcount : (width + 1) + width + 1 =
          (width + 1) + (width + 1) := by omega
      exact ⟨shuffle, wordLength, generatorBound,
        by
          rw [← hcount]
          exact hlength.trans
            (Nat.mul_le_mul_left _ (by omega)),
        hscalar, hsize⟩

end SymPlGH.Bridge
