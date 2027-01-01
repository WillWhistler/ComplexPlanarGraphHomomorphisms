module

public import SymPlGH.Bridge.Palette.PaletteOperatorFamily
public import SymPlGH.Core.PositiveMatrixWordClosure
public import SymPlGH.Diagram.OrderedGadgetBoundedLabelSize

/-!
# Actual gadgets for positive operator words

A word in admitted square gadgets is represented by a single admitted
planar gadget. Its matrix is the positive product in the same order as
`positiveMatrixWord`. This construction only uses actual composition;
it does not add inverses or pass to a linear span.
-/

@[expose] public section

namespace SymPlGH.Diagram.OrderedGadget

open SymPlGH

variable {F A : Type} [Field F] {d : ℕ}

/-- The physical square gadget represented by a positive word of
admitted generators. The empty word is the actual identity strand row. -/
def RectangularGadgetClass.positiveWordActual
    (C : RectangularGadgetClass F d) (width : ℕ)
    (generators : A → {gadget : OrderedGadget F d (width + width) //
      gadget ∈ C.allowed width width}) :
    List A → {gadget : OrderedGadget F d (width + width) //
      gadget ∈ C.allowed width width}
  | [] => ⟨identity F d width, C.identity_mem width⟩
  | a :: word =>
      let prior := C.positiveWordActual width generators word
      ⟨prior.1.rectangularVerticalCompose (generators a).1,
        C.compose_mem prior.2 (generators a).2⟩

/-- Reading the constructed physical gadget gives the corresponding
positive matrix word, with no projectivization or scalar ambiguity. -/
theorem RectangularGadgetClass.positiveWordActual_matrix
    (C : RectangularGadgetClass F d) (width : ℕ)
    (generators : A → {gadget : OrderedGadget F d (width + width) //
      gadget ∈ C.allowed width width}) (word : List A) :
    (C.positiveWordActual width generators word).1.rectangularOperatorMatrix =
      positiveMatrixWord
        (fun a => (generators a).1.rectangularOperatorMatrix) word := by
  classical
  induction word with
  | nil =>
      change (identity F d width).rectangularOperatorMatrix = 1
      rw [rectangularOperatorMatrix_square, operatorMatrix_identity]
  | cons a word ih =>
      change
        ((C.positiveWordActual width generators word).1.rectangularVerticalCompose
          (generators a).1).rectangularOperatorMatrix = _
      rw [rectangularOperatorMatrix_rectangularVerticalCompose, ih]
      rfl

/-- The word construction adds no vertices beyond its generator
gadgets; the initial identity uses four structural items per strand. -/
theorem RectangularGadgetClass.positiveWordActual_itemCount_le
    (C : RectangularGadgetClass F d) (width : ℕ)
    (generators : A → {gadget : OrderedGadget F d (width + width) //
      gadget ∈ C.allowed width width}) (word : List A) :
    (C.positiveWordActual width generators word).1.itemCount ≤
      4 * width +
        (word.map fun a => (generators a).1.itemCount).sum := by
  induction word with
  | nil =>
      simpa only [positiveWordActual, List.map_nil, List.sum_nil,
        Nat.add_zero] using identity_itemCount F d width |>.le
  | cons a word ih =>
      have hcompose := itemCount_rectangularVerticalCompose_add_three_mul_le
        (C.positiveWordActual width generators word).1 (generators a).1
      change
        ((C.positiveWordActual width generators word).1.rectangularVerticalCompose
          (generators a).1).itemCount + 3 * width ≤
        (C.positiveWordActual width generators word).1.itemCount +
          (generators a).1.itemCount at hcompose
      change
        ((C.positiveWordActual width generators word).1.rectangularVerticalCompose
          (generators a).1).itemCount ≤
        4 * width +
          ((a :: word).map fun a => (generators a).1.itemCount).sum
      simp only [List.map_cons, List.sum_cons]
      omega

/-- For uniformly bounded actual generators, structural size grows
linearly in the length of the positive word. -/
theorem RectangularGadgetClass.positiveWordActual_itemCount_le_uniform
    (C : RectangularGadgetClass F d) (width : ℕ)
    (generators : A → {gadget : OrderedGadget F d (width + width) //
      gadget ∈ C.allowed width width}) (word : List A)
    (generatorBound : ℕ)
    (hgenerators : ∀ a, (generators a).1.itemCount ≤ generatorBound) :
    (C.positiveWordActual width generators word).1.itemCount ≤
      4 * width + word.length * generatorBound := by
  have hsum :
      (word.map fun a => (generators a).1.itemCount).sum ≤
        word.length * generatorBound := by
    induction word with
    | nil => simp
    | cons a word ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons,
          Nat.succ_eq_add_one, add_mul, one_mul]
        have ha := hgenerators a
        omega
  exact (C.positiveWordActual_itemCount_le width generators word).trans
    (Nat.add_le_add_left hsum _)

end SymPlGH.Diagram.OrderedGadget
