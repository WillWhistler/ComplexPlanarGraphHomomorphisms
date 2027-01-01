module

public import SymPlGH.Bridge.PaletteActual.PaletteActualAnyWidthAdjacentGeneratorBudget
public import SymPlGH.Bridge.PaletteActual.PaletteActualSwapPermutationRoute

/-!
# Costed actual adjacent words from complete source-paid generator codes

A supplied adjacent-index word is paired positionwise with complete actual
gadget codes at one width. Each erased matrix certificate checks that the
corresponding code realizes the intended weighted crossing. The capped
standard TM2 consumes the complete codes; its exact output matrix is the
weighted adjacent-word matrix with the same chronological order.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Complexity

variable {F : Type} [Field F] {d : ℕ}

/-- A parallel list of complete actual fixed-palette generator codes
realizes the displayed adjacent-index word exactly. -/
def ActualAdjacentCodeWord
    (palette : Palette F d) (n : ℕ)
    (weight : Domain d → Domain d → F)
    (word : List (Fin n))
    (codes : List (ActualPaletteFixedWidthOperator palette (n + 1))) :
    Prop :=
  List.Forall₂
    (fun index code =>
      code.val.operatorMatrix =
        (adjacentSlotOfFin n index).matrix weight)
    word codes

/-- The chronological left fold of a certified code list is exactly the
weighted adjacent matrix word, including all per-crossing amplitudes. -/
theorem actualAdjacentCodeWord_foldl_matrix
    (palette : Palette F d) (n : ℕ)
    (weight : Domain d → Domain d → F)
    (word : List (Fin n))
    (codes : List (ActualPaletteFixedWidthOperator palette (n + 1)))
    (hcodes : ActualAdjacentCodeWord palette n weight word codes)
    (initial : Matrix (Fin (n + 1) → Domain d)
      (Fin (n + 1) → Domain d) F) :
    codes.foldl (fun matrix code =>
        code.val.operatorMatrix * matrix) initial =
      adjacentWordMatrix weight
        (word.map (adjacentSlotOfFin n)) * initial := by
  induction hcodes generalizing initial with
  | nil => simp [adjacentWordMatrix]
  | @cons index code word codes hcode hrest ih =>
      simp only [List.foldl_cons, List.map_cons,
        adjacentWordMatrix]
      rw [ih, hcode, mul_assoc]

end SymPlGH.Bridge
