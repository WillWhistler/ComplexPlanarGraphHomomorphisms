module

public import SymPlGH.Bridge.Palette.PaletteAdjacentGlue
public import SymPlGH.Bridge.Palette.PaletteBoundaryJuxtaposition
public import SymPlGH.Bridge.Palette.PaletteMixedBoundarySwapLast

/-!
# Structural size of palette boundary operations

Word transport and port-count casts preserve the ordered gadget's
item count. Juxtaposition adds counts; an adjacent physical closure
never increases them.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram.OrderedGadget

variable {F : Type} [Field F] {d : ℕ}

/-- Relabelling the colour word does not change the item count. -/
theorem PaletteFormalBoundary.itemCount_relabelColour
    {palette : Palette F d} {n : ℕ}
    {word newWord : Fin n → Bool}
    (diagram : PaletteFormalBoundary palette word)
    (h : word = newWord) :
    (diagram.relabelColour h).gadget.itemCount =
      diagram.gadget.itemCount := by
  cases h
  rfl

/-- Casting the port count does not change the item count. -/
theorem PaletteFormalBoundary.itemCount_castPortCount
    {palette : Palette F d} {m n : ℕ}
    {word : Fin m → Bool}
    (diagram : PaletteFormalBoundary palette word)
    (h : m = n) :
    (diagram.castPortCount h).gadget.itemCount =
      diagram.gadget.itemCount := by
  cases h
  rfl

/-- The item count of a juxtaposition is the sum of the item counts. -/
theorem PaletteFormalBoundary.itemCount_juxtapose
    {palette : Palette F d} {m n : ℕ}
    {firstWord : Fin m → Bool} {secondWord : Fin n → Bool}
    (first : PaletteFormalBoundary palette firstWord)
    (second : PaletteFormalBoundary palette secondWord) :
    (first.juxtapose second).gadget.itemCount =
      first.gadget.itemCount + second.gadget.itemCount :=
  SymPlGH.Diagram.OrderedGadget.itemCount_juxtapose
    first.gadget second.gadget

/-- Closing two adjacent ports does not increase the item count. -/
theorem PaletteFormalBoundary.itemCount_closeAdjacentCanonical_le
    {palette : Palette F d} {n : ℕ}
    {word : Fin n → Bool}
    (diagram : PaletteFormalBoundary palette word)
    (first second third : Fin n)
    (hdistinct : first ≠ second)
    (hthirdFirst : third ≠ first)
    (hthirdSecond : third ≠ second)
    (hfirst : (finRotate n).symm first = third)
    (hsecond : (finRotate n).symm second = first)
    (hcolour : word first ≠ word second) :
    (diagram.closeAdjacentCanonical first second third hdistinct
      hthirdFirst hthirdSecond hfirst hsecond hcolour).gadget.itemCount ≤
        diagram.gadget.itemCount := by
  unfold PaletteFormalBoundary.closeAdjacentCanonical
  rw [PaletteFormalBoundary.itemCount_relabelColour]
  change (diagram.gadget.closePair first second hdistinct).itemCount ≤
    diagram.gadget.itemCount
  have h := diagram.gadget.itemCount_closePair_add_three_le
    first second hdistinct
  omega

/-- Closing a middle adjacent pair does not increase the item count. -/
theorem PaletteFormalBoundary.itemCount_closeMiddleCanonical_le
    {palette : Palette F d} {a b : ℕ}
    {word : Fin ((a+b)+2) → Bool}
    (diagram : PaletteFormalBoundary palette word)
    (ha : 0 < a)
    (hcolour : word (middlePairFirst a b) ≠
      word (middlePairSecond a b)) :
    (diagram.closeMiddleCanonical ha hcolour).gadget.itemCount ≤
      diagram.gadget.itemCount := by
  unfold PaletteFormalBoundary.closeMiddleCanonical
  exact diagram.itemCount_closeAdjacentCanonical_le
    _ _ _ _ _ _ _ _ _

end SymPlGH.Bridge
