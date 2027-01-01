module

public import SymPlGH.Algorithm.Bands.Words

/-!
# First occurrences of identifiers over ordered blocks

Section 14 (the circle cuts): the first occurrence of an identifier in an ordered collection of
blocks is found from its presence and its first and last indices stored at each word node. Blocks are intervals of the
coordinates, read forward or backward, in a given order (`blockCoords`); `firstOcc` gives, for every identifier
`1, …, d` of a word program over identifiers, its first coordinate in the blocks.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Algorithm.Bands

/-- **The coordinates of an ordered list of blocks** `(start, length, forward)`. -/
def blockCoords (blocks : List (ℕ × ℕ × Bool)) : List ℕ :=
  blocks.flatMap fun b => if b.2.2 then List.range' b.1 b.2.1 else (List.range' b.1 b.2.1).reverse

/-- **The first occurrences of the identifiers `1, …, d`** of a word program over an ordered list of blocks. -/
def firstOcc (wp : WProg) (root d : ℕ) (blocks : List (ℕ × ℕ × Bool)) : List (Option ℕ) :=
  (List.range d).map fun i => (blockCoords blocks).find? fun x => (WProg.ids wp root).getD x 0 = i + 1

/-- The first-occurrence program returns, for each `i < d`, the first block coordinate at which the
    identifier of the word program at `root` is `i + 1`. -/
theorem firstOcc_spec (wp : WProg) (root d : ℕ) (blocks : List (ℕ × ℕ × Bool)) :
    firstOcc wp root d blocks =
      (List.range d).map fun i => (blockCoords blocks).find? fun x => (WProg.ids wp root).getD x 0 = i + 1 :=
  rfl

end SymPlGH.Algorithm.Bands
