module

public import SymPlGH.Paper.Section14PlusDiscFamilyEntriesP
public import SymPlGH.Paper.Section14PlusFoldQueryProgramsOffsets

/-!
# The right offsets of the pruned family (Lemma 14.36)

Read the tokens from right to left. Each stack frame stores only the permutation of the
front and the offsets of the retained positions. The front itself can be exponentially long.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Section14Composite SymPlGH.Record.Direct
  SymPlGH.NativeOwner SymPlGH.Paper.Decorations SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct.CompileProg (NB BB PB)

abbrev ROffTok (H : Type) := ℕ × Bool × H × H
abbrev ROffFrame (H : Type) := H × List H
abbrev ROffState (H : Type) := List (ROffFrame H)

abbrev rOffTokBits (H : Type) [Fintype H] : BitEncoding (ROffTok H) :=
  prodBitEncoding NB (prodBitEncoding BB (prodBitEncoding (finTypeBits H) (finTypeBits H)))

abbrev rOffFrameBits (H : Type) [Fintype H] : BitEncoding (ROffFrame H) :=
  prodBitEncoding (finTypeBits H) (listBitEncoding (finTypeBits H))

abbrev rOffStateBits (H : Type) [Fintype H] : BitEncoding (ROffState H) :=
  listBitEncoding (rOffFrameBits H)

variable {H : Type} [Group H]

/-- Prefix the root and translate the offsets of the child by its right neighbour.
At a marked pairing only the child's own entry is dropped. -/
def rOffStep (s : ROffState H) (t : ROffTok H) : ROffState H :=
  let f := s.headD (1, [])
  let g := s.tail.headD (1, [])
  let a := t.2.2.1
  let b := t.2.2.2
  if t.1 = 0 ∨ t.1 = 1 then (f.1, 1 :: f.2) :: s.tail
  else if t.1 = 2 then (b * (f.1 * a), 1 :: f.2.map (· * b⁻¹)) :: s.tail
  else if t.1 = 3 then (b * a, [1]) :: s
  else if t.1 = 4 then (b * a, 1 :: (if t.2.1 then f.2.tail else f.2)) :: s.tail
  else if t.1 = 5 then (b * f.1, 1 :: f.2.map (· * b⁻¹)) :: s.tail
  else if t.1 = 6 then (1, []) :: s
  else if t.1 = 7 then (g.1 * f.1, f.2.map (· * g.1⁻¹) ++ g.2) :: s.tail.tail
  else if t.1 = 8 then (f.1 * a, f.2) :: s.tail
  else s

/-- The token for the offset calculation, recording the two needed permutations. -/
def rOffTok {P : PlusData} (pm dm : List SItem → H) (leaf : List SItem → Bool) (t : DTok P) : ROffTok H :=
  let w := t.2.1
  (t.1, leaf (w.getD 2 []), pm (if t.1 = 8 then w.getD 0 [] else w.getD 1 []),
    if t.1 = 4 then pm (w.getD 3 []) else dm (w.getD 1 []))

end SymPlGH.Paper.Section14Record
