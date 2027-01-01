module

public import SymPlGH.Core.HostProductPassage
public import SymPlGH.Problem.Record.RecordFixedTree

/-!
# Carry a whole passage through the nested host product

Each saved strip retains its own occupied input and output. At a
product node the adjacent visits contract their shared old index.
At a strip node successive passage keeps the old tensor order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.NativeOwner
open scoped BigOperators

variable {K C : Type*} [Semiring K] [Semiring C] [Module K C]
  {A : Bool → Type*} (j : (side : Bool) → A side → C)

/-- Product naturality and both original regular embedding laws
of one source-one host passage. -/
structure RegularHostProductPassage (X : Type) [Fintype X] [DecidableEq X] where
  whole : HostProductPassage K C X
  shore : (side : Bool) → X → X → A side → A side
  read : whole.ReadsRegular j shore

namespace RegularHostProductPassage

variable {j}

/-- The successive product of two regular hosts. -/
def successive {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (first : RegularHostProductPassage (K := K) j X) (second : RegularHostProductPassage (K := K) j Y) :
    RegularHostProductPassage (K := K) j (X × Y) where
  whole := first.whole.successive second.whole
  shore side t s value := second.shore side t.2 s.2 (first.shore side t.1 s.1 value)
  read := HostProductPassage.ReadsRegular.successive first.whole j second.whole first.read second.read

end RegularHostProductPassage

/-- A strip in a saved host product keeps its archived word
address and the coordinates of the original crossing. -/
structure ArchivedHostStrip where
  Carrier : Type
  finite : Fintype Carrier
  equal : DecidableEq Carrier
  crossing : @RegularHostProductPassage K C _ _ _ A j Carrier finite equal
  output : Carrier
  input : Carrier

/-- Layered host product trees. -/
abbrev LayeredHostProduct (Leaf : Type) := FixedRecordTree Unit (Option Leaf) ℕ Unit

namespace LayeredHostProduct

variable {j} {Leaf : Type} (stripAt : ℕ → ArchivedHostStrip (K := K) j) (shore : Leaf → Bool)

/-- Evaluate the literal host tree at fixed old coordinates. -/
def value (read : (leaf : Leaf) → A (shore leaf)) : LayeredHostProduct Leaf → C
  | .leaf leaf _ => leaf.elim 1 (fun leaf => j (shore leaf) (read leaf))
  | .unary address _ child =>
    let strip := stripAt address
    letI : Fintype strip.Carrier := strip.finite
    letI : DecidableEq strip.Carrier := strip.equal
    strip.crossing.whole.block strip.output strip.input (value read child)
  | .binary _ _ left right => value read left * value read right

/-- Visit the regular factors with the whole passage. At an old
strip use its successive passage with the incoming one. -/
def through (read : (leaf : Leaf) → A (shore leaf)) (tree : LayeredHostProduct Leaf)
    {X : Type} [Fintype X] [DecidableEq X] (incoming : RegularHostProductPassage (K := K) j X)
    (t s : X) : C :=
  match tree with
  | .leaf none _ => if t = s then 1 else 0
  | .leaf (some leaf) _ => j (shore leaf) (incoming.shore (shore leaf) t s (read leaf))
  | .unary address _ child =>
    let strip := stripAt address
    letI : Fintype strip.Carrier := strip.finite
    letI : DecidableEq strip.Carrier := strip.equal
    through read child (strip.crossing.successive incoming) (strip.output,t) (strip.input,s)
  | .binary _ _ left right =>
    ∑ m, through read left incoming t m * through read right incoming m s
termination_by structural tree

end LayeredHostProduct

end SymPlGH.Record
