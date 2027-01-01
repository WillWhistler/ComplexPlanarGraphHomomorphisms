module

public import SymPlGH.Problem.Native.NativeStripDoubledRead
public import SymPlGH.Problem.NativeSource.NativeSourceOneBankChart
public import SymPlGH.Problem.NativeSource.NativeSourceOneHostRead

@[expose] public section

attribute [local simp] Function.swap

/-!
# The opened host block of an original composite strip

The two ordered ends of a word select a normalized field block.
An addressed concatenation contracts precisely the common host
colour. The original host and its marked double see that block
at the same two occupied ends.
-/

noncomputable section

namespace SymPlGH.TwoSorted.NativeSourceOneSegment

open Matrix SymPlGH.CopyPartition SymPlGH.NativeOwner SymPlGH.Record SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix BigOperators

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I U : Type} [Fintype I] [DecidableEq I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  (L : CheckerboardEncoderControl R false lc embed) (V : CheckerboardEncoderControl R true rc embed)

local notation "Packet" => NativeSourceOneSegment sources one
local notation "K" => P.field.K

variable [Nonempty I]

end SymPlGH.TwoSorted.NativeSourceOneSegment
