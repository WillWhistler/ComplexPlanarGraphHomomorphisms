module

public import SymPlGH.Problem.Native.NativeFringePaidTransportColumns

/-!
# The field coefficient at a retiring tip's occupied strip

The marked cut has one old target and one old source state.
Their isometric lift reads the corresponding entry of the
genuine reversed passage with its field payment.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativePacketPassage

open Matrix SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  {side : Bool} {colour : I ↪ Fin l ⊕ Fin r} {word : Fin n → Bool} {charge : Fin n → R.PortCurrent}
  {A : NativePacketCut R embed word charge X} (W : NativePacketPassage A side colour)
  (control : CheckerboardEncoderControl R side colour embed)

local notation "Pins" => Fin n → Fin l ⊕ Fin r
local notation "K" => P.field.K

end SymPlGH.TwoSorted.NativePacketPassage

namespace SymPlGH.Record

open Matrix SymPlGH.NativeOwner SymPlGH.TwoSorted SymPlGH.TwoSorted.NativeFringeEntry
open SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix BigOperators

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I U : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  {words : WordDag ℕ n} {letters : ℕ → PortRow R}
  (L : CheckerboardEncoderControl R false lc embed) (V : CheckerboardEncoderControl R true rc embed)

local notation "Strip" => NativeArchivedHostStrip words letters sources one
local notation "K" => P.field.K

end SymPlGH.Record
