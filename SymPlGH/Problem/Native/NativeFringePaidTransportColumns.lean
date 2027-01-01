module

public import SymPlGH.Problem.Native.NativeGroupedFringePayments
public import SymPlGH.Problem.BlackBigon.BlackBigonOneStripFanValue
public import SymPlGH.Problem.Native.NativeBlackLeafTipTrace
public import SymPlGH.Problem.Native.NativeHostFringeStripWords
public import SymPlGH.Problem.BlackLeaf.BlackLeafRightTipPassage

/-!
# The paid column carried by a retiring tip

Currying one old signed strip cancels its two chart gauges. The
genuine cap, occupied projectors and same-shore passage contribute
their fixed-field units to the carried decoder. The turned right arc uses the same rule.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeFringePlacement

open scoped Matrix

variable {l r n m : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I X Y U : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {lc rc : I ↪ Fin l ⊕ Fin r} {source : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  {u : Fin n → Bool} {v : Fin m → Bool} {p : Fin n → R.PortCurrent} {q : Fin m → R.PortCurrent}
  {A : NativeMarkedSourcePacket source one one u p X}
  (L : CheckerboardEncoderControl R false lc embed) (V : CheckerboardEncoderControl R true rc embed)
  (B : NativeMarkedSourcePacket source one one v q Y)

variable [Nonempty I]

end SymPlGH.TwoSorted.NativeFringePlacement

namespace SymPlGH.Record

open SymPlGH.NativeOwner SymPlGH.TwoSorted SymPlGH.TwoSorted.NativeFringeEntry
open SymPlGH.TwoSorted.NativeFringePlacement
open scoped Matrix BigOperators

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I U : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  {words : WordDag ℕ n} {letters : ℕ → PortRow R}
  (L : CheckerboardEncoderControl R false lc embed) (V : CheckerboardEncoderControl R true rc embed)

local notation "Strip" => NativeArchivedHostStrip words letters sources one
local notation "Fringe" H => NativeHostFringeAt (sources := sources) (one := one) H

end SymPlGH.Record
