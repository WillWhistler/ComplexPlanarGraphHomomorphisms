module

public import SymPlGH.Paper.OrderEightFamily.CoreSearch

/-!
# The search over cores of order eight with a parity form of dimension one

The staged search of `CoreSearch` at order `8`, the parity class of the colour `x` being
`x mod 2` with the form `u₀ v₀`: every core of this shape whose rows are orthogonal or equal is
one of the twelve cores (here `Z₄`, its conjugate, and the core of `ℤ/4 × ℤ/2`), after a
renumbering of the colours fixing `0`, or fails the path with a loop. One kernel evaluation.
-/

@[expose] public section

namespace SymPlGH.Paper.OrderEightFamily.Cores

theorem phaseSearch_eight_one :
    search (blockBase 1 0) keepAll (phaseLeaf 8) 7 1 (start 8) = true := by
  decide +kernel

end SymPlGH.Paper.OrderEightFamily.Cores
